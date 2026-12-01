/-
Copyright (c) 2026 Kummer Formalisation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.FieldTheory.Finite.Extension
public import Mathlib.FieldTheory.Normal.Closure
public import Mathlib.FieldTheory.SplittingField.Construction
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.RingTheory.AdjoinRoot
public import Mathlib.RingTheory.DedekindDomain.Factorization
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import Mathlib.RingTheory.Norm.Transitivity
public import Mathlib.RingTheory.TensorProduct.Free
public import Mathlib.RingTheory.WittVector.Truncated
public import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.FunctionField.PointPlace
public import TauCeti.AlgebraicGeometry.EllipticCurve.PointCount
public import TauCeti.FieldTheory.Finite.Frobenius
public import TauCeti.FieldTheory.Finite.FrobeniusFixed
public import TauCeti.FieldTheory.FunctionField.AffineModel.Extension
public import TauCeti.FieldTheory.FunctionField.Consequences.HighDegree
public import TauCeti.FieldTheory.FunctionField.ConstantField
public import TauCeti.FieldTheory.FunctionField.Different.Hurwitz
public import TauCeti.FieldTheory.FunctionField.Differential.CanonicalDivisor
public import TauCeti.FieldTheory.FunctionField.Divisor.Automorphism
public import TauCeti.FieldTheory.FunctionField.Divisor.Conorm
public import TauCeti.FieldTheory.FunctionField.Divisor.ConstantField
public import TauCeti.FieldTheory.FunctionField.Divisor.Equiv
public import TauCeti.FieldTheory.FunctionField.Divisor.Eval
public import TauCeti.FieldTheory.FunctionField.Divisor.ProductFormula
public import TauCeti.FieldTheory.FunctionField.Divisor.RatFunc
public import TauCeti.FieldTheory.FunctionField.Divisor.WeilReciprocity
public import TauCeti.FieldTheory.FunctionField.Frobenius
public import TauCeti.FieldTheory.FunctionField.GeometricDegree
public import TauCeti.FieldTheory.FunctionField.Place.BoundedDegree
public import TauCeti.FieldTheory.FunctionField.Place.ConstantField
public import TauCeti.FieldTheory.FunctionField.Place.Degree
public import TauCeti.FieldTheory.FunctionField.Place.Extension.Fibre
public import TauCeti.FieldTheory.FunctionField.Place.Extension.Fundamental
public import TauCeti.FieldTheory.FunctionField.Place.Extension.Galois
public import TauCeti.FieldTheory.FunctionField.Place.Extension.IntegralBasis.Basic
public import TauCeti.FieldTheory.FunctionField.Place.RatFunc.Basic
public import TauCeti.FieldTheory.FunctionField.Place.RatFunc.Order
public import TauCeti.FieldTheory.FunctionField.Place.Residue
public import TauCeti.FieldTheory.FunctionField.RiemannRoch.Basic
public import TauCeti.FieldTheory.FunctionField.RiemannRoch.ClassNumber
public import TauCeti.FieldTheory.FunctionField.RiemannRoch.DegreeZero
public import TauCeti.FieldTheory.FunctionField.RiemannRoch.Equiv
public import TauCeti.FieldTheory.FunctionField.RiemannRoch.Genus
public import TauCeti.FieldTheory.FunctionField.SeparablyGenerated
public import TauCeti.FieldTheory.Galois.FixedField
public import TauCeti.FieldTheory.Kummer.Character
public import TauCeti.FieldTheory.Minpoly.IsIntegrallyClosedIn
public import TauCeti.FieldTheory.Normal.FixedField
public import TauCeti.LinearAlgebra.Basis.Exact
public import TauCeti.RingTheory.PowerSeries.Log

/-!
# The Hasse–Weil bound and relative Weil bound for algebraic function fields

This file develops:

1. `cardDegOnePlaces` and exact identifications with rational function field points (`ℙ¹`),
   elliptic Weierstrass point counts, hyperelliptic curve models `y² = f(x)` (including points
   at infinity), and constant-field extensions.
2. `divisorEval` and `weil_reciprocity_eval`: general Weil reciprocity
   `divisorEval (div g) f = divisorEval (div f) g` on an arbitrary algebraic function field over a
   perfect field.
3. Rationality and functional equation of the zeta function / `L`-polynomial via Riemann–Roch.
4. `hasse_weil_bound`: via Bombieri/Stepanov's upper bound and Frobenius twists.
5. `relative_weil_bound`: Hurwitz genus relation, Frobenius vanishing on principal divisors for
   unramified abelian Galois extensions, Artin `L`-function factorization, divisibility
   `P_C ∣ P_Y`, and the relative Weil bound.
-/

@[expose] public section

open scoped IntermediateField Polynomial TensorProduct WithZero BigOperators

namespace Kummer

section WeilReciprocity

open TauCeti

/-! ### Local norm-residues and divisor evaluation -/

section Eval

section EvalBasic

variable {k F : Type*} [Field k] [Field F] [Algebra k F]

/-- Reduction of a `P`-unit modulo `P`, as a unit of `P.ResidueField`. -/
noncomputable abbrev residueUnit (P : TauCeti.Place k F) (f : Fˣ) (hf : P.ord (f : F) = 0) :
    P.ResidueFieldˣ :=
  P.residueUnit f hf

theorem coe_residueUnit (P : TauCeti.Place k F) (f : Fˣ) (hf : P.ord (f : F) = 0) :
    (residueUnit P f hf : P.ResidueField) =
      IsLocalRing.residue P.integers ⟨(f : F), P.mem_integers_iff_ord_nonneg.mpr hf.ge⟩ :=
  P.coe_residueUnit f hf

/-- Local norm-residue `N_{F_P / k}(f mod P) ∈ kˣ` at a place `P` where `f` is a unit. -/
noncomputable abbrev normResidue (P : TauCeti.Place k F) (f : Fˣ) (hf : P.ord (f : F) = 0) :
    kˣ :=
  P.normResidue f hf

theorem coe_normResidue (P : TauCeti.Place k F) (f : Fˣ) (hf : P.ord (f : F) = 0) :
    (normResidue P f hf : k) = Algebra.norm k (residueUnit P f hf : P.ResidueField) :=
  P.coe_normResidue f hf

/-- Total local norm-residue factor returning `1` outside the `P`-unit locus. -/
noncomputable abbrev normResidueOrOne (P : TauCeti.Place k F) (f : Fˣ) : kˣ :=
  P.normResidueOrOne f

theorem normResidueOrOne_of_ord_eq_zero (P : TauCeti.Place k F) (f : Fˣ)
    (hf : P.ord (f : F) = 0) :
    normResidueOrOne P f = normResidue P f hf :=
  TauCeti.Place.normResidueOrOne_of_ord_eq_zero hf

theorem normResidueOrOne_of_ord_ne_zero (P : TauCeti.Place k F) (f : Fˣ)
    (hf : P.ord (f : F) ≠ 0) :
    normResidueOrOne P f = 1 :=
  TauCeti.Place.normResidueOrOne_of_ord_ne_zero hf

/-- Evaluate a function `f : Fˣ` on a divisor `D : Divisor k F` via
`∏_{P} N_{F_P/k}(f(P))^{D(P)}`. -/
noncomputable def divisorEval (D : TauCeti.Divisor k F) (f : Fˣ) : kˣ :=
  D.prod fun P n ↦ (normResidueOrOne P f) ^ n

private theorem divisorEval_eq_eval (D : TauCeti.Divisor k F) (f : Fˣ) :
    divisorEval D f = TauCeti.Divisor.eval D f :=
  (TauCeti.Divisor.eval_eq_finsuppProd D f).symm

@[simp]
theorem divisorEval_zero (f : Fˣ) : divisorEval (0 : TauCeti.Divisor k F) f = 1 :=
  Finsupp.prod_zero_index

theorem divisorEval_add (D E : TauCeti.Divisor k F) (f : Fˣ) :
    divisorEval (D + E) f = divisorEval D f * divisorEval E f := by
  simp only [divisorEval_eq_eval, TauCeti.Divisor.eval_add]

theorem divisorEval_neg (D : TauCeti.Divisor k F) (f : Fˣ) :
    divisorEval (-D) f = (divisorEval D f)⁻¹ := by
  simp only [divisorEval_eq_eval, TauCeti.Divisor.eval_neg]

theorem divisorEval_zsmul (n : ℤ) (D : TauCeti.Divisor k F) (f : Fˣ) :
    divisorEval (n • D) f = divisorEval D f ^ n := by
  simp only [divisorEval_eq_eval, TauCeti.Divisor.eval_zsmul]

end EvalBasic

private theorem divisorEval_congr {k F F' : Type*} [Field k] [Field F] [Field F']
    [Algebra k F] [Algebra k F'] (e : F ≃ₐ[k] F') (D : TauCeti.Divisor k F) (f : Fˣ) :
    divisorEval D f =
      divisorEval
        (D.mapDomain (TauCeti.Place.equivOfRingEquiv (RingEquiv.refl k) e.toRingEquiv e.commutes))
        (Units.map e.toMonoidHom f) := by
  classical
  have he_comm : ∀ c : k, e.toRingEquiv (algebraMap k F c) = algebraMap k F' ((RingEquiv.refl k) c) :=
    e.commutes
  let τ := TauCeti.Place.equivOfRingEquiv (RingEquiv.refl k) e.toRingEquiv he_comm
  have hmap : ∀ P : TauCeti.Place k F, normResidueOrOne (τ P) (Units.map e.toMonoidHom f) =
      normResidueOrOne P f := by
    intro P
    have hord : (τ P).ord (e (f : F)) = P.ord (f : F) := by
      simp [τ]
    by_cases hf : P.ord (f : F) = 0
    · have hτf : (τ P).ord ((Units.map e.toMonoidHom f : F'ˣ) : F') = 0 := by
        simpa using hord.trans hf
      rw [normResidueOrOne_of_ord_eq_zero P f hf, normResidueOrOne_of_ord_eq_zero (τ P) _ hτf]
      ext
      simp only [coe_normResidue, coe_residueUnit]
      let σ0 := TauCeti.Place.integersEquivOfRingEquiv (RingEquiv.refl k) e.toRingEquiv he_comm P
      let resEquiv : P.ResidueField ≃ₐ[k] (τ P).ResidueField :=
        { IsLocalRing.ResidueField.mapEquiv σ0 with
          commutes' c := by
            simp only [RingEquiv.toEquiv_eq_coe, Equiv.toFun_as_coe, RingEquiv.coe_toEquiv,
              IsLocalRing.ResidueField.mapEquiv_apply]
            rw [P.algebraMap_residueField, (τ P).algebraMap_residueField,
              IsLocalRing.ResidueField.map_residue]
            exact congrArg (IsLocalRing.residue (τ P).integers) (Subtype.ext <|
              (TauCeti.Place.coe_integersEquivOfRingEquiv (RingEquiv.refl k) e.toRingEquiv
                he_comm P ((algebraMap k P.integers) c)).trans (e.commutes c)) }
      rw [← Algebra.norm_eq_of_algEquiv resEquiv.symm]
      congr 1
      apply resEquiv.injective
      rw [resEquiv.apply_symm_apply]
      change IsLocalRing.residue (τ P).integers ⟨e (f : F), _⟩ =
        IsLocalRing.ResidueField.mapEquiv σ0 (IsLocalRing.residue P.integers ⟨(f : F), _⟩)
      rw [IsLocalRing.ResidueField.mapEquiv_apply, IsLocalRing.ResidueField.map_residue]
      exact congrArg (IsLocalRing.residue (τ P).integers) (Subtype.ext <|
        (TauCeti.Place.coe_integersEquivOfRingEquiv (RingEquiv.refl k) e.toRingEquiv
          he_comm P ⟨(f : F), _⟩).symm)
    · rw [normResidueOrOne_of_ord_ne_zero P f hf,
        normResidueOrOne_of_ord_ne_zero (τ P) _ (by simpa [hord] using hf)]
  rw [divisorEval, divisorEval, Finsupp.prod_mapDomain_index_inj τ.injective]
  exact Finset.prod_congr rfl fun P _ ↦ by dsimp only; rw [hmap P]

private theorem divisorEval_principal_algebraMap_of_isAlgebraic {k F : Type*} [Field k] [Field F]
    [Algebra k F] (hF : TauCeti.IsFunctionField k F) (f c : Fˣ) (hc : IsAlgebraic k (c : F)) :
    divisorEval (TauCeti.Divisor.principal hF f) c = 1 := by
  classical
  let K := k⟮(c : F)⟯
  have : FiniteDimensional k K := IntermediateField.adjoin.finiteDimensional hc.isIntegral
  let d : ℕ := Module.finrank k K
  have hd_pos : 0 < d := Module.finrank_pos
  let cK : K := IntermediateField.AdjoinSimple.gen k (c : F)
  have hcN0 : Algebra.norm k cK ≠ 0 :=
    Algebra.norm_eq_zero_iff.not.mpr fun h0 ↦ c.ne_zero (by simpa [cK] using congrArg Subtype.val h0)
  let n0 : kˣ := Units.mk0 (Algebra.norm k cK) hcN0
  have hnorm_P : ∀ P : TauCeti.Place k F, d ∣ P.degree ∧ normResidueOrOne P c = n0 ^ (P.degree / d) := by
    intro P
    have hc_ord : P.ord (c : F) = 0 := P.ord_eq_zero_of_isAlgebraic hc
    have hK_int : ∀ x : K, (x : F) ∈ P.integers := fun x ↦ by
      by_cases hx0 : (x : F) = 0
      · exact hx0 ▸ P.integers.zero_mem
      · rw [P.mem_integers_iff_ord_nonneg,
          P.ord_eq_zero_of_isAlgebraic (f := (x : F)) ((Algebra.IsIntegral.isIntegral (R := k) x).map K.val).isAlgebraic]
    let φK : K →ₐ[k] P.ResidueField :=
      { toFun x := IsLocalRing.residue P.integers ⟨(x : F), hK_int x⟩
        map_one' := by
          rw [show (⟨((1 : K) : F), hK_int 1⟩ : P.integers) = 1 from Subtype.ext rfl, map_one]
        map_mul' x y := by
          rw [show (⟨((x * y : K) : F), hK_int (x * y)⟩ : P.integers) =
            ⟨(x : F), hK_int x⟩ * ⟨(y : F), hK_int y⟩ from Subtype.ext rfl, map_mul]
        map_zero' := by
          rw [show (⟨((0 : K) : F), hK_int 0⟩ : P.integers) = 0 from Subtype.ext rfl, map_zero]
        map_add' x y := by
          rw [show (⟨((x + y : K) : F), hK_int (x + y)⟩ : P.integers) =
            ⟨(x : F), hK_int x⟩ + ⟨(y : F), hK_int y⟩ from Subtype.ext rfl, map_add]
        commutes' r := by rw [P.algebraMap_residueField]; rfl }
    let : Algebra K P.ResidueField := φK.toAlgebra
    have : IsScalarTower k K P.ResidueField := IsScalarTower.of_algebraMap_eq fun r ↦ (φK.commutes r).symm
    have : FiniteDimensional k P.ResidueField := P.finiteDimensional_residueField hF
    have : FiniteDimensional K P.ResidueField := Module.Finite.of_restrictScalars_finite k K _
    have hmul : P.degree = d * Module.finrank K P.ResidueField := by
      rw [P.degree_eq_finrank, Module.finrank_mul_finrank k K P.ResidueField]
    refine ⟨⟨_, hmul⟩, ?_⟩
    rw [normResidueOrOne_of_ord_eq_zero P c hc_ord]
    ext
    simp only [coe_normResidue, coe_residueUnit, Units.val_pow_eq_pow_val, n0, Units.val_mk0]
    rw [show IsLocalRing.residue P.integers ⟨(c : F), P.mem_integers_iff_ord_nonneg.mpr hc_ord.ge⟩ =
        algebraMap K P.ResidueField cK from rfl,
      ← Algebra.norm_norm (R := k) (S := K) (A := P.ResidueField), Algebra.norm_algebraMap,
      map_pow, hmul, Nat.mul_div_cancel_left _ hd_pos]
  have hprod : divisorEval (TauCeti.Divisor.principal hF f) c =
      n0 ^ ∑ P ∈ (TauCeti.Divisor.principal hF f).support,
        ((P.degree / d : ℕ) : ℤ) * (TauCeti.Divisor.principal hF f) P := by
    rw [divisorEval, Finsupp.prod]
    calc ∏ P ∈ (TauCeti.Divisor.principal hF f).support,
          normResidueOrOne P c ^ ((TauCeti.Divisor.principal hF f) P)
        = ∏ P ∈ (TauCeti.Divisor.principal hF f).support,
            n0 ^ (((P.degree / d : ℕ) : ℤ) * (TauCeti.Divisor.principal hF f) P) :=
          Finset.prod_congr rfl fun P _ ↦ by rw [(hnorm_P P).2, ← zpow_natCast, ← zpow_mul]
      _ = _ := by
          induction (TauCeti.Divisor.principal hF f).support using Finset.induction with
          | empty => simp
          | insert a s ha ih => rw [Finset.prod_insert ha, ih, Finset.sum_insert ha, zpow_add]
  have hsum0 : ∑ P ∈ (TauCeti.Divisor.principal hF f).support,
      ((P.degree / d : ℕ) : ℤ) * (TauCeti.Divisor.principal hF f) P = 0 := by
    have hmul : (d : ℤ) * ∑ P ∈ (TauCeti.Divisor.principal hF f).support,
        ((P.degree / d : ℕ) : ℤ) * (TauCeti.Divisor.principal hF f) P = 0 := by
      rw [Finset.mul_sum, ← TauCeti.Divisor.degree_principal hF f, TauCeti.Divisor.degree_eq_sum_support]
      refine Finset.sum_congr rfl fun P _ ↦ ?_
      have hd_mul : (d : ℤ) * ((P.degree / d : ℕ) : ℤ) = (P.degree : ℤ) := by
        exact_mod_cast Nat.mul_div_cancel' (hnorm_P P).1
      rw [← mul_assoc, hd_mul, mul_comm]
    exact (mul_eq_zero.mp hmul).resolve_left (Int.natCast_ne_zero.mpr hd_pos.ne')
  rw [hprod, hsum0, zpow_zero]

/-- **Weil reciprocity on `k(x)`**: for any two nonzero rational functions `f, g : (RatFunc k)ˣ`
with disjoint zero/pole supports, `divisorEval (div g) f = divisorEval (div f) g`. -/
theorem weil_reciprocity_eval_ratFunc {k : Type*} [Field k] (f g : (RatFunc k)ˣ)
    (hdisj : Disjoint (TauCeti.Divisor.principal (TauCeti.IsFunctionField.ratFunc k) f).support
      (TauCeti.Divisor.principal (TauCeti.IsFunctionField.ratFunc k) g).support) :
    divisorEval (TauCeti.Divisor.principal (TauCeti.IsFunctionField.ratFunc k) g) f =
      divisorEval (TauCeti.Divisor.principal (TauCeti.IsFunctionField.ratFunc k) f) g := by
  simp only [divisorEval_eq_eval]
  exact TauCeti.Divisor.eval_principal_comm_ratFunc hdisj

end Eval

section LinearAlgebraHelpers

/-- Determinant multiplicativity across a short exact sequence of finite-dimensional vector
spaces `0 → W → V → Q → 0` equivariant under endomorphisms `Tw, Tv, Tq`. -/
private theorem det_eq_mul_of_shortExact {k W V Q : Type*} [Field k]
    [AddCommGroup W] [Module k W] [FiniteDimensional k W]
    [AddCommGroup V] [Module k V]
    [AddCommGroup Q] [Module k Q] [FiniteDimensional k Q]
    (ι : W →ₗ[k] V) (hι : Function.Injective ι)
    (π : V →ₗ[k] Q) (hπ : Function.Surjective π)
    (hexact : LinearMap.range ι = LinearMap.ker π)
    (Tw : W →ₗ[k] W) (Tv : V →ₗ[k] V) (Tq : Q →ₗ[k] Q)
    (hTw : Tv.comp ι = ι.comp Tw) (hTq : π.comp Tv = Tq.comp π) :
    LinearMap.det Tv = LinearMap.det Tw * LinearMap.det Tq := by
  classical
  have hfg : Function.Exact ι π := LinearMap.exact_iff.mpr hexact.symm
  let bW := Module.Free.chooseBasis k W
  let bQ := Module.Free.chooseBasis k Q
  let s := fun j ↦ Classical.choose (hπ (bQ j))
  have hs : ∀ j, π (s j) = bQ j := fun j ↦ Classical.choose_spec (hπ (bQ j))
  let bV := Module.Basis.ofExactLift hι hfg bW bQ s hs
  have hV : LinearMap.toMatrix bV bV Tv = bV.toMatrix (Tv ∘ bV) := by
    ext i j; simp [LinearMap.toMatrix_apply, Module.Basis.toMatrix_apply]
  have hW : LinearMap.toMatrix bW bW Tw = bW.toMatrix (Tw ∘ bW) := by
    ext i j; simp [LinearMap.toMatrix_apply, Module.Basis.toMatrix_apply]
  have hQ : LinearMap.toMatrix bQ bQ Tq = bQ.toMatrix (Tq ∘ bQ) := by
    ext i j; simp [LinearMap.toMatrix_apply, Module.Basis.toMatrix_apply]
  rw [← LinearMap.det_toMatrix bV, ← LinearMap.det_toMatrix bW, ← LinearMap.det_toMatrix bQ,
    hV, hW, hQ, ← bV.det_apply, ← bW.det_apply, ← bQ.det_apply]
  exact Module.Basis.ofExactLift_det_eq_mul hι hfg bW bQ s hs (Tw ∘ bW) (Tq ∘ bQ) (Tv ∘ bV)
    (fun i ↦ by simp only [Function.comp_apply, bV, Module.Basis.ofExactLift_inl]; exact LinearMap.congr_fun hTw (bW i))
    (fun j ↦ by
      simp only [Function.comp_apply, bV, Module.Basis.ofExactLift_inr]
      rw [← LinearMap.comp_apply (f := π) (g := Tv), LinearMap.congr_fun hTq (s j), LinearMap.comp_apply, hs j])

end LinearAlgebraHelpers

section GeneralWeilReciprocity

open IsDedekindDomain

private theorem ofPrime_maximalIdeal {k F : Type*} [Field k] [Field F] [Algebra k F]
    (P : TauCeti.Place k F) :
    TauCeti.Place.ofPrime k F (IsDiscreteValuationRing.maximalIdeal P.integers) = P := by
  have hR : ∀ r : P.integers, algebraMap P.integers F r ∈ P.integers := fun r ↦ r.2
  rw [show IsDiscreteValuationRing.maximalIdeal P.integers = P.center hR from
    HeightOneSpectrum.ext (P.center_integers_asIdeal hR).symm, TauCeti.Place.ofPrime_center]

private theorem det_lmul_pi {E : Type*} [Field E] {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : ι → Type*) [∀ i, Ring (A i)] [∀ i, Algebra E (A i)] [∀ i, FiniteDimensional E (A i)]
    (x : ∀ i, A i) :
    LinearMap.det (Algebra.lmul E (∀ i, A i) x) =
      ∏ i : ι, LinearMap.det (Algebra.lmul E (A i) (x i)) := by
  classical
  induction hn : Fintype.card ι using Nat.strong_induction_on generalizing ι with
  | _ n ih =>
    rcases Nat.eq_zero_or_pos n with rfl | hpos
    · have hempty : IsEmpty ι := Fintype.card_eq_zero_iff.mp hn
      rw [Finset.univ_eq_empty, Finset.prod_empty]
      let b0 : Module.Basis Empty E (∀ i, A i) := Module.Basis.mk (v := Empty.elim)
        (Fintype.linearIndependent_iff.mpr fun _ _ i ↦ Empty.elim i)
        (fun v _ ↦ by rw [Subsingleton.elim v 0]; exact Submodule.zero_mem _)
      rw [← LinearMap.det_toMatrix b0, Matrix.det_isEmpty]
    · obtain ⟨i₀⟩ := Fintype.card_pos_iff.mp (hn ▸ hpos)
      let ι' := {i : ι // i ≠ i₀}
      have hcard' : Fintype.card ι' = n - 1 := by
        rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq, hn]
      let fMap : A i₀ →ₗ[E] (∀ i, A i) :=
        { toFun a i := if h : i = i₀ then h ▸ a else 0
          map_add' a b := by
            ext i; dsimp only [Pi.add_apply]; split_ifs with h
            · subst h; rfl
            · exact (add_zero 0).symm
          map_smul' c a := by
            ext i; dsimp only [RingHom.id_apply, Pi.smul_apply]; split_ifs with h
            · subst h; rfl
            · exact (smul_zero c).symm }
      have hfMap_inj : Function.Injective fMap := fun a b hab ↦ by simpa [fMap] using congrFun hab i₀
      let gMap : (∀ i, A i) →ₗ[E] (∀ j : ι', A j.1) :=
        { toFun y j := y j.1
          map_add' _ _ := rfl
          map_smul' _ _ := rfl }
      have hgMap_surj : Function.Surjective gMap := fun z ↦
        ⟨fun i ↦ if h : i = i₀ then 0 else z ⟨i, h⟩, funext fun ⟨j, hj⟩ ↦ by simp [gMap, hj]⟩
      have hexact : LinearMap.range fMap = LinearMap.ker gMap := by
        ext y
        constructor
        · rintro ⟨a, rfl⟩
          rw [LinearMap.mem_ker]; ext ⟨j, hj⟩; simp [gMap, fMap, hj]
        · intro hy
          rw [LinearMap.mem_ker] at hy
          refine ⟨y i₀, funext fun i ↦ ?_⟩
          by_cases h : i = i₀
          · subst h; simp [fMap]
          · have hyi : gMap y ⟨i, h⟩ = 0 := congrFun hy ⟨i, h⟩
            simpa [fMap, gMap, h] using hyi.symm
      have hTw : (Algebra.lmul E (∀ i, A i) x).comp fMap = fMap.comp (Algebra.lmul E (A i₀) (x i₀)) :=
        LinearMap.ext fun a ↦ funext fun i ↦ by
          change x i * (if h : i = i₀ then h ▸ a else 0) = if h : i = i₀ then h ▸ (x i₀ * a) else 0
          split_ifs with h
          · subst h; simp
          · exact mul_zero _
      have hdet := det_eq_mul_of_shortExact fMap hfMap_inj gMap hgMap_surj hexact
        (Algebra.lmul E (A i₀) (x i₀)) (Algebra.lmul E (∀ i, A i) x)
        (Algebra.lmul E (∀ j : ι', A j.1) fun j ↦ x j.1) hTw rfl
      rw [hdet, ih (n - 1) (Nat.sub_lt hpos zero_lt_one) (fun j : ι' ↦ A j.1) (fun j : ι' ↦ x j.1) hcard',
        ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i₀)]
      congr 1
      refine Finset.prod_bij (fun (j : ι') _ ↦ j.1)
        (fun j _ ↦ Finset.mem_erase.mpr ⟨j.2, Finset.mem_univ _⟩)
        (fun _ _ _ _ h ↦ Subtype.ext h)
        (fun i hi ↦ ⟨⟨i, (Finset.mem_erase.mp hi).1⟩, Finset.mem_univ _, rfl⟩)
        (fun _ _ ↦ rfl)

private lemma norm_det_lmul_tower {k E L R_res : Type*} [Field k] [Field E] [Field L]
    [Field R_res] [Algebra k E] [Algebra E L] [Algebra k R_res] [FiniteDimensional k E]
    [FiniteDimensional E L] (σ : E →ₐ[k] R_res) (φ : L ≃+* R_res)
    (hcompat : ∀ (e : E) (l : L), φ (e • l) = σ e * φ l) (x : L) :
    Algebra.norm k (LinearMap.det (Algebra.lmul E L x)) = Algebra.norm k (φ x) := by
  let : Algebra k L := RingHom.toAlgebra ((algebraMap E L).comp (algebraMap k E))
  have : IsScalarTower k E L := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have : FiniteDimensional k L := Module.Finite.trans E L
  let φ_alg : L ≃ₐ[k] R_res :=
    { φ with
      commutes' c := by
        change φ (algebraMap E L (algebraMap k E c)) = algebraMap k R_res c
        rw [← mul_one (algebraMap E L (algebraMap k E c)), ← Algebra.smul_def, hcompat,
          map_one, mul_one, AlgHom.commutes] }
  rw [← Algebra.norm_apply E x, Algebra.norm_norm (R := k) (S := E) (A := L) (a := x)]
  exact (Algebra.norm_eq_of_algEquiv φ_alg x).symm

section QuotientDets

variable {R S : Type*} [CommRing R] [CommRing S] [Algebra R S]

@[instance_reducible]
private noncomputable def quotientAlgebraOfMapLe (𝔭 : Ideal R) (J : Ideal S)
    (hJ : Ideal.map (algebraMap R S) 𝔭 ≤ J) : Algebra (R ⧸ 𝔭) (S ⧸ J) :=
  (Ideal.Quotient.lift 𝔭 ((Ideal.Quotient.mk J).comp (algebraMap R S)) fun _ hr ↦
    Ideal.Quotient.eq_zero_iff_mem.mpr (hJ (Ideal.mem_map_of_mem _ hr))).toAlgebra

private theorem finiteDimensional_quotient_of_le (𝔭 : Ideal R) [𝔭.IsMaximal] (J : Ideal S)
    (hLe : Ideal.map (algebraMap R S) 𝔭 ≤ J)
    (hfin : letI : Field (R ⧸ 𝔭) := Ideal.Quotient.field 𝔭
      FiniteDimensional (R ⧸ 𝔭) (S ⧸ Ideal.map (algebraMap R S) 𝔭)) :
    letI : Field (R ⧸ 𝔭) := Ideal.Quotient.field 𝔭
    letI := quotientAlgebraOfMapLe 𝔭 J hLe
    FiniteDimensional (R ⧸ 𝔭) (S ⧸ J) := by
  let : Field (R ⧸ 𝔭) := Ideal.Quotient.field 𝔭
  let := quotientAlgebraOfMapLe 𝔭 J hLe
  let fac : (S ⧸ Ideal.map (algebraMap R S) 𝔭) →+* S ⧸ J := Ideal.Quotient.factor hLe
  let g_lin : (S ⧸ Ideal.map (algebraMap R S) 𝔭) →ₗ[R ⧸ 𝔭] S ⧸ J :=
    { toFun := fac
      map_add' := map_add fac
      map_smul' q b := by
        obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective q
        obtain ⟨s, rfl⟩ := Ideal.Quotient.mk_surjective b
        rw [Algebra.smul_def, Algebra.smul_def, Ideal.Quotient.algebraMap_quotient_map_quotient]
        exact map_mul fac _ _ }
  exact Module.Finite.of_surjective g_lin (Ideal.Quotient.factor_surjective hLe)

private theorem det_lmul_quot_prime_pow [IsDedekindDomain S] (𝔭 : Ideal R) [𝔭.IsMaximal]
    (𝔓 : HeightOneSpectrum S) (hLies : Ideal.map (algebraMap R S) 𝔭 ≤ 𝔓.asIdeal)
    (m : ℕ) (hm : Ideal.map (algebraMap R S) 𝔭 ≤ 𝔓.asIdeal ^ m)
    (hm_fin : ∀ (j : ℕ) (hj : j ≤ m),
      letI : Field (R ⧸ 𝔭) := Ideal.Quotient.field 𝔭
      letI := quotientAlgebraOfMapLe 𝔭 (𝔓.asIdeal ^ j) (hm.trans (Ideal.pow_le_pow_right hj))
      FiniteDimensional (R ⧸ 𝔭) (S ⧸ 𝔓.asIdeal ^ j))
    (f : S) :
    letI : Field (R ⧸ 𝔭) := Ideal.Quotient.field 𝔭
    letI := quotientAlgebraOfMapLe 𝔭 (𝔓.asIdeal ^ m) hm
    letI := quotientAlgebraOfMapLe 𝔭 𝔓.asIdeal hLies
    LinearMap.det (Algebra.lmul (R ⧸ 𝔭) (S ⧸ 𝔓.asIdeal ^ m) (Ideal.Quotient.mk (𝔓.asIdeal ^ m) f)) =
      (LinearMap.det (Algebra.lmul (R ⧸ 𝔭) (S ⧸ 𝔓.asIdeal) (Ideal.Quotient.mk 𝔓.asIdeal f))) ^ m := by
  classical
  let : Field (R ⧸ 𝔭) := Ideal.Quotient.field 𝔭
  induction m with
  | zero =>
    let := quotientAlgebraOfMapLe 𝔭 (𝔓.asIdeal ^ 0) hm
    have : Subsingleton (S ⧸ 𝔓.asIdeal ^ 0) := subsingleton_of_forall_eq 0 fun y ↦ by
      obtain ⟨u, rfl⟩ := Ideal.Quotient.mk_surjective y
      simp [Ideal.Quotient.eq_zero_iff_mem]
    let b0 : Module.Basis Empty (R ⧸ 𝔭) (S ⧸ 𝔓.asIdeal ^ 0) := Module.Basis.mk (v := Empty.elim)
      (Fintype.linearIndependent_iff.mpr fun _ _ i ↦ Empty.elim i)
      (fun v _ ↦ by rw [Subsingleton.elim v 0]; exact Submodule.zero_mem _)
    rw [← LinearMap.det_toMatrix b0, Matrix.det_isEmpty, pow_zero]
  | succ m ih =>
    have hm_m : Ideal.map (algebraMap R S) 𝔭 ≤ 𝔓.asIdeal ^ m :=
      hm.trans (Ideal.pow_le_pow_right (Nat.le_succ m))
    have hfin_m : ∀ (j : ℕ) (hj : j ≤ m),
        letI := quotientAlgebraOfMapLe 𝔭 (𝔓.asIdeal ^ j) (hm_m.trans (Ideal.pow_le_pow_right hj))
        FiniteDimensional (R ⧸ 𝔭) (S ⧸ 𝔓.asIdeal ^ j) := fun j hj ↦
      hm_fin j (hj.trans (Nat.le_succ m))
    have hih := ih hm_m hfin_m
    let : Algebra (R ⧸ 𝔭) (S ⧸ 𝔓.asIdeal) := quotientAlgebraOfMapLe 𝔭 𝔓.asIdeal hLies
    let : Algebra (R ⧸ 𝔭) (S ⧸ 𝔓.asIdeal ^ m) := quotientAlgebraOfMapLe 𝔭 (𝔓.asIdeal ^ m) hm_m
    let : Algebra (R ⧸ 𝔭) (S ⧸ 𝔓.asIdeal ^ (m + 1)) :=
      quotientAlgebraOfMapLe 𝔭 (𝔓.asIdeal ^ (m + 1)) hm
    have : FiniteDimensional (R ⧸ 𝔭) (S ⧸ 𝔓.asIdeal) := by
      let := quotientAlgebraOfMapLe 𝔭 (𝔓.asIdeal ^ 1)
        (hm.trans (Ideal.pow_le_pow_right (Nat.succ_le_succ (Nat.zero_le m))))
      have : FiniteDimensional (R ⧸ 𝔭) (S ⧸ 𝔓.asIdeal ^ 1) :=
        hm_fin 1 (Nat.succ_le_succ (Nat.zero_le m))
      exact Module.Finite.equiv ({ Ideal.quotEquivOfEq (pow_one 𝔓.asIdeal) with
        map_smul' c a := by
          obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective c
          obtain ⟨s, rfl⟩ := Ideal.Quotient.mk_surjective a; rfl } :
        (S ⧸ 𝔓.asIdeal ^ 1) ≃ₗ[R ⧸ 𝔭] (S ⧸ 𝔓.asIdeal))
    have : FiniteDimensional (R ⧸ 𝔭) (S ⧸ 𝔓.asIdeal ^ m) := hfin_m m le_rfl
    have : FiniteDimensional (R ⧸ 𝔭) (S ⧸ 𝔓.asIdeal ^ (m + 1)) := hm_fin (m + 1) le_rfl
    have hlt : 𝔓.asIdeal ^ (m + 1) < 𝔓.asIdeal ^ m :=
      lt_of_le_of_ne (Ideal.pow_le_pow_right (Nat.le_succ m)) fun heq ↦
        𝔓.isPrime.ne_top (mul_left_cancel₀ (pow_ne_zero m 𝔓.ne_bot) (by simpa [pow_succ] using heq))
    obtain ⟨x, hx_mem, hx_nmem⟩ := IsConcreteLE.exists_of_lt hlt
    have hx_ker : ∀ u : S, x * u ∈ 𝔓.asIdeal ^ (m + 1) → u ∈ 𝔓.asIdeal := by
      intro u hxu
      obtain ⟨K₀, hK₀⟩ := Ideal.dvd_iff_le.mpr (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hx_mem))
      have hnot_dvd : ¬ 𝔓.asIdeal ∣ K₀ := fun ⟨L₀, hL⟩ ↦ hx_nmem <|
        Ideal.mul_le_left (show x ∈ 𝔓.asIdeal ^ (m + 1) * L₀ by
          rw [pow_succ, mul_assoc, ← hL, ← hK₀]; exact Ideal.mem_span_singleton_self x)
      obtain ⟨M, hM⟩ := Ideal.dvd_iff_le.mpr <|
        (Ideal.span_singleton_mul_span_singleton x u).symm ▸ Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hxu)
      have hK₀M : K₀ * Ideal.span {u} = 𝔓.asIdeal * M :=
        mul_left_cancel₀ (pow_ne_zero m 𝔓.ne_bot) (by rw [← mul_assoc, ← hK₀, hM, pow_succ, mul_assoc])
      exact Ideal.dvd_iff_le.mp ((𝔓.prime.dvd_or_dvd ⟨M, hK₀M⟩).resolve_left hnot_dvd)
        (Ideal.mem_span_singleton_self u)
    have hsup : Ideal.span {x} ⊔ 𝔓.asIdeal ^ (m + 1) = 𝔓.asIdeal ^ m := by
      set J := Ideal.span {x} ⊔ 𝔓.asIdeal ^ (m + 1)
      obtain ⟨L₀, hL₀⟩ := Ideal.dvd_iff_le.mpr (sup_le (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hx_mem))
        (Ideal.pow_le_pow_right (Nat.le_succ m)))
      obtain ⟨M, hM⟩ := Ideal.dvd_iff_le.mpr (le_sup_right : 𝔓.asIdeal ^ (m + 1) ≤ J)
      have hL₀M : 𝔓.asIdeal = L₀ * M :=
        mul_left_cancel₀ (pow_ne_zero m 𝔓.ne_bot) (by rw [← pow_succ, hM, hL₀, mul_assoc])
      rcases 𝔓.irreducible.dvd_iff.mp ⟨M, hL₀M⟩ with hu | hass
      · rw [Ideal.isUnit_iff.mp hu, Ideal.mul_top] at hL₀; exact hL₀
      · obtain ⟨u, hu⟩ := hass
        have hL₀_eq : L₀ = 𝔓.asIdeal := by rw [← hu, Ideal.isUnit_iff.mp u.isUnit, Ideal.mul_top]
        have hM_top : M = ⊤ := mul_left_cancel₀ 𝔓.ne_bot <| calc
          𝔓.asIdeal * M = L₀ * M := by rw [hL₀_eq]
          _ = 𝔓.asIdeal := hL₀M.symm
          _ = 𝔓.asIdeal * ⊤ := (Ideal.mul_top _).symm
        have hJ_eq : 𝔓.asIdeal ^ (m + 1) = J := by rw [hM, hM_top, Ideal.mul_top]
        exact absurd (hJ_eq ▸ le_sup_left (a := Ideal.span {x}) (Ideal.mem_span_singleton_self x)) hx_nmem
    let ι : (S ⧸ 𝔓.asIdeal) →ₗ[R ⧸ 𝔭] (S ⧸ 𝔓.asIdeal ^ (m + 1)) :=
      { toFun := Quotient.lift (fun u : S ↦ Ideal.Quotient.mk (𝔓.asIdeal ^ (m + 1)) (x * u))
          fun u v huv ↦ by
            have huv' : Ideal.Quotient.mk 𝔓.asIdeal u = Ideal.Quotient.mk 𝔓.asIdeal v := Quotient.sound huv
            rw [Ideal.Quotient.eq] at huv' ⊢
            rw [← mul_sub, pow_succ]
            exact Ideal.mul_mem_mul hx_mem huv'
        map_add' a b := by
          obtain ⟨u, rfl⟩ := Ideal.Quotient.mk_surjective a
          obtain ⟨v, rfl⟩ := Ideal.Quotient.mk_surjective b
          change Ideal.Quotient.mk _ (x * (u + v)) = Ideal.Quotient.mk _ (x * u) + Ideal.Quotient.mk _ (x * v)
          rw [mul_add, map_add]
        map_smul' c a := by
          obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective c
          obtain ⟨u, rfl⟩ := Ideal.Quotient.mk_surjective a
          change Ideal.Quotient.mk (𝔓.asIdeal ^ (m + 1)) (x * (algebraMap R S r * u)) =
            Ideal.Quotient.mk (𝔓.asIdeal ^ (m + 1)) (algebraMap R S r) *
              Ideal.Quotient.mk (𝔓.asIdeal ^ (m + 1)) (x * u)
          rw [← map_mul, mul_left_comm] }
    have hι_mk : ∀ u : S, ι (Ideal.Quotient.mk 𝔓.asIdeal u) =
        Ideal.Quotient.mk (𝔓.asIdeal ^ (m + 1)) (x * u) := fun _ ↦ rfl
    have hι_inj : Function.Injective ι := (injective_iff_map_eq_zero ι).mpr fun a ha ↦ by
      obtain ⟨u, rfl⟩ := Ideal.Quotient.mk_surjective a
      rw [hι_mk, Ideal.Quotient.eq_zero_iff_mem] at ha
      exact Ideal.Quotient.eq_zero_iff_mem.mpr (hx_ker u ha)
    let πAlg : (S ⧸ 𝔓.asIdeal ^ (m + 1)) →ₐ[R ⧸ 𝔭] (S ⧸ 𝔓.asIdeal ^ m) :=
      { Ideal.Quotient.factor (Ideal.pow_le_pow_right (Nat.le_succ m)) with
        commutes' c := by obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective c; rfl }
    let π := πAlg.toLinearMap
    have hπ_mk : ∀ u : S, π (Ideal.Quotient.mk (𝔓.asIdeal ^ (m + 1)) u) =
        Ideal.Quotient.mk (𝔓.asIdeal ^ m) u := fun _ ↦ rfl
    have hπ_surj : Function.Surjective π := fun y ↦ by
      obtain ⟨u, rfl⟩ := Ideal.Quotient.mk_surjective y; exact ⟨Ideal.Quotient.mk _ u, rfl⟩
    have hexact : LinearMap.range ι = LinearMap.ker π := by
      ext z
      obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective z
      constructor
      · rintro ⟨a, ha⟩
        obtain ⟨u, rfl⟩ := Ideal.Quotient.mk_surjective a
        rw [← ha, LinearMap.mem_ker, hι_mk, hπ_mk, Ideal.Quotient.eq_zero_iff_mem]
        exact Ideal.mul_mem_right u _ hx_mem
      · intro hy
        rw [LinearMap.mem_ker, hπ_mk, Ideal.Quotient.eq_zero_iff_mem, ← hsup, Submodule.mem_sup] at hy
        obtain ⟨a, ha, b, hb, hab⟩ := hy
        obtain ⟨u, rfl⟩ := Ideal.mem_span_singleton.mp ha
        refine ⟨Ideal.Quotient.mk 𝔓.asIdeal u, ?_⟩
        rw [hι_mk, Ideal.Quotient.eq, show x * u - y = -b by rw [← hab]; ring]
        exact neg_mem hb
    let Tw := Algebra.lmul (R ⧸ 𝔭) (S ⧸ 𝔓.asIdeal) (Ideal.Quotient.mk 𝔓.asIdeal f)
    let Tv := Algebra.lmul (R ⧸ 𝔭) (S ⧸ 𝔓.asIdeal ^ (m + 1)) (Ideal.Quotient.mk (𝔓.asIdeal ^ (m + 1)) f)
    let Tq := Algebra.lmul (R ⧸ 𝔭) (S ⧸ 𝔓.asIdeal ^ m) (Ideal.Quotient.mk (𝔓.asIdeal ^ m) f)
    have hTw : Tv.comp ι = ι.comp Tw := LinearMap.ext fun a ↦ by
      obtain ⟨u, rfl⟩ := Ideal.Quotient.mk_surjective a
      change Ideal.Quotient.mk _ f * Ideal.Quotient.mk _ (x * u) =
        ι (Ideal.Quotient.mk 𝔓.asIdeal f * Ideal.Quotient.mk 𝔓.asIdeal u)
      rw [← map_mul, ← (Ideal.Quotient.mk 𝔓.asIdeal).map_mul, hι_mk]
      congr 1; ring
    have hTq : π.comp Tv = Tq.comp π := LinearMap.ext fun a ↦ by
      obtain ⟨u, rfl⟩ := Ideal.Quotient.mk_surjective a
      change π (Ideal.Quotient.mk _ f * Ideal.Quotient.mk _ u) =
        Ideal.Quotient.mk _ f * π (Ideal.Quotient.mk _ u)
      rw [← map_mul, hπ_mk, hπ_mk, map_mul]
    rw [det_eq_mul_of_shortExact ι hι_inj π hπ_surj hexact Tw Tv Tq hTw hTq, hih, pow_succ']

private theorem det_lmul_crt_pow [IsDedekindDomain S] {ι : Type*} [Fintype ι]
    (𝔭 : Ideal R) [𝔭.IsMaximal]
    (𝔓 : ι → IsDedekindDomain.HeightOneSpectrum S) (e : ι → ℕ)
    (hcoprime : Pairwise fun i j ↦ (𝔓 i).asIdeal ≠ (𝔓 j).asIdeal)
    (hprod : ∏ i, (𝔓 i).asIdeal ^ e i = Ideal.map (algebraMap R S) 𝔭)
    (hMapLe : ∀ i, Ideal.map (algebraMap R S) 𝔭 ≤ (𝔓 i).asIdeal ^ e i)
    (hLiesLe : ∀ i, Ideal.map (algebraMap R S) 𝔭 ≤ (𝔓 i).asIdeal)
    (hfinB : letI : Field (R ⧸ 𝔭) := Ideal.Quotient.field 𝔭
      FiniteDimensional (R ⧸ 𝔭) (S ⧸ Ideal.map (algebraMap R S) 𝔭))
    (fS : S) :
    letI : Field (R ⧸ 𝔭) := Ideal.Quotient.field 𝔭
    LinearMap.det (Algebra.lmul (R ⧸ 𝔭) (S ⧸ Ideal.map (algebraMap R S) 𝔭)
      (Ideal.Quotient.mk (Ideal.map (algebraMap R S) 𝔭) fS)) =
      ∏ i : ι,
        (letI := quotientAlgebraOfMapLe 𝔭 (𝔓 i).asIdeal (hLiesLe i)
        LinearMap.det (Algebra.lmul (R ⧸ 𝔭) (S ⧸ (𝔓 i).asIdeal)
          (Ideal.Quotient.mk (𝔓 i).asIdeal fS))) ^ e i := by
  classical
  let : Field (R ⧸ 𝔭) := Ideal.Quotient.field 𝔭
  let I : Ideal S := Ideal.map (algebraMap R S) 𝔭
  let eCRT : (S ⧸ I) ≃+* ∀ i : ι, S ⧸ (𝔓 i).asIdeal ^ e i :=
    IsDedekindDomain.quotientEquivPiOfProdEq I (fun i ↦ (𝔓 i).asIdeal) e
      (fun i ↦ (𝔓 i).prime) hcoprime hprod
  let : ∀ i : ι, Algebra (R ⧸ 𝔭) (S ⧸ (𝔓 i).asIdeal ^ e i) :=
    fun i ↦ quotientAlgebraOfMapLe 𝔭 _ (hMapLe i)
  have heCRT_mk : ∀ (s : S) (i : ι), eCRT (Ideal.Quotient.mk I s) i = Ideal.Quotient.mk _ s := fun s i ↦ by
    dsimp only [eCRT, IsDedekindDomain.quotientEquivPiOfProdEq,
      IsDedekindDomain.HeightOneSpectrum.quotientEquivPiOfProdEq, RingEquiv.trans_apply, I]
    rw [Ideal.quotEquivOfEq_mk]
    exact Ideal.quotientInfRingEquivPiQuotient_mk_apply _ s i
  let eCRT_alg : (S ⧸ I) ≃ₐ[R ⧸ 𝔭] ∀ i : ι, S ⧸ (𝔓 i).asIdeal ^ e i :=
    { eCRT with
      commutes' q := by
        obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective q
        ext i
        change eCRT (algebraMap (R ⧸ 𝔭) (S ⧸ I) (Ideal.Quotient.mk 𝔭 r)) i =
          Ideal.Quotient.mk ((𝔓 i).asIdeal ^ e i) (algebraMap R S r)
        rw [Ideal.Quotient.algebraMap_quotient_map_quotient]
        exact heCRT_mk (algebraMap R S r) i }
  have hfin_pow : ∀ (i : ι) (j : ℕ) (hj : j ≤ e i),
      letI := quotientAlgebraOfMapLe 𝔭 ((𝔓 i).asIdeal ^ j) ((hMapLe i).trans (Ideal.pow_le_pow_right hj))
      FiniteDimensional (R ⧸ 𝔭) (S ⧸ (𝔓 i).asIdeal ^ j) :=
    fun i j hj ↦ finiteDimensional_quotient_of_le 𝔭 ((𝔓 i).asIdeal ^ j)
      ((hMapLe i).trans (Ideal.pow_le_pow_right hj)) hfinB
  have hfin_i : ∀ i : ι, FiniteDimensional (R ⧸ 𝔭) (S ⧸ (𝔓 i).asIdeal ^ e i) := fun i ↦ hfin_pow i _ le_rfl
  have hconj : eCRT_alg.toLinearEquiv.conj (Algebra.lmul (R ⧸ 𝔭) (S ⧸ I) (Ideal.Quotient.mk I fS)) =
      Algebra.lmul (R ⧸ 𝔭) (∀ i : ι, S ⧸ (𝔓 i).asIdeal ^ e i) (eCRT_alg (Ideal.Quotient.mk I fS)) :=
    LinearMap.ext fun y ↦ by simp [LinearEquiv.conj_apply]
  have hdet_crt := (LinearMap.det_conj (Algebra.lmul (R ⧸ 𝔭) (S ⧸ I) (Ideal.Quotient.mk I fS))
    eCRT_alg.toLinearEquiv).symm.trans (congrArg LinearMap.det hconj)
  rw [hdet_crt, det_lmul_pi (E := R ⧸ 𝔭) (fun i ↦ S ⧸ (𝔓 i).asIdeal ^ e i)]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  change LinearMap.det (Algebra.lmul (R ⧸ 𝔭) _ (eCRT (Ideal.Quotient.mk I fS) i)) = _
  rw [heCRT_mk fS i]
  exact det_lmul_quot_prime_pow 𝔭 (𝔓 i) (hLiesLe i) (e i) (hMapLe i) (hfin_pow i) fS

section DVRBasis

private noncomputable def quotientBasisOfBasis {n : ℕ} (bS : Module.Basis (Fin n) R S)
    (𝔭 : Ideal R) :
    Module.Basis (Fin n) (R ⧸ 𝔭) (S ⧸ Ideal.map (algebraMap R S) 𝔭) :=
  let I : Ideal S := Ideal.map (algebraMap R S) 𝔭
  have hmk_smul : ∀ (r : R) (s : S),
      Ideal.Quotient.mk I (r • s) = Ideal.Quotient.mk 𝔭 r • Ideal.Quotient.mk I s := fun r s ↦ by
    rw [Algebra.smul_def, Algebra.smul_def, map_mul, Ideal.Quotient.algebraMap_quotient_map_quotient]
  have hbB_li : LinearIndependent (R ⧸ 𝔭) (fun i : Fin n ↦ Ideal.Quotient.mk I (bS i)) := by
    rw [Fintype.linearIndependent_iff]
    intro c hc i
    choose r hr using fun i ↦ Ideal.Quotient.mk_surjective (c i)
    have hsum_mem : ∑ i : Fin n, r i • bS i ∈ I := by
      rw [← Ideal.Quotient.eq_zero_iff_mem, map_sum]
      simpa [← hr, hmk_smul] using hc
    have hcoeff_mem : ∀ z : S, z ∈ I → ∀ j : Fin n, bS.repr z j ∈ 𝔭 := by
      intro z hz
      induction hz using Submodule.span_induction with
      | mem y hy =>
        obtain ⟨p, hp, rfl⟩ := hy
        intro j
        have hrepr : bS.repr (algebraMap R S p) j = p * bS.repr 1 j := by
          rw [← mul_one (algebraMap R S p), ← Algebra.smul_def, map_smul, Finsupp.smul_apply, smul_eq_mul]
        rw [hrepr]
        exact 𝔭.mul_mem_right _ hp
      | zero => intro j; simp
      | add x y _ _ hx hy => intro j; rw [map_add, Finsupp.add_apply]; exact 𝔭.add_mem (hx j) (hy j)
      | smul s x _ hx =>
        intro j
        change (Finsupp.applyAddHom j) (bS.repr (s • x)) ∈ 𝔭
        rw [← bS.sum_repr x, smul_eq_mul, Finset.mul_sum, map_sum, map_sum]
        refine 𝔭.sum_mem fun k _ ↦ ?_
        change bS.repr (s * (bS.repr x k • bS k)) j ∈ 𝔭
        rw [Algebra.mul_smul_comm, map_smul, Finsupp.smul_apply, smul_eq_mul]
        exact 𝔭.mul_mem_right _ (hx k)
    have hri := hcoeff_mem _ hsum_mem i
    have hrepr_sum : bS.repr (∑ j : Fin n, r j • bS j) i = r i := by
      rw [map_sum]
      simp [bS.repr_self, Finsupp.single_apply]
    rw [← hr i, Ideal.Quotient.eq_zero_iff_mem, ← hrepr_sum]
    exact hri
  have hbB_span : ⊤ ≤ Submodule.span (R ⧸ 𝔭) (Set.range fun i : Fin n ↦ Ideal.Quotient.mk I (bS i)) := by
    intro x _
    obtain ⟨s, rfl⟩ := Ideal.Quotient.mk_surjective x
    rw [← bS.sum_repr s, map_sum]
    exact Submodule.sum_mem _ fun i _ ↦ by
      rw [hmk_smul]; exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  Module.Basis.mk hbB_li hbB_span

private theorem quotientBasisOfBasis_apply {n : ℕ} (bS : Module.Basis (Fin n) R S)
    (𝔭 : Ideal R) (i : Fin n) :
    quotientBasisOfBasis bS 𝔭 i = Ideal.Quotient.mk (Ideal.map (algebraMap R S) 𝔭) (bS i) := by
  simp [quotientBasisOfBasis, Module.Basis.mk_apply]

private theorem det_lmul_mk_eq_mk_norm {n : ℕ} (bS : Module.Basis (Fin n) R S)
    (𝔭 : Ideal R) [𝔭.IsMaximal] (fS : S) :
    letI : Field (R ⧸ 𝔭) := Ideal.Quotient.field 𝔭
    Ideal.Quotient.mk 𝔭 (LinearMap.det (Algebra.lmul R S fS)) =
      LinearMap.det (Algebra.lmul (R ⧸ 𝔭) (S ⧸ Ideal.map (algebraMap R S) 𝔭)
        (Ideal.Quotient.mk (Ideal.map (algebraMap R S) 𝔭) fS)) := by
  let : Field (R ⧸ 𝔭) := Ideal.Quotient.field 𝔭
  let I : Ideal S := Ideal.map (algebraMap R S) 𝔭
  let bB := quotientBasisOfBasis bS 𝔭
  have hbB_apply : ∀ i : Fin n, bB i = Ideal.Quotient.mk I (bS i) := quotientBasisOfBasis_apply bS 𝔭
  have : FiniteDimensional (R ⧸ 𝔭) (S ⧸ I) := Module.Finite.of_basis bB
  rw [← LinearMap.det_toMatrix bS, ← LinearMap.det_toMatrix bB]
  have hmat : LinearMap.toMatrix bB bB (Algebra.lmul (R ⧸ 𝔭) (S ⧸ I) (Ideal.Quotient.mk I fS)) =
      Matrix.map (LinearMap.toMatrix bS bS (Algebra.lmul R S fS)) (Ideal.Quotient.mk 𝔭) := by
    ext i j
    rw [LinearMap.toMatrix_apply, Matrix.map_apply, LinearMap.toMatrix_apply]
    have hmk_smul : ∀ (r : R) (s : S),
        Ideal.Quotient.mk I (r • s) = Ideal.Quotient.mk 𝔭 r • Ideal.Quotient.mk I s := fun r s ↦ by
      rw [Algebra.smul_def, Algebra.smul_def, map_mul, Ideal.Quotient.algebraMap_quotient_map_quotient]
    have hrepr : bB.repr (Ideal.Quotient.mk I (fS * bS j)) i =
        Ideal.Quotient.mk 𝔭 (bS.repr (fS * bS j) i) := by
      have h2 : Ideal.Quotient.mk I (fS * bS j) =
          ∑ k0 : Fin n, Ideal.Quotient.mk 𝔭 (bS.repr (fS * bS j) k0) • bB k0 := by
        conv_lhs => rw [← bS.sum_repr (fS * bS j), map_sum]
        exact Finset.sum_congr rfl fun k0 _ ↦ by rw [hmk_smul, hbB_apply k0]
      rw [h2, map_sum]
      simp [bB.repr_self, Finsupp.single_apply]
    change bB.repr (Ideal.Quotient.mk I fS * bB j) i = Ideal.Quotient.mk 𝔭 (bS.repr (fS * bS j) i)
    rw [hbB_apply j, ← (Ideal.Quotient.mk I).map_mul, hrepr]
  rw [hmat, RingHom.map_det, RingHom.mapMatrix_apply]

end DVRBasis

end QuotientDets

section FieldTower

variable {k K F : Type*} [Field k] [Field K] [Field F] [Algebra k K] [Algebra k F]
  [Algebra K F] [IsScalarTower k K F]

private noncomputable abbrev normUnit (K : Type*) {F : Type*} [Field K] [Field F] [Algebra K F]
    [FiniteDimensional K F] (f : Fˣ) : Kˣ :=
  Units.mk0 (Algebra.norm K (f : F)) (Algebra.norm_eq_zero_iff.not.mpr f.ne_zero)

private def integersMapOfRestrictEq [FiniteDimensional K F] {Q : TauCeti.Place k K}
    {P : TauCeti.Place k F} (hPQ : P.restrict k K = Q) : Q.integers →+* P.integers where
  toFun r := ⟨algebraMap K F (r : K), (TauCeti.Place.mem_integers_restrict_iff k K P (r : K)).mp (hPQ ▸ r.2)⟩
  map_one' := Subtype.ext (map_one _)
  map_mul' _ _ := Subtype.ext (map_mul _ _ _)
  map_zero' := Subtype.ext (map_zero _)
  map_add' _ _ := Subtype.ext (map_add _ _ _)

private theorem isLocalHom_integersMapOfRestrictEq [FiniteDimensional K F] {Q : TauCeti.Place k K}
    {P : TauCeti.Place k F} (hPQ : P.restrict k K = Q) : IsLocalHom (integersMapOfRestrictEq hPQ) := by
  constructor
  intro a ha
  by_contra hnu
  have ha_max := (IsLocalRing.mem_maximalIdeal _).mpr hnu
  have hord_pos : 0 < Q.ord (a : K) := by
    by_cases ha0 : (a : K) = 0
    · exfalso
      have ha_zero : a = 0 := Subtype.ext ha0
      rw [ha_zero, map_zero] at ha
      exact not_isUnit_zero ha
    · exact (Q.mem_maximalIdeal_iff_ord_pos ha0).mp ha_max
  have hP_pos : 0 < P.ord (algebraMap K F (a : K)) := by
    rw [TauCeti.Place.ord_algebraMap_restrict k K P, hPQ]
    exact mul_pos (mod_cast TauCeti.Place.ramificationIdx_pos K P) hord_pos
  have hP_max : integersMapOfRestrictEq hPQ a ∈ IsLocalRing.maximalIdeal P.integers :=
    (P.mem_maximalIdeal_iff_ord_pos ((map_ne_zero _).mpr fun h0 ↦ by simp [h0] at hord_pos)).mpr hP_pos
  exact (IsLocalRing.maximalIdeal.isMaximal P.integers).ne_top (Ideal.eq_top_of_isUnit_mem _ hP_max ha)

private theorem normResidue_algebraMap_tower [FiniteDimensional K F]
    (hF : TauCeti.IsFunctionField k F) (hK : TauCeti.IsFunctionField k K)
    {Q : TauCeti.Place k K} {P : TauCeti.Place k F} (hPQ : P.restrict k K = Q)
    (x : Kˣ) (hxQ : Q.ord (x : K) = 0) (hxP : P.ord (algebraMap K F (x : K)) = 0) :
    normResidue P (Units.map (algebraMap K F).toMonoidHom x) hxP =
      normResidue Q x hxQ ^ TauCeti.Place.relativeDegree k K P := by
  ext
  simp only [coe_normResidue, Units.val_pow_eq_pow_val]
  let σInt := integersMapOfRestrictEq hPQ
  have : IsLocalHom σInt := isLocalHom_integersMapOfRestrictEq hPQ
  let φ : Q.ResidueField →ₐ[k] P.ResidueField :=
    { IsLocalRing.ResidueField.map σInt with
      commutes' c := by
        rw [Q.algebraMap_residueField, P.algebraMap_residueField]
        change IsLocalRing.ResidueField.map σInt (IsLocalRing.residue Q.integers _) =
          IsLocalRing.residue P.integers _
        rw [IsLocalRing.ResidueField.map_residue]
        exact congrArg _ (Subtype.ext (IsScalarTower.algebraMap_apply k K F c).symm) }
  let : Algebra Q.ResidueField P.ResidueField := φ.toAlgebra
  have : IsScalarTower k Q.ResidueField P.ResidueField :=
    IsScalarTower.of_algebraMap_eq fun c ↦ (φ.commutes c).symm
  have : FiniteDimensional k Q.ResidueField := Q.finiteDimensional_residueField hK
  have : FiniteDimensional k P.ResidueField := P.finiteDimensional_residueField hF
  have : FiniteDimensional Q.ResidueField P.ResidueField :=
    Module.Finite.of_restrictScalars_finite k Q.ResidueField P.ResidueField
  have hfin : Module.finrank Q.ResidueField P.ResidueField = TauCeti.Place.relativeDegree k K P := by
    have h1 : Q.degree * Module.finrank Q.ResidueField P.ResidueField = P.degree := by
      rw [Q.degree_eq_finrank, P.degree_eq_finrank, Module.finrank_mul_finrank k Q.ResidueField P.ResidueField]
    have h2 : Q.degree * TauCeti.Place.relativeDegree k K P = P.degree := by
      rw [TauCeti.Place.degree_eq_degree_restrict_mul_relativeDegree k K P, hPQ]
    exact Nat.eq_of_mul_eq_mul_left (Q.one_le_degree_of_isFunctionField hK) (h1.trans h2.symm)
  have hxP' : P.ord ((Units.map (algebraMap K F).toMonoidHom x : Fˣ) : F) = 0 := by simpa using hxP
  have hres : (residueUnit P (Units.map (algebraMap K F).toMonoidHom x) hxP' : P.ResidueField) =
      algebraMap Q.ResidueField P.ResidueField (residueUnit Q x hxQ : Q.ResidueField) := by
    rw [coe_residueUnit, coe_residueUnit]
    change IsLocalRing.residue P.integers ⟨algebraMap K F (x : K), _⟩ =
      IsLocalRing.ResidueField.map σInt (IsLocalRing.residue Q.integers ⟨(x : K), _⟩)
    rw [IsLocalRing.ResidueField.map_residue]; rfl
  rw [show normResidue P (Units.map (algebraMap K F).toMonoidHom x) hxP =
      normResidue P (Units.map (algebraMap K F).toMonoidHom x) hxP' from rfl,
    coe_normResidue, hres, ← Algebra.norm_norm (R := k) (S := Q.ResidueField) (A := P.ResidueField),
    Algebra.norm_algebraMap, map_pow, hfin]

section SeparableTower

variable [FiniteDimensional K F] [Algebra.IsSeparable K F]

private theorem mem_integralClosure_of_forall_restrict_ord_nonneg
    (Q : TauCeti.Place k K) (x : F)
    (hx : ∀ P : TauCeti.Place k F, P.restrict k K = Q → 0 ≤ P.ord x) :
    x ∈ integralClosure Q.integers F := by
  have : IsScalarTower Q.integers K F := TauCeti.Place.isScalarTowerIntegersExtension F Q
  have : IsScalarTower k Q.integers F := IsScalarTower.of_algebraMap_eq fun c ↦ by
    rw [IsScalarTower.algebraMap_apply Q.integers K F, ← IsScalarTower.algebraMap_apply k Q.integers K,
      IsScalarTower.algebraMap_apply k K F]
  have : IsFractionRing (integralClosure Q.integers F) F := TauCeti.Place.isFractionRing_integralClosure F Q
  have : IsDedekindDomain (integralClosure Q.integers F) := TauCeti.Place.isDedekindDomain_integralClosure F Q
  have hval : ∀ v : HeightOneSpectrum (integralClosure Q.integers F), v.valuation F x ≤ 1 := fun v ↦ by
    let P := TauCeti.Place.ofPrime k F v
    have hle : Q.integers ≤ (P.restrict k K).integers := fun r hr ↦ by
      rw [TauCeti.Place.mem_integers_restrict_iff,
        show algebraMap K F r = algebraMap (integralClosure Q.integers F) F
          (algebraMap Q.integers (integralClosure Q.integers F) ⟨r, hr⟩) from
          (IsScalarTower.algebraMap_apply Q.integers K F ⟨r, hr⟩).trans
            (IsScalarTower.algebraMap_apply Q.integers (integralClosure Q.integers F) F ⟨r, hr⟩).symm |> Eq.symm]
      exact TauCeti.Place.algebraMap_mem_integers_ofPrime k F v _
    have hord := hx P (TauCeti.Place.eq_of_integers_le hle).symm
    rwa [← P.mem_integers_iff_ord_nonneg, P.mem_integers_iff, TauCeti.Place.valuation_ofPrime k F v] at hord
  obtain ⟨y, hy⟩ := HeightOneSpectrum.mem_integers_of_valuation_le_one F x hval
  exact hy ▸ y.2

private theorem ord_norm_eq_sum_relativeDegree_mul_ord
    (hF : TauCeti.IsFunctionField k F) (hK : TauCeti.IsFunctionField k K)
    (Q : TauCeti.Place k K) (f : Fˣ) :
    Q.ord (Algebra.norm K (f : F)) =
      ∑ P ∈ (TauCeti.Place.finite_setOf_restrict_eq (k' := k) (F' := F) k K Q).toFinset,
        (TauCeti.Place.relativeDegree k K P : ℤ) * P.ord (f : F) := by
  classical
  let L := IntermediateField.normalClosure K F (AlgebraicClosure F)
  let _ : Algebra k L := RingHom.toAlgebra ((algebraMap K L).comp (algebraMap k K))
  have : IsScalarTower k K L := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have : IsScalarTower k F L := IsScalarTower.of_algebraMap_eq fun c ↦ by
    rw [IsScalarTower.algebraMap_apply k K F, ← IsScalarTower.algebraMap_apply K F L]; rfl
  have : IsScalarTower k k L := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have : FiniteDimensional K L := normalClosure.is_finiteDimensional (F := K) (K := F) (L := AlgebraicClosure F)
  have : Algebra.IsSeparable K L := inferInstance
  have : IsGalois K L := {}
  have : FiniteDimensional F L := Module.Finite.of_restrictScalars_finite K F L
  have : IsGalois F L := IsGalois.tower_top_of_isGalois K F L
  obtain ⟨P', hP'Q⟩ := TauCeti.Place.restrict_surjective_of_finiteDimensional hK
    (hF.finite_extension (E := L)) Q
  dsimp only at hP'Q
  let d := Module.finrank F L
  let eQ := TauCeti.Place.ramificationIdx K P'
  let fQ := TauCeti.Place.relativeDegree k K P'
  have hd_pos : 0 < d := Module.finrank_pos
  have heQ_pos : 0 < eQ := TauCeti.Place.ramificationIdx_pos K P'
  have hLHS : P'.ord (algebraMap K L ((Algebra.norm K (f : F)) ^ d)) =
      (d : ℤ) * (eQ : ℤ) * Q.ord (Algebra.norm K (f : F)) := by
    rw [map_pow, P'.ord_pow, TauCeti.Place.ord_algebraMap_restrict k K P', hP'Q]; ring
  have hnorm_eq : (Algebra.norm K (f : F)) ^ d = Algebra.norm K (algebraMap F L (f : F)) := by
    rw [← map_pow, ← Algebra.norm_algebraMap (R := F) (S := L) (f : F), Algebra.norm_norm]
  have hRHS_ord : P'.ord (algebraMap K L ((Algebra.norm K (f : F)) ^ d)) =
      ∑ σ : L ≃ₐ[K] L, (σ.symm • P').ord (algebraMap F L (f : F)) := by
    rw [hnorm_eq, Algebra.norm_eq_prod_automorphisms K (algebraMap F L (f : F)),
      P'.ord_prod Finset.univ fun _ _ ↦ by simp]
    exact Finset.sum_congr rfl fun σ _ ↦ by rw [TauCeti.Place.ord_smul]; simp
  let sL := (TauCeti.Place.finite_setOf_restrict_eq (k' := k) (F' := L) k K Q).toFinset
  let sF := (TauCeti.Place.finite_setOf_restrict_eq (k' := k) (F' := F) k K Q).toFinset
  have hstab_card : Fintype.card (MulAction.stabilizer (L ≃ₐ[K] L) P') = eQ * fQ := by
    have hfin := TauCeti.Place.finite_setOf_restrict_eq (k' := k) (F' := L) k K (P'.restrict k K)
    have hne : {R : TauCeti.Place k L | R.restrict k K = P'.restrict k K}.ncard ≠ 0 := by
      rw [Set.ncard_eq_toFinset_card _ hfin]
      exact Finset.card_ne_zero_of_mem (hfin.mem_toFinset.mpr rfl)
    have h12 := (TauCeti.Place.ncard_mul_card_stabilizer_eq_finrank (F := K) P').trans
      (TauCeti.Place.ncard_mul_ramificationIdx_mul_relativeDegree_eq_finrank (F := K) P').symm
    simpa [Nat.card_eq_fintype_card] using Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero hne) h12
  have hsum_L : ∑ σ : L ≃ₐ[K] L, (σ.symm • P').ord (algebraMap F L (f : F)) =
      (eQ : ℤ) * (fQ : ℤ) * ∑ R ∈ sL, R.ord (algebraMap F L (f : F)) := by
    have hmap : ∀ σ : L ≃ₐ[K] L, σ.symm • P' ∈ sL := fun σ ↦
      (TauCeti.Place.finite_setOf_restrict_eq (k' := k) (F' := L) k K Q).mem_toFinset.mpr
        (by change (σ.symm • P').restrict k K = Q; rw [TauCeti.Place.restrict_smul, hP'Q])
    rw [← Finset.sum_fiberwise_of_maps_to (fun σ _ ↦ hmap σ), Finset.mul_sum]
    refine Finset.sum_congr rfl fun R hR ↦ ?_
    have hconst : ∑ σ ∈ Finset.univ.filter (fun σ : L ≃ₐ[K] L ↦ σ.symm • P' = R),
          (σ.symm • P').ord (algebraMap F L (f : F)) =
        ((Finset.univ.filter fun σ : L ≃ₐ[K] L ↦ σ.symm • P' = R).card : ℤ) *
          R.ord (algebraMap F L (f : F)) := by
      rw [Finset.sum_congr rfl fun σ hσ ↦ by rw [(Finset.mem_filter.mp hσ).2],
        Finset.sum_const, nsmul_eq_mul]
    have hRQ := (TauCeti.Place.finite_setOf_restrict_eq (k' := k) (F' := L) k K Q).mem_toFinset.mp hR
    obtain ⟨σ₀, hσ₀⟩ := TauCeti.Place.exists_smul_eq_of_restrict_eq (hP'Q.trans hRQ.symm)
    have hcard_eq : (Finset.univ.filter fun σ : L ≃ₐ[K] L ↦ σ.symm • P' = R).card = eQ * fQ := by
      rw [← hstab_card, ← Fintype.card_coe]
      refine Fintype.card_of_bijective
        (f := fun x : {σ : L ≃ₐ[K] L // σ ∈ Finset.univ.filter fun σ ↦ σ.symm • P' = R} ↦
          (⟨σ₀⁻¹ * x.1.symm, by
            rw [MulAction.mem_stabilizer_iff, mul_smul, inv_smul_eq_iff, hσ₀]
            exact (Finset.mem_filter.mp x.2).2⟩ : MulAction.stabilizer (L ≃ₐ[K] L) P'))
        ⟨fun x y hxy ↦ Subtype.ext (AlgEquiv.symm_bijective.injective
            (mul_left_cancel (congrArg Subtype.val hxy))),
         fun z ↦ ⟨⟨(σ₀ * z.1).symm, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
            rw [AlgEquiv.symm_symm, mul_smul, MulAction.mem_stabilizer_iff.mp z.2, hσ₀]⟩⟩,
          Subtype.ext (by simp)⟩⟩
    rw [hconst, hcard_eq, Nat.cast_mul, mul_assoc]
  have hsum_F : (eQ : ℤ) * (fQ : ℤ) * ∑ R ∈ sL, R.ord (algebraMap F L (f : F)) =
      (d : ℤ) * (eQ : ℤ) * ∑ P ∈ sF, (TauCeti.Place.relativeDegree k K P : ℤ) * P.ord (f : F) := by
    have hmapF : ∀ R ∈ sL, R.restrict k F ∈ sF := fun R hR ↦ by
      simp only [sL, sF, Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at hR ⊢
      rw [TauCeti.Place.restrict_restrict, hR]
    rw [← Finset.sum_fiberwise_of_maps_to (s := sL) (t := sF) (g := fun R ↦ R.restrict k F)
      hmapF (fun R ↦ R.ord (algebraMap F L (f : F))), Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun P hP ↦ ?_
    have hPQ := (TauCeti.Place.finite_setOf_restrict_eq (k' := k) (F' := F) k K Q).mem_toFinset.mp hP
    let sP := sL.filter fun R ↦ R.restrict k F = P
    have hsP_eq : sP = (TauCeti.Place.finite_setOf_restrict_eq (k' := k) (F' := L) k F P).toFinset := by
      ext R; simp only [sP, sL, Finset.mem_filter, Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
      exact ⟨fun h ↦ h.2, fun hR ↦ ⟨by rw [← hPQ, ← hR, TauCeti.Place.restrict_restrict], hR⟩⟩
    obtain ⟨R₀, hR₀⟩ := TauCeti.Place.restrict_surjective_of_finiteDimensional hF
      (hF.finite_extension (E := L)) P
    dsimp only at hR₀
    have hR₀Q : R₀.restrict k K = Q := by rw [← hPQ, ← hR₀, TauCeti.Place.restrict_restrict]
    have htower_f : fQ = TauCeti.Place.relativeDegree k F R₀ * TauCeti.Place.relativeDegree k K P := by
      dsimp [fQ]
      rw [TauCeti.Place.relativeDegree_eq_of_restrict_eq (hP'Q.trans hR₀Q.symm), ← hR₀]
      exact TauCeti.Place.relativeDegree_restrict_mul (k₀ := k) (k₁ := k) (F₀ := K) (F₁ := F) R₀
    have hfund : sP.card * (TauCeti.Place.ramificationIdx F R₀ * TauCeti.Place.relativeDegree k F R₀) = d := by
      rw [hsP_eq, ← Set.ncard_eq_toFinset_card _ (TauCeti.Place.finite_setOf_restrict_eq (k' := k) (F' := L) k F P), ← hR₀]
      exact TauCeti.Place.ncard_mul_ramificationIdx_mul_relativeDegree_eq_finrank (F := F) R₀
    have hsum_R : ∑ R ∈ sP, R.ord (algebraMap F L (f : F)) =
        (sP.card : ℤ) * (TauCeti.Place.ramificationIdx F R₀ : ℤ) * P.ord (f : F) := by
      have hconst : ∑ R ∈ sP, R.ord (algebraMap F L (f : F)) =
          ∑ _R ∈ sP, (TauCeti.Place.ramificationIdx F R₀ : ℤ) * P.ord (f : F) :=
        Finset.sum_congr rfl fun R hR ↦ by
          have hRP := (Finset.mem_filter.mp hR).2
          rw [TauCeti.Place.ord_algebraMap_restrict k F R, hRP,
            TauCeti.Place.ramificationIdx_eq_of_restrict_eq (hRP.trans hR₀.symm)]
      rw [hconst, Finset.sum_const, nsmul_eq_mul, mul_assoc]
    change (eQ : ℤ) * (fQ : ℤ) * ∑ R ∈ sP, R.ord (algebraMap F L (f : F)) = _
    rw [hsum_R, htower_f]
    have hfund_int : (sP.card : ℤ) * ((TauCeti.Place.ramificationIdx F R₀ : ℤ) *
        (TauCeti.Place.relativeDegree k F R₀ : ℤ)) = (d : ℤ) := by exact_mod_cast hfund
    push_cast
    calc (eQ : ℤ) * ((TauCeti.Place.relativeDegree k F R₀ : ℤ) *
          (TauCeti.Place.relativeDegree k K P : ℤ)) *
          ((sP.card : ℤ) * (TauCeti.Place.ramificationIdx F R₀ : ℤ) * P.ord (f : F))
        = ((sP.card : ℤ) * ((TauCeti.Place.ramificationIdx F R₀ : ℤ) *
            (TauCeti.Place.relativeDegree k F R₀ : ℤ))) * (eQ : ℤ) *
            ((TauCeti.Place.relativeDegree k K P : ℤ) * P.ord (f : F)) := by ring
      _ = (d : ℤ) * (eQ : ℤ) * ((TauCeti.Place.relativeDegree k K P : ℤ) * P.ord (f : F)) := by
          rw [hfund_int]
  exact mul_left_cancel₀ (by positivity : (d : ℤ) * (eQ : ℤ) ≠ 0) (by rw [← hLHS, hRHS_ord, hsum_L, hsum_F])

private theorem residue_det_lmul_eq_normResidue (hK : TauCeti.IsFunctionField k K)
    (Q : TauCeti.Place k K) (f : Fˣ) (P : TauCeti.Place k F)
    (hPQ : P.restrict k K = Q) (hP0 : P.ord (f : F) = 0)
    (hf_mem : (f : F) ∈ integralClosure Q.integers F)
    (𝔭 : IsDedekindDomain.HeightOneSpectrum Q.integers)
    (hSint : ∀ s : integralClosure Q.integers F,
      haveI := TauCeti.Place.isScalarTowerIntegersExtension F Q
      algebraMap (integralClosure Q.integers F) F s ∈ P.integers)
    (hLiesLe : Ideal.map (algebraMap Q.integers (integralClosure Q.integers F)) 𝔭.asIdeal ≤
      (P.center hSint).asIdeal)
    (hfinP : letI : Field (Q.integers ⧸ 𝔭.asIdeal) := Ideal.Quotient.field 𝔭.asIdeal
      letI := quotientAlgebraOfMapLe 𝔭.asIdeal (P.center hSint).asIdeal hLiesLe
      FiniteDimensional (Q.integers ⧸ 𝔭.asIdeal) (integralClosure Q.integers F ⧸ (P.center hSint).asIdeal)) :
    letI : Field (Q.integers ⧸ 𝔭.asIdeal) := Ideal.Quotient.field 𝔭.asIdeal
    letI : Algebra k (Q.integers ⧸ 𝔭.asIdeal) := Ideal.Quotient.algebra k
    haveI : FiniteDimensional k (Q.integers ⧸ 𝔭.asIdeal) := by
      have : FiniteDimensional k (Q.integers ⧸ IsLocalRing.maximalIdeal Q.integers) :=
        TauCeti.Place.finiteDimensional_residueField Q hK
      exact Module.Finite.equiv (Ideal.quotientEquivAlgOfEq k (IsLocalRing.eq_maximalIdeal 𝔭.isMaximal)).symm.toLinearEquiv
    letI := quotientAlgebraOfMapLe 𝔭.asIdeal (P.center hSint).asIdeal hLiesLe
    Algebra.norm k (LinearMap.det (Algebra.lmul (Q.integers ⧸ 𝔭.asIdeal)
      (integralClosure Q.integers F ⧸ (P.center hSint).asIdeal)
      (Ideal.Quotient.mk (P.center hSint).asIdeal (⟨(f : F), hf_mem⟩ : integralClosure Q.integers F)))) =
      (normResidue P f hP0 : k) := by
  let R := Q.integers
  have : IsScalarTower R K F := TauCeti.Place.isScalarTowerIntegersExtension F Q
  let S := integralClosure R F
  have : IsFractionRing S F := TauCeti.Place.isFractionRing_integralClosure F Q
  have : IsDedekindDomain S := TauCeti.Place.isDedekindDomain_integralClosure F Q
  let 𝔓 := P.center hSint
  have : 𝔭.asIdeal.IsMaximal := 𝔭.isMaximal
  have : 𝔓.asIdeal.IsMaximal := 𝔓.isMaximal
  let E := R ⧸ 𝔭.asIdeal
  let : Field E := Ideal.Quotient.field 𝔭.asIdeal
  let L_P := S ⧸ 𝔓.asIdeal
  let : Field L_P := Ideal.Quotient.field 𝔓.asIdeal
  let : Algebra E L_P := quotientAlgebraOfMapLe 𝔭.asIdeal 𝔓.asIdeal hLiesLe
  have : FiniteDimensional E L_P := hfinP
  let eQ_res : E ≃ₐ[k] Q.ResidueField := Ideal.quotientEquivAlgOfEq k (IsLocalRing.eq_maximalIdeal 𝔭.isMaximal)
  have : FiniteDimensional k Q.ResidueField := TauCeti.Place.finiteDimensional_residueField Q hK
  have : FiniteDimensional k E := Module.Finite.equiv eQ_res.symm.toLinearEquiv
  let ringQ_to_P := integersMapOfRestrictEq hPQ
  have : IsLocalHom ringQ_to_P := isLocalHom_integersMapOfRestrictEq hPQ
  let resQ_to_P : Q.ResidueField →ₐ[k] P.ResidueField :=
    { toRingHom := IsLocalRing.ResidueField.map ringQ_to_P
      commutes' c := by
        change IsLocalRing.ResidueField.map ringQ_to_P (IsLocalRing.residue Q.integers _) =
          IsLocalRing.residue P.integers _
        rw [IsLocalRing.ResidueField.map_residue]
        exact congrArg _ (Subtype.ext (IsScalarTower.algebraMap_apply k K F c).symm) }
  let σ : E →ₐ[k] P.ResidueField := resQ_to_P.comp eQ_res.toAlgHom
  let ψ : S →+* P.ResidueField :=
    { toFun s := IsLocalRing.residue P.integers ⟨(s : F), hSint s⟩
      map_one' := by rw [show (⟨((1 : S) : F), hSint 1⟩ : P.integers) = 1 from Subtype.ext rfl, map_one]
      map_mul' _ _ := by rw [← map_mul (IsLocalRing.residue P.integers)]; rfl
      map_zero' := by rw [show (⟨((0 : S) : F), hSint 0⟩ : P.integers) = 0 from Subtype.ext rfl, map_zero]
      map_add' _ _ := by rw [← map_add (IsLocalRing.residue P.integers)]; rfl }
  have hker_ψ : ∀ s ∈ 𝔓.asIdeal, ψ s = 0 := fun s hs ↦ by
    change IsLocalRing.residue P.integers ⟨(s : F), hSint s⟩ = 0
    rw [TauCeti.Place.residue_eq_zero_iff_valuation_lt_one]
    exact (TauCeti.Place.mem_center_asIdeal P hSint).mp hs
  let φ₀ : L_P →+* P.ResidueField := Ideal.Quotient.lift 𝔓.asIdeal ψ hker_ψ
  have hφ₀_surj : Function.Surjective φ₀ := fun y ↦ by
    obtain ⟨x, rfl⟩ := IsLocalRing.residue_surjective y
    have hmem_vs : (x : F) ∈ 𝔓.valuationSubringAtPrime F :=
      (TauCeti.Place.valuationSubringAtPrime_eq_integers P hSint).symm ▸ x.2
    obtain ⟨⟨s, t⟩, hst⟩ := IsLocalization.surj 𝔓.asIdeal.primeCompl
      (⟨(x : F), hmem_vs⟩ : 𝔓.valuationSubringAtPrime F)
    have hmul : x * ⟨(t.1 : F), hSint t.1⟩ = ⟨(s : F), hSint s⟩ := by
      ext
      have hst' := congrArg Subtype.val hst
      change (x : F) * algebraMap (𝔓.valuationSubringAtPrime F) F (algebraMap S _ t.1) =
        algebraMap (𝔓.valuationSubringAtPrime F) F (algebraMap S _ s) at hst'
      rwa [← IsScalarTower.algebraMap_apply S (𝔓.valuationSubringAtPrime F) F,
        ← IsScalarTower.algebraMap_apply S (𝔓.valuationSubringAtPrime F) F] at hst'
    have hres_mul : IsLocalRing.residue P.integers x * ψ t.1 = ψ s := by
      change IsLocalRing.residue P.integers x * IsLocalRing.residue P.integers ⟨(t.1 : F), hSint t.1⟩ =
        IsLocalRing.residue P.integers ⟨(s : F), hSint s⟩
      rw [← map_mul (IsLocalRing.residue P.integers), hmul]
    have hψt_ne : ψ t.1 ≠ 0 := fun h0 ↦ t.2 <| (TauCeti.Place.mem_center_asIdeal P hSint).mpr
      ((TauCeti.Place.residue_eq_zero_iff_valuation_lt_one P).mp h0)
    refine ⟨Ideal.Quotient.mk 𝔓.asIdeal s * (Ideal.Quotient.mk 𝔓.asIdeal t.1)⁻¹, ?_⟩
    rw [map_mul, map_inv₀]
    change φ₀ (Ideal.Quotient.mk _ s) * (φ₀ (Ideal.Quotient.mk _ t.1))⁻¹ = _
    dsimp only [φ₀]
    rw [Ideal.Quotient.lift_mk, Ideal.Quotient.lift_mk]
    exact (mul_inv_eq_iff_eq_mul₀ hψt_ne).mpr hres_mul.symm
  let φ : L_P ≃+* P.ResidueField := RingEquiv.ofBijective φ₀ ⟨φ₀.injective, hφ₀_surj⟩
  have hcompat : ∀ (e : E) (l : L_P), φ (e • l) = σ e * φ l := fun e l ↦ by
    obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective e
    obtain ⟨s, rfl⟩ := Ideal.Quotient.mk_surjective l
    change φ₀ (Ideal.Quotient.mk 𝔓.asIdeal (algebraMap R S r * s)) =
      resQ_to_P (eQ_res (Ideal.Quotient.mk 𝔭.asIdeal r)) * φ₀ (Ideal.Quotient.mk 𝔓.asIdeal s)
    dsimp only [φ₀]
    rw [Ideal.Quotient.lift_mk, Ideal.Quotient.lift_mk]
    change IsLocalRing.residue P.integers ⟨algebraMap R F r * (s : F), _⟩ =
      IsLocalRing.residue P.integers ⟨algebraMap K F (r : K), _⟩ *
        IsLocalRing.residue P.integers ⟨(s : F), _⟩
    rw [← map_mul (IsLocalRing.residue P.integers)]
    exact congrArg (IsLocalRing.residue P.integers) (Subtype.ext rfl)
  rw [norm_det_lmul_tower (k := k) (E := E) (L := L_P) (R_res := P.ResidueField)
    σ φ hcompat (Ideal.Quotient.mk 𝔓.asIdeal (⟨(f : F), hf_mem⟩ : S)), coe_normResidue, coe_residueUnit]
  rfl

private theorem normResidue_norm_eq_prod_pow_ramificationIdx
    (_hF : TauCeti.IsFunctionField k F) (hK : TauCeti.IsFunctionField k K)
    (Q : TauCeti.Place k K) (f : Fˣ)
    (hf : ∀ P : TauCeti.Place k F, P.restrict k K = Q → P.ord (f : F) = 0)
    (hQ : Q.ord (Algebra.norm K (f : F)) = 0) :
    normResidue Q (normUnit K f) hQ =
      ∏ P ∈ (TauCeti.Place.finite_setOf_restrict_eq k K Q).toFinset.attach,
        normResidue P.1 f (hf P.1 ((TauCeti.Place.finite_setOf_restrict_eq k K Q).mem_toFinset.mp P.2)) ^
          TauCeti.Place.ramificationIdx K P.1 := by
  classical
  have hQ_unit : Q.ord (normUnit K f : K) = 0 := hQ
  rw [show normResidue Q (normUnit K f) hQ = normResidue Q (normUnit K f) hQ_unit from rfl]
  ext
  conv_rhs => rw [← Units.coeHom_apply (M := k), map_prod]; simp only [Units.coeHom_apply, Units.val_pow_eq_pow_val]
  let R := Q.integers
  have : IsScalarTower R K F := TauCeti.Place.isScalarTowerIntegersExtension F Q
  let S := integralClosure R F
  have : IsFractionRing S F := TauCeti.Place.isFractionRing_integralClosure F Q
  have : IsDedekindDomain S := TauCeti.Place.isDedekindDomain_integralClosure F Q
  have : Module.Finite R S := TauCeti.Place.moduleFinite_integralClosure (F' := F) Q
  have hf_mem : (f : F) ∈ S := mem_integralClosure_of_forall_restrict_ord_nonneg Q (f : F) fun P hP ↦ (hf P hP).ge
  let fS : S := ⟨(f : F), hf_mem⟩
  let bS := TauCeti.Place.integralClosureFinBasis F Q
  let bF := TauCeti.Place.localIntegralBasis F Q
  have hnorm_RK : Algebra.norm K (f : F) = algebraMap R K (Algebra.norm R fS) := by
    rw [Algebra.norm_apply, Algebra.norm_apply, ← LinearMap.det_toMatrix bF, ← LinearMap.det_toMatrix bS]
    have hmat : LinearMap.toMatrix bF bF (Algebra.lmul K F (f : F)) =
        Matrix.map (LinearMap.toMatrix bS bS (Algebra.lmul R S fS)) (algebraMap R K) := by
      ext i j
      rw [LinearMap.toMatrix_apply, Matrix.map_apply, LinearMap.toMatrix_apply]
      change bF.repr ((f : F) * bF j) i = algebraMap R K (bS.repr (fS * bS j) i)
      rw [TauCeti.Place.localIntegralBasis_apply]
      exact TauCeti.Place.localIntegralBasis_repr_algebraMap F Q (fS * bS j) i
    rw [hmat, RingHom.map_det, RingHom.mapMatrix_apply]
  let 𝔭 := IsDiscreteValuationRing.maximalIdeal R
  let E := R ⧸ 𝔭.asIdeal
  have : 𝔭.asIdeal.IsMaximal := 𝔭.isMaximal
  let : Field E := Ideal.Quotient.field 𝔭.asIdeal
  let I : Ideal S := Ideal.map (algebraMap R S) 𝔭.asIdeal
  let B := S ⧸ I
  have hfinB : FiniteDimensional E B := Module.Finite.of_basis (quotientBasisOfBasis bS 𝔭.asIdeal)
  have hnorm_EB : Ideal.Quotient.mk 𝔭.asIdeal (Algebra.norm R fS) =
      LinearMap.det (Algebra.lmul E B (Ideal.Quotient.mk I fS)) :=
    Algebra.norm_apply R fS ▸ det_lmul_mk_eq_mk_norm bS 𝔭.asIdeal fS
  let sF := (TauCeti.Place.finite_setOf_restrict_eq (k' := k) (F' := F) k K Q).toFinset
  have hSint : ∀ (P : sF) (s : S), algebraMap S F s ∈ P.1.integers := fun P s ↦ by
    have hPQ := (TauCeti.Place.finite_setOf_restrict_eq (k' := k) (F' := F) k K Q).mem_toFinset.mp P.2
    exact TauCeti.Place.algebraMap_mem_integers_of_mem_integralClosure k K P.1 ⟨(s : F), hPQ ▸ s.2⟩
  let 𝔓_of : sF → HeightOneSpectrum S := fun P ↦ P.1.center (hSint P)
  have hLies : ∀ P : sF, (𝔓_of P).asIdeal.LiesOver 𝔭.asIdeal := fun P ↦ by
    have hPQ := (TauCeti.Place.finite_setOf_restrict_eq (k' := k) (F' := F) k K Q).mem_toFinset.mp P.2
    refine ⟨Ideal.ext fun r ↦ ?_⟩
    change r ∈ 𝔭.asIdeal ↔ algebraMap R S r ∈ (𝔓_of P).asIdeal
    symm
    rw [TauCeti.Place.mem_center_asIdeal, IsLocalRing.eq_maximalIdeal 𝔭.isMaximal,
      TauCeti.Place.mem_maximalIdeal_iff_valuation_lt_one,
      show P.1.valuation (algebraMap S F (algebraMap R S r)) =
        Q.valuation (r : K) ^ TauCeti.Place.ramificationIdx K P.1 from by
        rw [show algebraMap S F (algebraMap R S r) = algebraMap K F (r : K) from rfl,
          TauCeti.Place.valuation_algebraMap_restrict k K P.1 (r : K), hPQ]]
    have hle1 : Q.valuation (r : K) ≤ 1 := Q.mem_integers_iff.mp r.2
    have he_pos := TauCeti.Place.ramificationIdx_pos K P.1
    exact ⟨fun hlt ↦ (eq_or_lt_of_le hle1).resolve_left fun heq ↦ by simp [heq] at hlt,
      fun hlt ↦ pow_lt_one₀ zero_le hlt he_pos.ne'⟩
  have hMapLe : ∀ P : sF, I ≤ (𝔓_of P).asIdeal ^ TauCeti.Place.ramificationIdx K P.1 := fun P ↦ by
    have : (𝔓_of P).asIdeal.LiesOver 𝔭.asIdeal := hLies P
    rw [TauCeti.Place.ramificationIdx_eq_ramificationIdx_center (R := R) k K P.1 (hSint P)]
    apply Ideal.le_of_dvd
    rw [show I = Ideal.map (algebraMap R S) 𝔭.asIdeal from rfl,
      Ideal.map_algebraMap_eq_finsetProd_pow (R := S) 𝔭.ne_bot]
    exact Finset.dvd_prod_of_mem (fun J : Ideal S ↦ J ^ J.ramificationIdx R)
      (Set.mem_toFinset.mpr ⟨(𝔓_of P).isPrime, hLies P⟩)
  have hLiesLe : ∀ P : sF, I ≤ (𝔓_of P).asIdeal := fun P ↦ Ideal.map_le_of_le_comap (le_of_eq (hLies P).over)
  let : Algebra k S := RingHom.toAlgebra ((algebraMap R S).comp (algebraMap k R))
  have : IsScalarTower k R S := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have : IsScalarTower k S F := IsScalarTower.of_algebraMap_eq fun c ↦ by
    change algebraMap k F c = algebraMap S F (algebraMap R S (algebraMap k R c))
    have hcR : (algebraMap k R c : K) = algebraMap k K c := IsScalarTower.algebraMap_apply k R K c
    rw [show algebraMap S F (algebraMap R S (algebraMap k R c)) = algebraMap K F (algebraMap k R c : K) from rfl,
      hcR, ← IsScalarTower.algebraMap_apply k K F c]
  have hQ_ofPrime := ofPrime_maximalIdeal Q
  let eQ : sF ≃ {P' : TauCeti.Place k F // P'.restrict k K = TauCeti.Place.ofPrime k K 𝔭} :=
    { toFun P := ⟨P.1, ((TauCeti.Place.finite_setOf_restrict_eq (k' := k) (F' := F) k K Q).mem_toFinset.mp P.2).trans
        hQ_ofPrime.symm⟩
      invFun P' := ⟨P'.1, (TauCeti.Place.finite_setOf_restrict_eq (k' := k) (F' := F) k K Q).mem_toFinset.mpr
        (P'.2.trans hQ_ofPrime)⟩
      left_inv _ := rfl
      right_inv _ := rfl }
  let ePrimes : sF ≃ 𝔭.asIdeal.primesOver S :=
    eQ.trans (TauCeti.Place.restrictOfPrimeEquivPrimesOver k K 𝔭)
  have hePrimes_val : ∀ P : sF, (ePrimes P).1 = (𝔓_of P).asIdeal := fun P ↦ by
    dsimp only [ePrimes, eQ, Equiv.trans_apply]
    rw [TauCeti.Place.restrictOfPrimeEquivPrimesOver_apply_coe]
    ext s; change s ∈ (P.1.center _).asIdeal ↔ s ∈ (𝔓_of P).asIdeal; rw [TauCeti.Place.mem_center_asIdeal]
  have hprod_eq : ∏ P : sF, (𝔓_of P).asIdeal ^ TauCeti.Place.ramificationIdx K P.1 = I := by
    change ∏ P : sF, (𝔓_of P).asIdeal ^ TauCeti.Place.ramificationIdx K P.1 = Ideal.map (algebraMap R S) 𝔭.asIdeal
    rw [Ideal.map_algebraMap_eq_finsetProd_pow (R := S) 𝔭.ne_bot, ← Finset.prod_set_coe]
    refine Fintype.prod_equiv ePrimes _ (fun J ↦ (J : Ideal S) ^ (J : Ideal S).ramificationIdx R) fun P ↦ ?_
    have : (𝔓_of P).asIdeal.LiesOver 𝔭.asIdeal := hLies P
    rw [TauCeti.Place.ramificationIdx_eq_ramificationIdx_center (R := R) k K P.1 (hSint P), hePrimes_val P]
  have hcoprime : Pairwise fun P₁ P₂ : sF ↦ (𝔓_of P₁).asIdeal ≠ (𝔓_of P₂).asIdeal := fun _ _ hne heq ↦
    hne (Subtype.ext (TauCeti.Place.center_injective _ (hSint _) (hSint _) (HeightOneSpectrum.ext heq)))
  have hE_eq : Ideal.Quotient.mk 𝔭.asIdeal (Algebra.norm R fS) =
      ∏ P : sF, (letI := quotientAlgebraOfMapLe 𝔭.asIdeal (𝔓_of P).asIdeal (hLiesLe P)
        LinearMap.det (Algebra.lmul E (S ⧸ (𝔓_of P).asIdeal) (Ideal.Quotient.mk (𝔓_of P).asIdeal fS))) ^
          TauCeti.Place.ramificationIdx K P.1 :=
    hnorm_EB.trans (det_lmul_crt_pow 𝔭.asIdeal 𝔓_of (fun P ↦ TauCeti.Place.ramificationIdx K P.1)
      hcoprime hprod_eq hMapLe hLiesLe hfinB fS)
  let eQ_res : E ≃ₐ[k] Q.ResidueField := Ideal.quotientEquivAlgOfEq k (IsLocalRing.eq_maximalIdeal 𝔭.isMaximal)
  have : FiniteDimensional k Q.ResidueField := TauCeti.Place.finiteDimensional_residueField Q hK
  have : FiniteDimensional k E := Module.Finite.equiv eQ_res.symm.toLinearEquiv
  have hLHS : Algebra.norm k (Ideal.Quotient.mk 𝔭.asIdeal (Algebra.norm R fS)) =
      (normResidue Q (normUnit K f) hQ_unit : k) := by
    rw [← Algebra.norm_eq_of_algEquiv eQ_res, coe_normResidue,
      show eQ_res (Ideal.Quotient.mk 𝔭.asIdeal (Algebra.norm R fS)) =
        (residueUnit Q (normUnit K f) hQ_unit : Q.ResidueField) from by
        rw [coe_residueUnit]; exact congrArg (IsLocalRing.residue Q.integers) (Subtype.ext hnorm_RK.symm)]
  rw [← hLHS, hE_eq, map_prod]
  refine Finset.prod_congr rfl fun P _ ↦ ?_
  rw [map_pow]
  have hPQ := (TauCeti.Place.finite_setOf_restrict_eq (k' := k) (F' := F) k K Q).mem_toFinset.mp P.2
  exact congrArg (· ^ TauCeti.Place.ramificationIdx K P.1)
    (residue_det_lmul_eq_normResidue hK Q f P.1 hPQ (hf P.1 hPQ) hf_mem 𝔭 (hSint P) (hLiesLe P)
      (finiteDimensional_quotient_of_le 𝔭.asIdeal (𝔓_of P).asIdeal (hLiesLe P) hfinB))

private theorem divisorEval_norm_eq
    (hF : TauCeti.IsFunctionField k F) (hK : TauCeti.IsFunctionField k K)
    (g : Kˣ) (f : Fˣ)
    (hdisj : Disjoint
      (TauCeti.Divisor.principal hF (Units.map (algebraMap K F).toMonoidHom g)).support
      (TauCeti.Divisor.principal hF f).support) :
    divisorEval (TauCeti.Divisor.principal hF (Units.map (algebraMap K F).toMonoidHom g)) f =
      divisorEval (TauCeti.Divisor.principal hK g) (normUnit K f) ∧
    divisorEval (TauCeti.Divisor.principal hF f) (Units.map (algebraMap K F).toMonoidHom g) =
      divisorEval (TauCeti.Divisor.principal hK (normUnit K f)) g := by
  classical
  have hmap_ord : ∀ (P : TauCeti.Place k F) (u : Kˣ),
      P.ord (algebraMap K F (u : K)) = (TauCeti.Place.ramificationIdx K P : ℤ) * (P.restrict k K).ord (u : K) :=
    fun P u ↦ TauCeti.Place.ord_algebraMap_restrict k K P u
  constructor
  · have hQ_f_zero : ∀ Q ∈ (TauCeti.Divisor.principal hK g).support,
        ∀ P : TauCeti.Place k F, P.restrict k K = Q → P.ord (f : F) = 0 := fun Q hQ P hPQ ↦ by
      rw [TauCeti.Divisor.mem_support_principal_iff] at hQ
      have hP_mem : P ∈ (TauCeti.Divisor.principal hF (Units.map (algebraMap K F).toMonoidHom g)).support := by
        rw [TauCeti.Divisor.mem_support_principal_iff]; change P.ord (algebraMap K F (g : K)) ≠ 0
        rw [hmap_ord P g, hPQ]
        exact mul_ne_zero (Nat.cast_ne_zero.mpr (TauCeti.Place.ramificationIdx_pos K P).ne') hQ
      have hnot := Finset.disjoint_left.mp hdisj hP_mem
      rwa [TauCeti.Divisor.mem_support_principal_iff, not_ne_iff] at hnot
    have hQ_norm_zero : ∀ Q ∈ (TauCeti.Divisor.principal hK g).support, Q.ord (Algebra.norm K (f : F)) = 0 :=
      fun Q hQ ↦ by
        rw [ord_norm_eq_sum_relativeDegree_mul_ord hF hK]
        exact Finset.sum_eq_zero fun P hP ↦ by
          rw [hQ_f_zero Q hQ P ((TauCeti.Place.finite_setOf_restrict_eq k K Q).mem_toFinset.mp hP), mul_zero]
    rw [divisorEval, divisorEval, Finsupp.prod, Finsupp.prod]
    have hmaps : ∀ P ∈ (TauCeti.Divisor.principal hF (Units.map (algebraMap K F).toMonoidHom g)).support,
        P.restrict k K ∈ (TauCeti.Divisor.principal hK g).support := fun P hP ↦ by
      rw [TauCeti.Divisor.mem_support_principal_iff] at hP ⊢
      intro h0; apply hP; change P.ord (algebraMap K F (g : K)) = 0; rw [hmap_ord P g, h0, mul_zero]
    rw [← Finset.prod_fiberwise_of_maps_to hmaps]
    refine Finset.prod_congr rfl fun Q hQ ↦ ?_
    have hfilter : ({P ∈ (TauCeti.Divisor.principal hF (Units.map (algebraMap K F).toMonoidHom g)).support |
          P.restrict k K = Q} : Finset (TauCeti.Place k F)) =
        (TauCeti.Place.finite_setOf_restrict_eq k K Q).toFinset := by
      ext P
      simp only [Finset.mem_filter, Set.Finite.mem_toFinset, Set.mem_ofPred_eq,
        TauCeti.Divisor.mem_support_principal_iff]
      refine ⟨fun h ↦ h.2, fun hPQ ↦ ⟨?_, hPQ⟩⟩
      change P.ord (algebraMap K F (g : K)) ≠ 0
      rw [hmap_ord P g, hPQ]
      exact mul_ne_zero (Nat.cast_ne_zero.mpr (TauCeti.Place.ramificationIdx_pos K P).ne')
        ((TauCeti.Divisor.mem_support_principal_iff hK).mp hQ)
    rw [hfilter]
    change ∏ P ∈ (TauCeti.Place.finite_setOf_restrict_eq k K Q).toFinset,
        normResidueOrOne P f ^ (TauCeti.Divisor.principal hF (Units.map (algebraMap K F).toMonoidHom g)).coeff P =
      normResidueOrOne Q (normUnit K f) ^ (TauCeti.Divisor.principal hK g).coeff Q
    rw [TauCeti.Divisor.coeff_principal, normResidueOrOne_of_ord_eq_zero Q _ (hQ_norm_zero Q hQ),
      normResidue_norm_eq_prod_pow_ramificationIdx hF hK Q f (hQ_f_zero Q hQ) (hQ_norm_zero Q hQ),
      ← Finset.prod_zpow, ← Finset.prod_attach (TauCeti.Place.finite_setOf_restrict_eq k K Q).toFinset]
    refine Finset.prod_congr rfl fun P _ ↦ ?_
    have hPQ := (TauCeti.Place.finite_setOf_restrict_eq k K Q).mem_toFinset.mp P.2
    rw [← zpow_natCast, ← zpow_mul, TauCeti.Divisor.coeff_principal,
      normResidueOrOne_of_ord_eq_zero P.1 f (hQ_f_zero Q hQ P.1 hPQ)]
    congr 1; rw [Units.coe_map]; change (P.1).ord (algebraMap K F (g : K)) = _; rw [hmap_ord P.1 g, hPQ]
  · set s := (TauCeti.Divisor.principal hF f).support
    set t := s.image (fun P : TauCeti.Place k F ↦ P.restrict k K)
    have hQ_g_zero : ∀ Q ∈ t, Q.ord (g : K) = 0 := fun Q hQ ↦ by
      obtain ⟨P, hPs, hPQ⟩ := Finset.mem_image.mp hQ
      have hnot := Finset.disjoint_right.mp hdisj hPs
      rw [TauCeti.Divisor.mem_support_principal_iff, not_ne_iff] at hnot
      change P.ord (algebraMap K F (g : K)) = 0 at hnot
      rw [hmap_ord P g, hPQ, mul_eq_zero] at hnot
      exact hnot.resolve_left (Nat.cast_ne_zero.mpr (TauCeti.Place.ramificationIdx_pos K P).ne')
    have hfiber : ∀ Q ∈ t,
        (∏ P ∈ s with P.restrict k K = Q,
          normResidueOrOne P (Units.map (algebraMap K F).toMonoidHom g) ^
            (TauCeti.Divisor.principal hF f).coeff P) =
        normResidueOrOne Q g ^ (TauCeti.Divisor.principal hK (normUnit K f)).coeff Q := fun Q hQ ↦ by
      let fib := (TauCeti.Place.finite_setOf_restrict_eq (k' := k) (F' := F) k K Q).toFinset
      have hprod_sub :
          (∏ P ∈ s with P.restrict k K = Q,
            normResidueOrOne P (Units.map (algebraMap K F).toMonoidHom g) ^
              (TauCeti.Divisor.principal hF f).coeff P) =
          ∏ P ∈ fib, normResidueOrOne P (Units.map (algebraMap K F).toMonoidHom g) ^
            (TauCeti.Divisor.principal hF f).coeff P := by
        refine Finset.prod_subset (fun P hP ↦ by
          simp only [Finset.mem_filter, Set.Finite.mem_toFinset, Set.mem_ofPred_eq, fib] at hP ⊢; exact hP.2)
          fun P hPfib hPnot ↦ ?_
        have hnot_s : P ∉ s := fun hPs ↦ hPnot (Finset.mem_filter.mpr
          ⟨hPs, (TauCeti.Place.finite_setOf_restrict_eq k K Q).mem_toFinset.mp hPfib⟩)
        rw [TauCeti.Divisor.mem_support_principal_iff, not_ne_iff] at hnot_s
        rw [TauCeti.Divisor.coeff_principal, hnot_s, zpow_zero]
      have hQ0 := hQ_g_zero Q hQ
      have hprod_tower :
          (∏ P ∈ fib, normResidueOrOne P (Units.map (algebraMap K F).toMonoidHom g) ^
            (TauCeti.Divisor.principal hF f).coeff P) =
          ∏ P ∈ fib, normResidue Q g hQ0 ^ ((TauCeti.Place.relativeDegree k K P : ℤ) * P.ord (f : F)) :=
        Finset.prod_congr rfl fun P hPfib ↦ by
          have hPQ := (TauCeti.Place.finite_setOf_restrict_eq k K Q).mem_toFinset.mp hPfib
          have hxP : P.ord (algebraMap K F (g : K)) = 0 := by rw [hmap_ord P g, hPQ, hQ0, mul_zero]
          rw [normResidueOrOne_of_ord_eq_zero P _ hxP, normResidue_algebraMap_tower hF hK hPQ g hQ0 hxP,
            TauCeti.Divisor.coeff_principal, ← zpow_natCast, ← zpow_mul]
      have hzpow_sum : ∀ (s : Finset (TauCeti.Place k F)) (a : kˣ) (e : TauCeti.Place k F → ℤ),
          ∏ P ∈ s, a ^ e P = a ^ ∑ P ∈ s, e P := fun s a e ↦ by
        induction s using Finset.induction_on with
        | empty => simp
        | @insert P s hP ih => rw [Finset.prod_insert hP, Finset.sum_insert hP, zpow_add, ih]
      rw [hprod_sub, hprod_tower, hzpow_sum, normResidueOrOne_of_ord_eq_zero Q g hQ0,
        TauCeti.Divisor.coeff_principal]
      congr 1; exact (ord_norm_eq_sum_relativeDegree_mul_ord hF hK Q f).symm
    have ht_sub : (TauCeti.Divisor.principal hK (normUnit K f)).support ⊆ t := fun Q hQ ↦ by
      rw [TauCeti.Divisor.mem_support_principal_iff] at hQ
      change Q.ord (Algebra.norm K (f : F)) ≠ 0 at hQ
      rw [ord_norm_eq_sum_relativeDegree_mul_ord hF hK] at hQ
      obtain ⟨P, hPfib, hPne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hQ
      exact Finset.mem_image.mpr ⟨P, (TauCeti.Divisor.mem_support_principal_iff hF).mpr
        (fun h0 ↦ hPne (by rw [h0, mul_zero])),
        (TauCeti.Place.finite_setOf_restrict_eq k K Q).mem_toFinset.mp hPfib⟩
    rw [divisorEval, divisorEval, Finsupp.prod, Finsupp.prod,
      ← Finset.prod_fiberwise_of_maps_to (s := s) (t := t) (g := fun P : TauCeti.Place k F ↦ P.restrict k K)
        (fun P hP ↦ Finset.mem_image_of_mem _ hP)]
    change (∏ Q ∈ t, ∏ P ∈ s with P.restrict k K = Q,
        normResidueOrOne P (Units.map (algebraMap K F).toMonoidHom g) ^ (TauCeti.Divisor.principal hF f).coeff P) =
      ∏ Q ∈ (TauCeti.Divisor.principal hK (normUnit K f)).support,
        normResidueOrOne Q g ^ (TauCeti.Divisor.principal hK (normUnit K f)).coeff Q
    rw [Finset.prod_congr rfl hfiber]
    refine (Finset.prod_subset ht_sub fun Q _ hQnot ↦ ?_).symm
    rw [TauCeti.Divisor.mem_support_principal_iff, not_ne_iff] at hQnot
    rw [TauCeti.Divisor.coeff_principal, hQnot, zpow_zero]

end SeparableTower

end FieldTower

private theorem weil_reciprocity_eval_of_isSeparable {k F : Type*} [Field k] [Field F]
    [Algebra k F] (hF : TauCeti.IsFunctionField k F) (f g : Fˣ)
    (hg : Transcendental k (g : F)) (hsep : Algebra.IsSeparable k⟮(g : F)⟯ F)
    (hdisj : Disjoint (TauCeti.Divisor.principal hF f).support
      (TauCeti.Divisor.principal hF g).support) :
    divisorEval (TauCeti.Divisor.principal hF g) f =
      divisorEval (TauCeti.Divisor.principal hF f) g := by
  let K := k⟮(g : F)⟯
  have hK : TauCeti.IsFunctionField k K := hg.isFunctionField_adjoin
  have : FiniteDimensional K F := hF.finiteDimensional_adjoin hg
  let gK : Kˣ := Units.mk0 ⟨(g : F), IntermediateField.mem_adjoin_simple_self k (g : F)⟩
    (fun h ↦ g.ne_zero (congrArg Subtype.val h))
  have hgK : Units.map (algebraMap K F).toMonoidHom gK = g := Units.ext rfl
  have hnorm := divisorEval_norm_eq hF hK gK f (hgK.symm ▸ hdisj.symm)
  rw [hgK] at hnorm
  rw [hnorm.1, hnorm.2]
  let e : K ≃ₐ[k] RatFunc k := (RatFunc.algEquivOfTranscendental (g : F) hg).symm
  let τ := TauCeti.Place.equivOfRingEquiv (RingEquiv.refl k) e.toRingEquiv e.commutes
  have hKR : TauCeti.IsFunctionField k (RatFunc k) := TauCeti.IsFunctionField.ratFunc k
  have he_p1 : (TauCeti.Divisor.principal hK gK).mapDomain τ =
      TauCeti.Divisor.principal hKR (Units.map e.toMonoidHom gK) := by
    rw [← Finsupp.equivMapDomain_eq_mapDomain]
    exact TauCeti.Divisor.domCongr_equivOfRingEquiv_principal (RingEquiv.refl k) e.toRingEquiv e.commutes hK hKR gK
  have he_p2 : (TauCeti.Divisor.principal hK (normUnit K f)).mapDomain τ =
      TauCeti.Divisor.principal hKR (Units.map e.toMonoidHom (normUnit K f)) := by
    rw [← Finsupp.equivMapDomain_eq_mapDomain]
    exact TauCeti.Divisor.domCongr_equivOfRingEquiv_principal (RingEquiv.refl k) e.toRingEquiv
      e.commutes hK hKR (normUnit K f)
  rw [divisorEval_congr e (TauCeti.Divisor.principal hK gK) (normUnit K f),
    divisorEval_congr e (TauCeti.Divisor.principal hK (normUnit K f)) gK, he_p1, he_p2]
  have hdisjK : Disjoint (TauCeti.Divisor.principal hK gK).support
      (TauCeti.Divisor.principal hK (normUnit K f)).support :=
    Finset.disjoint_left.mpr fun Q hQg hQf ↦ by
      rw [TauCeti.Divisor.mem_support_principal_iff] at hQg hQf
      change Q.ord (Algebra.norm K (f : F)) ≠ 0 at hQf
      rw [ord_norm_eq_sum_relativeDegree_mul_ord hF hK] at hQf
      obtain ⟨P, hPfib, hPne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hQf
      have hPQ := (TauCeti.Place.finite_setOf_restrict_eq k K Q).mem_toFinset.mp hPfib
      have hg_ne : P.ord (g : F) ≠ 0 := by
        change P.ord (algebraMap K F (gK : K)) ≠ 0
        rw [TauCeti.Place.ord_algebraMap_restrict k K P gK, hPQ]
        exact mul_ne_zero (Nat.cast_ne_zero.mpr (TauCeti.Place.ramificationIdx_pos K P).ne') hQg
      exact Finset.disjoint_left.mp hdisj
        ((TauCeti.Divisor.mem_support_principal_iff hF).mpr fun h0 ↦ hPne (by rw [h0, mul_zero]))
        ((TauCeti.Divisor.mem_support_principal_iff hF).mpr hg_ne)
  have hdisjR : Disjoint
      (TauCeti.Divisor.principal hKR (Units.map e.toMonoidHom (normUnit K f))).support
      (TauCeti.Divisor.principal hKR (Units.map e.toMonoidHom gK)).support := by
    rw [← he_p2, ← he_p1, ← Finsupp.equivMapDomain_eq_mapDomain, ← Finsupp.equivMapDomain_eq_mapDomain]
    refine Finset.disjoint_left.mpr fun Q hQ2 hQ1 ↦ ?_
    obtain ⟨Q₂, rfl⟩ := τ.surjective Q
    rw [Finsupp.mem_support_iff, Finsupp.equivMapDomain_apply] at hQ2 hQ1
    exact Finset.disjoint_left.mp hdisjK (Finsupp.mem_support_iff.mpr hQ1) (Finsupp.mem_support_iff.mpr hQ2)
  exact weil_reciprocity_eval_ratFunc (Units.map e.toMonoidHom (normUnit K f))
    (Units.map e.toMonoidHom gK) hdisjR

theorem weil_reciprocity_eval {k F : Type*} [Field k] [PerfectField k] [Field F] [Algebra k F]
    (hF : TauCeti.IsFunctionField k F) (f g : Fˣ)
    (hdisj : Disjoint (TauCeti.Divisor.principal hF f).support
      (TauCeti.Divisor.principal hF g).support) :
    divisorEval (TauCeti.Divisor.principal hF g) f =
      divisorEval (TauCeti.Divisor.principal hF f) g := by
  by_cases halg : IsAlgebraic k (g : F)
  · rw [TauCeti.Divisor.principal_eq_zero_of_isAlgebraic hF halg, divisorEval_zero,
      divisorEval_principal_algebraMap_of_isAlgebraic hF f g halg]
  · have key : ∀ (n : ℕ) (g : Fˣ) (hg : Transcendental k (g : F)),
        Disjoint (TauCeti.Divisor.principal hF f).support (TauCeti.Divisor.principal hF g).support →
        (have _ := hF.finiteDimensional_adjoin hg; Module.finrank k⟮(g : F)⟯ F = n) →
        divisorEval (TauCeti.Divisor.principal hF g) f =
          divisorEval (TauCeti.Divisor.principal hF f) g := by
      intro n
      induction n using Nat.strong_induction_on with
      | _ n ih =>
        intro g hg_trans hdisj hn
        have : FiniteDimensional k⟮(g : F)⟯ F := hF.finiteDimensional_adjoin hg_trans
        by_cases hsep : Algebra.IsSeparable k⟮(g : F)⟯ F
        · exact weil_reciprocity_eval_of_isSeparable hF f g hg_trans hsep hdisj
        · obtain ⟨p, hExp⟩ := ExpChar.exists F
          cases hExp with
          | zero =>
            exfalso
            have : CharZero k⟮(g : F)⟯ := ⟨fun a b hab ↦
              Nat.cast_injective (R := F) <| by simpa using congrArg (algebraMap k⟮(g : F)⟯ F) hab⟩
            exact hsep inferInstance
          | prime hprime =>
            have : Fact p.Prime := ⟨hprime⟩
            have hmem := not_not.mp
              ((hF.isSeparable_adjoin_iff_notMem_fieldRange_frobenius p (g : F)).not.mp hsep)
            obtain ⟨u, hu⟩ := RingHom.mem_fieldRange.mp hmem
            have hu' : u ^ p = (g : F) := by simpa [frobenius_def] using hu
            have hu0 : u ≠ 0 := fun h0 ↦ g.ne_zero (by rw [← hu', h0, zero_pow hprime.ne_zero])
            let u₀ : Fˣ := Units.mk0 u hu0
            have hgu : u₀ ^ p = g := Units.ext hu'
            have hu_trans : Transcendental k u := fun h ↦ hg_trans (hu' ▸ h.isIntegral.pow p).isAlgebraic
            have : FiniteDimensional k⟮u⟯ F := hF.finiteDimensional_adjoin hu_trans
            have hle : k⟮(g : F)⟯ ≤ k⟮u⟯ := IntermediateField.adjoin_simple_le_iff.mpr
              (hu' ▸ pow_mem (IntermediateField.mem_adjoin_simple_self k u) p)
            have hrank_mul : IntermediateField.relfinrank k⟮(g : F)⟯ k⟮u⟯ * Module.finrank k⟮u⟯ F = n :=
              hn ▸ IntermediateField.relfinrank_mul_finrank_top hle
            have hrel : IntermediateField.relfinrank k⟮(g : F)⟯ k⟮u⟯ = p := by
              rw [show k⟮(g : F)⟯ = k⟮u ^ p⟯ from congrArg (fun z : F ↦ k⟮z⟯) hu'.symm]
              exact hu_trans.relfinrank_adjoin_pow_adjoin p
            have hlt : Module.finrank k⟮u⟯ F < n := by
              have := hprime.two_le; have := Module.finrank_pos (R := k⟮u⟯) (M := F); nlinarith
            have hdiv_g : TauCeti.Divisor.principal hF g = (p : ℤ) • TauCeti.Divisor.principal hF u₀ := by
              rw [← hgu, ← zpow_natCast, TauCeti.Divisor.principal_zpow]
            have hdisj_u : Disjoint (TauCeti.Divisor.principal hF f).support
                (TauCeti.Divisor.principal hF u₀).support :=
              Finset.disjoint_left.mpr fun P hPf hPu ↦ by
                apply Finset.disjoint_left.mp hdisj hPf
                rw [hdiv_g, Finsupp.mem_support_iff, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul]
                change (p : ℤ) * (TauCeti.Divisor.principal hF u₀).coeff P ≠ 0
                rw [TauCeti.Divisor.coeff_principal]
                exact mul_ne_zero (Int.natCast_ne_zero.mpr hprime.ne_zero)
                  ((TauCeti.Divisor.mem_support_principal_iff hF).mp hPu)
            have hIH := ih (Module.finrank k⟮u⟯ F) hlt u₀ hu_trans hdisj_u rfl
            rw [← hgu, ← zpow_natCast, TauCeti.Divisor.principal_zpow, divisorEval_zsmul,
              zpow_natCast, divisorEval_eq_eval, divisorEval_eq_eval, TauCeti.Divisor.eval_zpow,
              ← divisorEval_eq_eval, zpow_natCast, hIH, divisorEval_eq_eval]
    have : FiniteDimensional k⟮(g : F)⟯ F := hF.finiteDimensional_adjoin halg
    exact key (Module.finrank k⟮(g : F)⟯ F) g halg hdisj rfl

end GeneralWeilReciprocity

end WeilReciprocity

end Kummer
