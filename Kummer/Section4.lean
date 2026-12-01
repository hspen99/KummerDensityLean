/-
Copyright (c) 2026 Kummer Formalisation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Kummer.AppendixA
public import Kummer.Section3
import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.FunctionField.Divisor.Class
import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.FunctionField.Translation.Map
import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.FunctionField.Translation.Place
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.BaseChange.Basic
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.BaseChange.Degree
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.BaseChange.Separability
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Frobenius.Reduction
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Frobenius.Translation
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Neg
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.OneSubFrobenius.TautologicalPoint
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.PointHom.Kernel
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Unramified
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.VariableChange
import TauCeti.FieldTheory.FunctionField.ConstantExtension.Degree
import TauCeti.FieldTheory.FunctionField.ConstantExtension.Unramified
import TauCeti.FieldTheory.FunctionField.ConstantField
import TauCeti.FieldTheory.FunctionField.Different.Basic
import TauCeti.FieldTheory.FunctionField.Different.Divisor
import TauCeti.FieldTheory.FunctionField.Divisor.Conorm
import TauCeti.FieldTheory.FunctionField.Divisor.Principal
import TauCeti.FieldTheory.FunctionField.Place.Extension.Degree
import TauCeti.FieldTheory.FunctionField.Place.Extension.Tower
import TauCeti.FieldTheory.IntermediateField.FieldRange
import TauCeti.FieldTheory.IntermediateField.LinearDisjoint
import TauCeti.FieldTheory.RatFunc.Map
import Mathlib.FieldTheory.KummerExtension
import Mathlib.FieldTheory.Perfect
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed

/-!
# Section 4: Spanning conditions via abelian covers

Formalizes §4 of `p_adic_Kummer_density_v2-2.pdf`:
- **§4.1 Geometric connectedness (`lemma_4_1`, `lemma_4_1_subcover`)**: Pullback covers of
  separable isogenies `λᵢ : Bᵢ → E_d` (and subcovers thereof) along `(ϕ₁ - R₁, ϕ₂ - R₂)` under
  `HypothesesH0ToH2 H` when `Nat.Coprime deg(λ) (p * H.c_ker)` (or additionally for `p ∣ deg(λ)`
  given explicit `p`-primary disjointness).
- **§4.2 Frobenius and pullback covers (`lemma_4_2`)**: For `U ≤ G = E_d(𝔽_p)` and `R ∈ G²`,
  construction of `X_U^R / 𝔽_p(C_d)` as an unramified abelian cover with Galois group
  `(G ⧸ U) × (G ⧸ U)` and Frobenius formula `placeFrob(c) = [Φ(c) - R]`.
- **§4.3 Equidistribution in cosets (`prop_4_3` and `HyperellipticAffinePoint` corollaries)**:
  Bounds for `#{c : Φ(c) ∈ R + H}` via Lemma A.7.

## Note on the `ℓ = p` case under `HypothesesH0ToH2`

In `Kummer.HypothesesH0ToH2`, `(H2)` bounds `#ker(goodPrimeUSum)` over `𝔽̄_p`, which captures
the prime-to-`p` part of the component group `K/K⁰ = (ker u)^∨` (and suffices unconditionally
whenever `p ∤ deg(λ)`, including in §7 where `a_p(E) ≠ ±1` and §8 where `2 ∣ #G`). A purely
mod-`p` `k`-point condition cannot detect an infinitesimal `µ_p ⊆ ker(u_p)` whose Cartier dual
is an étale `ℤ/pℤ ⊆ K/K⁰`, so the `p ∣ deg(λ)` case requires either `Nat.Coprime deg(λ) p`
(automatically satisfied in §§7–8) or an explicit `p`-disjointness hypothesis (both provided).
-/

@[expose] public section

open WeierstrassCurve WeierstrassCurve.Affine Polynomial TauCeti
open scoped Classical IntermediateField

namespace Kummer

/-! ## Section 4.1: Group, Kummer, and Base-Change Helpers -/

section FunctionFieldAndKummerHelpers

/-- Transport `TauCeti.IsFunctionField k F` across a `k`-algebra equivalence `F ≃ₐ[k] K`. -/
private theorem isFunctionField_of_algEquiv {k F K : Type*} [Field k] [Field F] [Field K]
    [Algebra k F] [Algebra k K] (e : F ≃ₐ[k] K) (hF : TauCeti.IsFunctionField k F) :
    TauCeti.IsFunctionField k K := by
  obtain ⟨x, hx⟩ := hF.exists_transcendental
  have hfin := hF.finiteDimensional_adjoin hx
  have hx_e : Transcendental k (e x) := fun ⟨p, hp0, hp⟩ ↦ hx ⟨p, hp0, e.injective (by
    simpa [Polynomial.aeval_algEquiv] using hp)⟩
  let eqKx : k⟮x⟯ ≃ₐ[k] k⟮e x⟯ :=
    { toFun := fun a ↦ ⟨e a.1, by
        have : e a.1 ∈ (k⟮x⟯).map e.toAlgHom := ⟨a.1, a.2, rfl⟩
        simpa [IntermediateField.adjoin_map, Set.image_singleton] using this⟩
      invFun := fun b ↦ ⟨e.symm b.1, by
        have : e.symm b.1 ∈ (k⟮e x⟯).map e.symm.toAlgHom := ⟨b.1, b.2, rfl⟩
        simpa [IntermediateField.adjoin_map, Set.image_singleton] using this⟩
      left_inv := fun _ ↦ Subtype.ext (e.symm_apply_apply _)
      right_inv := fun _ ↦ Subtype.ext (e.apply_symm_apply _)
      map_mul' := fun _ _ ↦ Subtype.ext (map_mul _ _ _)
      map_add' := fun _ _ ↦ Subtype.ext (map_add _ _ _)
      commutes' := fun c ↦ Subtype.ext (e.commutes c) }
  have hfin_e : FiniteDimensional k⟮e x⟯ K :=
    Module.Finite.of_equiv_equiv eqKx.toRingEquiv e.toRingEquiv (RingHom.ext fun _ ↦ rfl)
  exact IsFunctionField.of_finiteDimensional_adjoin hx_e

/-- A finite abelian group whose cardinality is divisible by a prime `ℓ` admits a surjective
homomorphism onto `ZMod ℓ`. -/
private theorem exists_surjective_addMonoidHom_zmod_of_dvd_card
    {Q : Type*} [AddCommGroup Q] [Finite Q] {ℓ : ℕ} (hℓ : ℓ.Prime) (hdvd : ℓ ∣ Nat.card Q) :
    ∃ π : Q →+ ZMod ℓ, Function.Surjective π := by
  have : Fact ℓ.Prime := ⟨hℓ⟩
  let _ : Fintype Q := Fintype.ofFinite Q
  let f : Q →+ Q := nsmulAddMonoidHom ℓ
  let S : AddSubgroup Q := f.range
  have hlt : S < ⊤ := by
    rw [lt_top_iff_ne_top]
    intro htop
    have hinj : Function.Injective f := Finite.injective_iff_surjective.mpr fun x ↦
      eq_top_iff.mp htop trivial
    obtain ⟨g, hg⟩ := exists_prime_addOrderOf_dvd_card ℓ (by simpa [Nat.card_eq_fintype_card] using hdvd)
    have hg0 : g = 0 := hinj ((addOrderOf_dvd_iff_nsmul_eq_zero.mp hg.dvd).trans (map_zero f).symm)
    rw [hg0, addOrderOf_zero] at hg
    exact hℓ.ne_one hg.symm
  let Qbar := Q ⧸ S
  have : Nontrivial Qbar := QuotientAddGroup.nontrivial_iff.mpr hlt.ne
  have hℓ_smul : ∀ q : Qbar, ℓ • q = 0 := fun q ↦ QuotientAddGroup.induction_on q fun x ↦ by
    change QuotientAddGroup.mk' S (f x) = 0
    rw [← AddMonoidHom.mem_ker, QuotientAddGroup.ker_mk']
    exact ⟨x, rfl⟩
  have hmod_smul (n : ℕ) (q : Qbar) : n • q = (n % ℓ) • q := by
    conv_lhs => rw [← Nat.div_add_mod n ℓ, add_smul, mul_comm ℓ, mul_smul, hℓ_smul, smul_zero, zero_add]
  let smulFun : ZMod ℓ → Qbar → Qbar := fun a q ↦ a.val • q
  let _ : SMul (ZMod ℓ) Qbar := ⟨smulFun⟩
  let _ : Module (ZMod ℓ) Qbar :=
    { smul := smulFun
      one_smul := fun q ↦ by change (1 : ZMod ℓ).val • q = q; rw [ZMod.val_one, one_smul]
      mul_smul := fun a b q ↦ by
        change (a * b).val • q = a.val • (b.val • q)
        rw [ZMod.val_mul, ← hmod_smul (a.val * b.val), mul_smul]
      smul_zero := fun a ↦ smul_zero a.val
      smul_add := fun a x y ↦ smul_add a.val x y
      add_smul := fun a b q ↦ by
        change (a + b).val • q = a.val • q + b.val • q
        rw [ZMod.val_add, ← hmod_smul (a.val + b.val), add_smul]
      zero_smul := fun q ↦ by change (0 : ZMod ℓ).val • q = 0; rw [ZMod.val_zero, zero_smul] }
  let b := Module.Free.chooseBasis (ZMod ℓ) Qbar
  obtain ⟨q0, hq0⟩ := exists_ne (0 : Qbar)
  obtain ⟨i, _⟩ := Finsupp.ne_iff.mp fun h ↦ hq0 (b.repr.injective (h.trans (map_zero _).symm))
  refine ⟨(b.coord i).toAddMonoidHom.comp (QuotientAddGroup.mk' S), fun c ↦ ?_⟩
  obtain ⟨x, hx⟩ := QuotientAddGroup.mk'_surjective S (c • b i)
  exact ⟨x, by simp [hx]⟩

/-- Multiplicative-group version of `exists_surjective_addMonoidHom_zmod_of_dvd_card`. -/
private theorem exists_surjective_monoidHom_zmod_of_dvd_card
    {Γ : Type*} [CommGroup Γ] [Finite Γ] {ℓ : ℕ} (hℓ : ℓ.Prime) (hdvd : ℓ ∣ Nat.card Γ) :
    ∃ π : Γ →* Multiplicative (ZMod ℓ), Function.Surjective π := by
  obtain ⟨π₀, hsurj⟩ := exists_surjective_addMonoidHom_zmod_of_dvd_card (Q := Additive Γ) hℓ
    ((Nat.card_congr Additive.toMul).symm ▸ hdvd)
  refine ⟨{ toFun := fun g ↦ Multiplicative.ofAdd (π₀ (Additive.ofMul g)),
            map_one' := by simp, map_mul' := fun _ _ ↦ by simp [ofAdd_add] }, fun y ↦ ?_⟩
  obtain ⟨x, hx⟩ := hsurj (Multiplicative.toAdd y)
  exact ⟨Additive.toMul x, by simp [hx]⟩

/-- Every unramified cyclic extension `L / K₀` of prime degree `ℓ` (`(ℓ : k) ≠ 0`) over an
elliptic curve function field `W.FunctionField ≃ₐ[k] K₀` (`k` algebraically closed) is Kummer
generated by `z ^ ℓ = f` where `div(f) = ℓ • D` with `[D] ∈ W[ℓ] \ {0}`. -/
private theorem exists_kummer_generator_of_unramified_cyclic
    {k : Type*} [Field k] [IsAlgClosed k] [DecidableEq k]
    (W : WeierstrassCurve.Affine k) [W.IsElliptic]
    {K₀ L : Type*} [Field K₀] [Field L] [Algebra k K₀] [Algebra k L] [Algebra K₀ L]
    [IsScalarTower k K₀ L] (e₀ : W.FunctionField ≃ₐ[k] K₀)
    [FiniteDimensional K₀ L] [IsGalois K₀ L]
    {ℓ : ℕ} (hℓ : ℓ.Prime) (hℓ_ne : (ℓ : k) ≠ 0)
    (e_gal : (L ≃ₐ[K₀] L) ≃* Multiplicative (ZMod ℓ))
    (hunram : ∀ Q : Place k L, Place.ramificationIdx K₀ Q = 1) :
    ∃ (z : Lˣ) (f : W.FunctionFieldˣ) (D : Divisor k W.FunctionField) (T : W.Point),
      ((z : L) ^ ℓ = algebraMap K₀ L (e₀ (f : W.FunctionField))) ∧
      ℓ • D = Divisor.principal W.isFunctionField f ∧
      (W.pointEquivDegreeZeroDivisorClass T :
        (Place.orderSystem W.isFunctionField).ClassGroup) =
        (Place.orderSystem W.isFunctionField).divisorClass D ∧
      T ≠ 0 ∧ ℓ • T = 0 := by
  have : Fact ℓ.Prime := ⟨hℓ⟩
  have : NeZero ℓ := ⟨hℓ.ne_zero⟩
  have : NeZero (ℓ : k) := ⟨hℓ_ne⟩
  have hK₀_ff : TauCeti.IsFunctionField k K₀ := isFunctionField_of_algEquiv e₀ W.isFunctionField
  have hL_ff : TauCeti.IsFunctionField k L := hK₀_ff.finite_extension
  obtain ⟨ζ₀, hζ₀⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot k ℓ
  have : IsCyclic (L ≃ₐ[K₀] L) := isCyclic_of_surjective _ e_gal.symm.surjective
  have hrank : Module.finrank K₀ L = ℓ := by
    rw [← IsGalois.card_aut_eq_finrank, Nat.card_congr (e_gal.toEquiv.trans Multiplicative.toAdd),
      Nat.card_zmod]
  have hprim : (primitiveRoots (Module.finrank K₀ L) K₀).Nonempty :=
    ⟨algebraMap k K₀ ζ₀, (mem_primitiveRoots (hrank ▸ hℓ.pos)).mpr
      (hrank ▸ hζ₀.map_of_injective (algebraMap k K₀).injective)⟩
  obtain ⟨z₀, ⟨f₀, hf₀⟩, hz₀_top⟩ := exists_root_adjoin_eq_top_of_isCyclic K₀ L hprim
  have hz₀_pow : z₀ ^ ℓ = algebraMap K₀ L f₀ := hrank ▸ hf₀.symm
  have hz₀_ne : z₀ ≠ 0 := by
    rintro rfl
    have h1 : Module.finrank K₀ L = 1 := by
      rw [← IntermediateField.finrank_top', ← hz₀_top, IntermediateField.adjoin_zero,
        IntermediateField.finrank_bot]
    exact hℓ.ne_one (hrank.symm.trans h1)
  let z : Lˣ := Units.mk0 z₀ hz₀_ne
  have hf₀_ne : f₀ ≠ 0 := fun h0 ↦ pow_ne_zero ℓ hz₀_ne (hz₀_pow.trans (by simp [h0]))
  let f : W.FunctionFieldˣ := Units.mk0 (e₀.symm f₀) (by simp [hf₀_ne])
  have hzf : (z : L) ^ ℓ = algebraMap K₀ L (e₀ (f : W.FunctionField)) := by
    change z₀ ^ ℓ = algebraMap K₀ L (e₀ (e₀.symm f₀)); rw [e₀.apply_symm_apply, hz₀_pow]
  have hdvd_ord : ∀ P : Place k W.FunctionField, (ℓ : ℤ) ∣ P.ord (f : W.FunctionField) := fun P ↦ by
    obtain ⟨Q, hQ⟩ := Place.restrict_surjective_of_finiteDimensional hK₀_ff hL_ff (P.map e₀)
    have hord : Q.ord (algebraMap K₀ L (e₀ (f : W.FunctionField))) = P.ord (f : W.FunctionField) := by
      rw [Place.ord_algebraMap_restrict k K₀ Q, hunram Q, Nat.cast_one, one_mul,
        show Q.restrict k K₀ = P.map e₀ from hQ, Place.ord_map_apply]
    exact ⟨Q.ord (z : L), by rw [← hord, ← hzf, Q.ord_pow]⟩
  let D : Divisor k W.FunctionField :=
    (Divisor.principal W.isFunctionField f).mapRange (fun n ↦ n / (ℓ : ℤ)) (by simp)
  have hℓD : ℓ • D = Divisor.principal W.isFunctionField f := by
    ext P
    change (ℓ : ℤ) * ((Divisor.principal W.isFunctionField f) P / (ℓ : ℤ)) =
      (Divisor.principal W.isFunctionField f) P
    exact Int.mul_ediv_cancel' (by
      simpa only [show (Divisor.principal W.isFunctionField f) P = P.ord (f : W.FunctionField) from
        Divisor.coeff_principal W.isFunctionField f P] using hdvd_ord P)
  have hdegD : Divisor.degree D = 0 := by
    have h : (ℓ : ℤ) * Divisor.degree D = 0 := by
      rw [← nsmul_eq_mul, ← map_nsmul, hℓD, Divisor.degree_principal]
    exact (mul_eq_zero.mp h).resolve_left (Nat.cast_ne_zero.mpr hℓ.ne_zero)
  let T : W.Point := W.pointEquivDegreeZeroDivisorClass.symm
    ⟨(Place.orderSystem W.isFunctionField).divisorClass D,
      by rw [AddMonoidHom.mem_ker, Divisor.degreeClass_divisorClass, hdegD]⟩
  have hT_class : (W.pointEquivDegreeZeroDivisorClass T :
      (Place.orderSystem W.isFunctionField).ClassGroup) =
      (Place.orderSystem W.isFunctionField).divisorClass D := by simp [T]
  have hℓT : ℓ • T = 0 := by
    apply W.pointEquivDegreeZeroDivisorClass.injective; apply Subtype.ext
    rw [map_nsmul, map_zero, ZeroMemClass.coe_zero, AddSubgroupClass.coe_nsmul, hT_class,
      ← map_nsmul, hℓD]
    exact (Place.orderSystem W.isFunctionField).divisorClass_eq_zero_iff.mpr
      ((Divisor.mem_principalSubgroup_iff W.isFunctionField).mpr ⟨f, rfl⟩)
  refine ⟨z, f, D, T, hzf, hℓD, hT_class, ?_, hℓT⟩
  intro hT0
  have hD_class0 : (Place.orderSystem W.isFunctionField).divisorClass D = 0 := by
    rw [← hT_class, hT0, map_zero, ZeroMemClass.coe_zero]
  obtain ⟨h, hh⟩ := (Divisor.mem_principalSubgroup_iff W.isFunctionField).mp
    ((Place.orderSystem W.isFunctionField).divisorClass_eq_zero_iff.mp hD_class0)
  have hf_eq : Divisor.principal W.isFunctionField f =
      Divisor.principal W.isFunctionField (h ^ ℓ) := by
    rw [← zpow_natCast, Divisor.principal_zpow, hh, natCast_zsmul, hℓD]
  obtain ⟨c, hc⟩ := Divisor.exists_units_algebraMap_mul_of_principal_eq
    W.isFunctionField (isIntegrallyClosedIn_functionField W) hf_eq
  obtain ⟨c₀, hc₀⟩ := IsAlgClosed.exists_pow_nat_eq (c : k) hℓ.pos
  let w : L := algebraMap K₀ L (e₀ (algebraMap k W.FunctionField c₀ * (h : W.FunctionField)))
  have hw_ne : w ≠ 0 := by
    have hc₀_ne : c₀ ≠ 0 := fun h0 ↦ c.ne_zero (by simpa [h0, hℓ.ne_zero] using hc₀.symm)
    simp [w, hc₀_ne, h.ne_zero]
  have hw_pow : w ^ ℓ = (z : L) ^ ℓ := by
    rw [hzf]; simp only [w, ← map_pow, mul_pow, hc₀]; congr 2; rw [hc]; simp
  have hdiv_pow : ((z : L) / w) ^ ℓ = 1 := by
    rw [div_pow, ← hw_pow, div_self (pow_ne_zero ℓ hw_ne)]
  obtain ⟨i, _, hi⟩ := (hζ₀.map_of_injective (algebraMap k L).injective).eq_pow_of_pow_eq_one hdiv_pow
  have hz₀_bot : z₀ ∈ (⊥ : IntermediateField K₀ L) := by
    rw [IntermediateField.mem_bot]
    refine ⟨algebraMap k K₀ (ζ₀ ^ i) * e₀ (algebraMap k W.FunctionField c₀ * h), ?_⟩
    rw [map_mul, ← IsScalarTower.algebraMap_apply k K₀ L, map_pow, hi, div_mul_cancel₀ _ hw_ne]
    rfl
  have htop_le : (⊤ : IntermediateField K₀ L) ≤ ⊥ :=
    hz₀_top ▸ IntermediateField.adjoin_le_iff.mpr (Set.singleton_subset_iff.mpr hz₀_bot)
  have h1 : Module.finrank K₀ L = 1 := by
    rw [← IntermediateField.topEquiv.toLinearEquiv.finrank_eq, le_antisymm htop_le bot_le,
      IntermediateField.finrank_bot]
  exact hℓ.ne_one (hrank.symm.trans h1)

section AlgHomFunctionField

variable {k A F : Type*} [Field k] [Field A] [Field F] [Algebra k A] [Algebra k F]
  (hA : TauCeti.IsFunctionField k A) (hF : TauCeti.IsFunctionField k F)
include hA hF

/-- In a function-field extension induced by `φ : A →ₐ[k] F`, `F` is finite-dimensional
over `A`. -/
private theorem finiteDimensional_of_isFunctionField_algHom (φ : A →ₐ[k] F) :
    let _ := φ.toRingHom.toAlgebra
    FiniteDimensional A F := by
  let _ := φ.toRingHom.toAlgebra
  have _ : IsScalarTower k A F :=
    IsScalarTower.of_algebraMap_eq fun c ↦ by simp [RingHom.algebraMap_toAlgebra, AlgHom.commutes]
  obtain ⟨x, hx⟩ := hA.exists_transcendental
  have hx_F : Transcendental k (φ x) := fun ⟨p, hp0, hp⟩ ↦ hx ⟨p, hp0, φ.injective (by
    simpa [Polynomial.aeval_algHom] using hp)⟩
  have hfin_F : FiniteDimensional k⟮φ x⟯ F := hF.finiteDimensional_adjoin hx_F
  let φ_ad : k⟮x⟯ →ₐ[k] k⟮φ x⟯ :=
    (φ.comp (IsScalarTower.toAlgHom k k⟮x⟯ A)).codRestrict k⟮φ x⟯.toSubalgebra fun a ↦ by
      have himg : φ a.1 ∈ (k⟮x⟯).map φ := ⟨a.1, a.2, rfl⟩
      simpa [IntermediateField.adjoin_map, Set.image_singleton] using himg
  have hφ_surj : Function.Surjective φ_ad := by
    have hadj : (IntermediateField.adjoin k
        ({(⟨φ x, IntermediateField.mem_adjoin_simple_self k (φ x)⟩ : k⟮φ x⟯)} :
          Set k⟮φ x⟯)).map k⟮φ x⟯.val = k⟮φ x⟯ := by
      simp [IntermediateField.adjoin_map, Set.image_singleton]
    have htop : IntermediateField.adjoin k
        ({(⟨φ x, IntermediateField.mem_adjoin_simple_self k (φ x)⟩ : k⟮φ x⟯)} :
          Set k⟮φ x⟯) = ⊤ :=
      eq_top_iff.mpr fun y _ ↦ by
        have hy' : y.1 ∈ (IntermediateField.adjoin k
            ({(⟨φ x, IntermediateField.mem_adjoin_simple_self k (φ x)⟩ : k⟮φ x⟯)} :
              Set k⟮φ x⟯)).map k⟮φ x⟯.val := hadj.symm ▸ y.2
        obtain ⟨z, hz, hzy⟩ := hy'
        exact Subtype.ext hzy ▸ hz
    have hle : ⊤ ≤ φ_ad.fieldRange :=
      htop ▸ IntermediateField.adjoin_le_iff.mpr (Set.singleton_subset_iff.mpr
        ⟨⟨x, IntermediateField.mem_adjoin_simple_self k x⟩, Subtype.ext rfl⟩)
    exact fun y ↦ hle trivial
  let eqx : k⟮x⟯ ≃ₐ[k] k⟮φ x⟯ := AlgEquiv.ofBijective φ_ad ⟨φ_ad.injective, hφ_surj⟩
  let _ : Algebra k⟮x⟯ F := (φ.toRingHom.comp (algebraMap k⟮x⟯ A)).toAlgebra
  have _ : IsScalarTower k⟮x⟯ A F := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have _ : FiniteDimensional k⟮x⟯ F :=
    Module.Finite.of_equiv_equiv eqx.symm.toRingEquiv (RingEquiv.refl F) (RingHom.ext fun a ↦ by
      change algebraMap k⟮x⟯ F (eqx.symm a) = algebraMap k⟮φ x⟯ F a
      exact congrArg Subtype.val (eqx.apply_symm_apply a))
  exact FiniteDimensional.right k⟮x⟯ A F

/-- `Divisor.conorm` induced by an arbitrary `k`-algebra embedding `φ : A →ₐ[k] F` between
function fields over `k`. -/
private noncomputable def algHomConorm (φ : A →ₐ[k] F) : Divisor k A →+ Divisor k F :=
  let _ := φ.toRingHom.toAlgebra
  have _ : IsScalarTower k A F :=
    IsScalarTower.of_algebraMap_eq fun c ↦ by simp [RingHom.algebraMap_toAlgebra]
  have _ : FiniteDimensional A F := finiteDimensional_of_isFunctionField_algHom hA hF φ
  have _ : Algebra.IsIntegral A F := Algebra.IsIntegral.of_finite A F
  have _ : ∀ P : Place k A, Finite {P' : Place k F // P'.restrict k A = P} :=
    fun P ↦ Place.finite_setOf_restrict_eq k A P
  Divisor.conorm k F

private theorem algHomConorm_principal (φ : A →ₐ[k] F) (f : Aˣ) :
    algHomConorm hA hF φ (Divisor.principal hA f) =
      Divisor.principal hF (Units.map φ.toMonoidHom f) := by
  let _ := φ.toRingHom.toAlgebra
  have _ : IsScalarTower k A F := IsScalarTower.of_algebraMap_eq fun c ↦ (φ.commutes c).symm
  have _ : FiniteDimensional A F := finiteDimensional_of_isFunctionField_algHom hA hF φ
  have _ : Algebra.IsIntegral A F := Algebra.IsIntegral.of_finite A F
  exact (Divisor.conorm_principal k F hA hF f).trans (congrArg (Divisor.principal hF) (Units.ext rfl))

end AlgHomFunctionField

end FunctionFieldAndKummerHelpers

/-! ### Constant-Field Extensions and Base Change to `d = 1` over `𝔽̄_p` -/

section ConstantExtensionHelpers

private theorem inv_mem_of_finiteDimensional_subalgebra
    {K L : Type*} [Field K] [Field L] [Algebra K L]
    (A : Subalgebra K L) (hfin : FiniteDimensional K A) {x : L} (hx : x ∈ A) : x⁻¹ ∈ A := by
  rcases eq_or_ne x 0 with rfl | hx0
  · simp [A.zero_mem]
  · have hx_int : IsIntegral K x := (Algebra.IsIntegral.isIntegral (⟨x, hx⟩ : A)).map A.val
    let P := minpoly K x
    have hP_c0 : P.coeff 0 ≠ 0 := minpoly.coeff_zero_ne_zero hx_int hx0
    have heval : x * Polynomial.aeval x P.divX + algebraMap K L (P.coeff 0) = 0 := by
      have h0 : Polynomial.aeval x (Polynomial.X * P.divX + Polynomial.C (P.coeff 0)) = 0 := by
        rw [Polynomial.X_mul_divX_add]; exact minpoly.aeval K x
      rwa [map_add, map_mul, Polynomial.aeval_X, Polynomial.aeval_C] at h0
    have hinv_eq : x⁻¹ = -(P.coeff 0)⁻¹ • Polynomial.aeval x P.divX := by
      apply mul_left_cancel₀ hx0
      have hmul : x * Polynomial.aeval x P.divX = -(algebraMap K L (P.coeff 0)) :=
        eq_neg_of_add_eq_zero_left heval
      rw [mul_inv_cancel₀ hx0, mul_smul_comm, neg_smul, hmul, smul_neg, neg_neg,
        Algebra.smul_def, ← map_mul, inv_mul_cancel₀ hP_c0, map_one]
    rw [hinv_eq, Polynomial.aeval_eq_sum_range]
    exact A.smul_mem (A.sum_mem fun i _ ↦ A.smul_mem (A.pow_mem hx i) _) _

private noncomputable def intermediateFieldOfFinSpan {K L : Type*} [Field K] [Field L] [Algebra K L]
    {ι : Type*} [Finite ι] (v : ι → L)
    (h1 : (1 : L) ∈ Submodule.span K (Set.range v))
    (hmul : ∀ i j, v i * v j ∈ Submodule.span K (Set.range v)) : IntermediateField K L :=
  let S := Submodule.span K (Set.range v)
  let A : Subalgebra K L :=
    { S with
      mul_mem' := fun {a b} ha hb ↦ by
        induction ha using Submodule.span_induction with
        | mem _ hi =>
          obtain ⟨i, rfl⟩ := hi
          induction hb using Submodule.span_induction with
          | mem _ hj => obtain ⟨j, rfl⟩ := hj; exact hmul i j
          | zero => simp [S.zero_mem]
          | add _ _ _ _ h₁ h₂ => rw [mul_add]; exact S.add_mem h₁ h₂
          | smul c _ _ h₁ => rw [mul_smul_comm]; exact S.smul_mem c h₁
        | zero => simp [S.zero_mem]
        | add _ _ _ _ h₁ h₂ => rw [add_mul]; exact S.add_mem h₁ h₂
        | smul c _ _ h₁ => rw [smul_mul_assoc]; exact S.smul_mem c h₁
      one_mem' := h1
      algebraMap_mem' := fun c ↦ by rw [Algebra.algebraMap_eq_smul_one]; exact S.smul_mem c h1 }
  have hfin : FiniteDimensional K A := Module.Finite.span_of_finite K (Set.finite_range v)
  { A with inv_mem' := fun _ hx ↦ inv_mem_of_finiteDimensional_subalgebra A hfin hx }

private theorem finrank_le_card_of_intermediateField_eq_top {K L : Type*} [Field K] [Field L]
    [Algebra K L] {ι : Type*} [Fintype ι] (v : ι → L)
    (h1 : (1 : L) ∈ Submodule.span K (Set.range v))
    (hmul : ∀ i j, v i * v j ∈ Submodule.span K (Set.range v))
    (htop : intermediateFieldOfFinSpan v h1 hmul = ⊤) :
    FiniteDimensional K L ∧ Module.finrank K L ≤ Fintype.card ι := by
  let S := Submodule.span K (Set.range v)
  have hS_top : S = ⊤ := eq_top_iff.mpr fun z _ ↦ by
    change z ∈ intermediateFieldOfFinSpan v h1 hmul
    rw [htop]
    trivial
  have _ : FiniteDimensional K S := Module.Finite.span_of_finite K (Set.finite_range v)
  refine ⟨((LinearEquiv.ofEq S ⊤ hS_top).trans Submodule.topEquiv).finiteDimensional, ?_⟩
  calc Module.finrank K L = Module.finrank K S := by rw [hS_top, finrank_top]
    _ ≤ (Set.range v).toFinset.card := finrank_span_le_card (Set.range v)
    _ ≤ Fintype.card ι := by rw [Set.toFinset_range]; exact Finset.card_image_le

private theorem mem_range_algebraMap_of_isIntegral_of_isAlgClosed
    {k₀ k Ω : Type*} [Field k₀] [Field k] [IsAlgClosed k] [Field Ω]
    [Algebra k₀ k] [Algebra k₀ Ω] [Algebra k Ω] [IsScalarTower k₀ k Ω]
    {x : Ω} (hx : IsIntegral k₀ x) : x ∈ Set.range (algebraMap k Ω) := by
  let P := minpoly k₀ x
  have hPk0 : P.map (algebraMap k₀ k) ≠ 0 := Polynomial.map_ne_zero (minpoly.ne_zero hx)
  obtain ⟨m, hm⟩ := Polynomial.splits_iff_exists_multiset.mp (IsAlgClosed.splits (P.map (algebraMap k₀ k)))
  have hmΩ := congrArg (Polynomial.map (algebraMap k Ω)) hm
  rw [Polynomial.map_map, ← IsScalarTower.algebraMap_eq k₀ k Ω, Polynomial.map_mul, Polynomial.map_C,
    Polynomial.map_multiset_prod, Multiset.map_map] at hmΩ
  have hev : Polynomial.eval x (P.map (algebraMap k₀ Ω)) = 0 := by
    rw [Polynomial.eval_map, ← Polynomial.aeval_def, minpoly.aeval]
  rw [hmΩ, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_multiset_prod] at hev
  rcases mul_eq_zero.mp hev with hlead | hprod
  · exact absurd ((map_eq_zero (algebraMap k Ω)).mp hlead) (Polynomial.leadingCoeff_ne_zero.mpr hPk0)
  · rw [Multiset.prod_eq_zero_iff, Multiset.mem_map] at hprod
    obtain ⟨_, hqm, hq0⟩ := hprod
    obtain ⟨r, _, rfl⟩ := Multiset.mem_map.mp hqm
    simp only [Function.comp_def, Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C,
      Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, sub_eq_zero] at hq0
    exact ⟨r, hq0.symm⟩

private lemma isScalarTower_compHom_algEquiv {Fq B B' Y : Type*} [CommSemiring Fq]
    [CommSemiring B] [CommSemiring B'] [CommSemiring Y] [Algebra Fq B] [Algebra Fq B']
    [Algebra Fq Y] [Algebra B Y] [IsScalarTower Fq B Y] (e : B' ≃ₐ[Fq] B) :
    let _ : Algebra B' Y := Algebra.compHom Y e.toRingHom
    IsScalarTower Fq B' Y :=
  let _ : Algebra B' Y := Algebra.compHom Y e.toRingHom
  IsScalarTower.of_algebraMap_eq fun c ↦ by
    change algebraMap Fq Y c = algebraMap B Y (e (algebraMap Fq B' c))
    rw [e.commutes c, ← IsScalarTower.algebraMap_apply Fq B Y]

private lemma isScalarTower_of_algHom {Fq A B : Type*} [CommSemiring Fq] [CommSemiring A]
    [CommSemiring B] [Algebra Fq A] [Algebra Fq B] (φ : A →ₐ[Fq] B) :
    let _ : Algebra A B := φ.toRingHom.toAlgebra
    IsScalarTower Fq A B :=
  let _ : Algebra A B := φ.toRingHom.toAlgebra
  IsScalarTower.of_algebraMap_eq fun c ↦ (φ.commutes c).symm

private theorem fieldRange_eq_adjoin_of_adjoin_top
    {k₀ k A B Ω : Type*} [Field k₀] [Field k] [Field A] [Field B] [Field Ω]
    [Algebra k₀ A] [Algebra k₀ B] [Algebra k B] [Algebra k Ω]
    (φ : A →ₐ[k₀] B) (ψ : B →ₐ[k] Ω) (g : A → Ω)
    (hadj : IntermediateField.adjoin k (Set.range φ) = ⊤)
    (hcomm : ∀ a, ψ (φ a) = g a) :
    ψ.fieldRange = IntermediateField.adjoin k (Set.range g) := by
  apply le_antisymm
  · rintro _ ⟨z, rfl⟩
    have hz : z ∈ IntermediateField.adjoin k (Set.range φ) := hadj ▸ trivial
    induction hz using IntermediateField.adjoin_induction with
    | mem _ hx =>
      obtain ⟨a, rfl⟩ := hx
      change ψ (φ a) ∈ _
      rw [hcomm a]
      exact IntermediateField.subset_adjoin k _ ⟨a, rfl⟩
    | algebraMap c =>
      change ψ (algebraMap k B c) ∈ _
      rw [ψ.commutes]
      exact IntermediateField.algebraMap_mem _ c
    | add _ _ _ _ h₁ h₂ => rw [map_add]; exact IntermediateField.add_mem _ h₁ h₂
    | mul _ _ _ _ h₁ h₂ => rw [map_mul]; exact IntermediateField.mul_mem _ h₁ h₂
    | inv _ _ h₁ => rw [map_inv₀]; exact IntermediateField.inv_mem _ h₁
  · exact IntermediateField.adjoin_le_iff.mpr fun _ ⟨a, ha⟩ ↦ ha ▸ ⟨φ a, hcomm a⟩

private theorem algebra_adjoin_range_eq_top_of_adjoin
    {Fq F Y Ω : Type*} [Field Fq] [Field F] [Field Y] [Field Ω]
    [Algebra Fq Y] [Algebra Fq Ω] [Algebra F Ω]
    (y_to_Ω : Y →ₐ[Fq] Ω) (X : IntermediateField F Ω)
    (hX : X = IntermediateField.adjoin F (Set.range y_to_Ω))
    [Algebra Y ↥X] [Algebra.IsAlgebraic F ↥X]
    (hcompat : ∀ y : Y, (algebraMap Y ↥X y : Ω) = y_to_Ω y) :
    Algebra.adjoin F (Set.range (algebraMap Y ↥X)) = ⊤ := by
  subst hX
  rw [← IntermediateField.adjoin_eq_top_iff, eq_top_iff]
  rintro ⟨x, hx⟩ -
  induction hx using IntermediateField.adjoin_induction with
  | mem _ hz => obtain ⟨y, rfl⟩ := hz; exact IntermediateField.subset_adjoin F _ ⟨y, Subtype.ext (hcompat y)⟩
  | algebraMap c => exact IntermediateField.algebraMap_mem _ c
  | add _ _ _ _ h₁ h₂ => exact IntermediateField.add_mem _ h₁ h₂
  | mul _ _ _ _ h₁ h₂ => exact IntermediateField.mul_mem _ h₁ h₂
  | inv _ _ h₁ => exact IntermediateField.inv_mem _ h₁

private theorem constant_extension_galois_unramified
    {p : ℕ} [Fact p.Prime] {B₀ Y₀ Ω : Type*}
    [Field B₀] [Field Y₀] [Field Ω]
    [Algebra (ZMod p) B₀] [Algebra (ZMod p) Y₀] [Algebra (ZMod p) Ω]
    [Algebra B₀ Y₀] [Algebra B₀ Ω] [Algebra Y₀ Ω]
    [IsScalarTower (ZMod p) B₀ Y₀] [IsScalarTower (ZMod p) B₀ Ω] [IsScalarTower (ZMod p) Y₀ Ω]
    [IsScalarTower B₀ Y₀ Ω]
    [Algebra (AlgebraicClosure (ZMod p)) Ω] [IsScalarTower (ZMod p) (AlgebraicClosure (ZMod p)) Ω]
    (hcov : IsUnramifiedAbelianCover (ZMod p) B₀ Y₀) :
    let k := AlgebraicClosure (ZMod p)
    let K_bot := IntermediateField.adjoin k (Set.range (algebraMap B₀ Ω))
    let L_top := IntermediateField.adjoin k (Set.range (algebraMap Y₀ Ω))
    have _ : Algebra K_bot L_top :=
      (Subalgebra.inclusion (IntermediateField.adjoin_le_iff.mpr (by
        rintro _ ⟨b, rfl⟩
        exact IntermediateField.subset_adjoin k _
          ⟨algebraMap B₀ Y₀ b, by rw [← IsScalarTower.algebraMap_apply B₀ Y₀ Ω]⟩))).toAlgebra
    Module.finrank K_bot L_top = Module.finrank B₀ Y₀ ∧
    IsGalois K_bot L_top ∧
    Nonempty (Gal(L_top/K_bot) ≃* Gal(Y₀/B₀)) ∧
    (∀ Q : Place k L_top, Place.ramificationIdx K_bot Q = 1) := by
  intro k K_bot L_top instAlg
  let _ : Algebra K_bot L_top := instAlg
  have _ : IsScalarTower k K_bot L_top :=
    IsScalarTower.of_algebraMap_eq fun c ↦ Subtype.ext (K_bot.algebraMap_apply c)
  let _ : Algebra Y₀ L_top :=
    (AlgHom.codRestrict (IsScalarTower.toAlgHom (ZMod p) Y₀ Ω)
      (L_top.toSubalgebra.restrictScalars (ZMod p)) fun y ↦
        IntermediateField.subset_adjoin k _ ⟨y, rfl⟩).toAlgebra
  have _ : IsScalarTower (ZMod p) Y₀ L_top :=
    IsScalarTower.of_algebraMap_eq fun c ↦ Subtype.ext (IsScalarTower.algebraMap_apply (ZMod p) Y₀ Ω c)
  let _ : Algebra B₀ K_bot :=
    (AlgHom.codRestrict (IsScalarTower.toAlgHom (ZMod p) B₀ Ω)
      (K_bot.toSubalgebra.restrictScalars (ZMod p)) fun b ↦
        IntermediateField.subset_adjoin k _ ⟨b, rfl⟩).toAlgebra
  have _ : IsScalarTower (ZMod p) B₀ K_bot :=
    IsScalarTower.of_algebraMap_eq fun c ↦ Subtype.ext (IsScalarTower.algebraMap_apply (ZMod p) B₀ Ω c)
  let _ : Algebra B₀ L_top := Algebra.compHom L_top (algebraMap B₀ K_bot)
  have _ : IsScalarTower B₀ K_bot L_top := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have _ : IsScalarTower B₀ Y₀ L_top :=
    IsScalarTower.of_algebraMap_eq fun b ↦ Subtype.ext (IsScalarTower.algebraMap_apply B₀ Y₀ Ω b)
  have _ : IsScalarTower (ZMod p) k L_top :=
    IsScalarTower.of_algebraMap_eq fun c ↦ Subtype.ext (IsScalarTower.algebraMap_apply (ZMod p) k Ω c)
  have _ : IsScalarTower (ZMod p) B₀ L_top :=
    IsScalarTower.of_algebraMap_eq fun c ↦ Subtype.ext (IsScalarTower.algebraMap_apply (ZMod p) B₀ Ω c)
  have _ : IsScalarTower Y₀ L_top Ω := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have _ : IsScalarTower B₀ K_bot Ω := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have _ : FiniteDimensional B₀ Y₀ := hcov.finiteDimensional
  have _ : IsGalois B₀ Y₀ := hcov.isGalois
  have _ : TauCeti.IsFunctionField (ZMod p) B₀ := hcov.isFunctionField_base
  have _ : TauCeti.IsFunctionField (ZMod p) Y₀ := hcov.isFunctionField_cover
  have hcomp : constantCompositum Y₀ k L_top = ⊤ := by
    rw [constantCompositum_def, eq_top_iff]
    rintro ⟨x, hx⟩ -
    induction hx using IntermediateField.adjoin_induction with
    | mem _ hy => obtain ⟨y, rfl⟩ := hy; exact IntermediateField.algebraMap_mem _ y
    | algebraMap c => exact IntermediateField.subset_adjoin Y₀ _ ⟨c, rfl⟩
    | add _ _ _ _ h₁ h₂ => exact IntermediateField.add_mem _ h₁ h₂
    | mul _ _ _ _ h₁ h₂ => exact IntermediateField.mul_mem _ h₁ h₂
    | inv _ _ h₁ => exact IntermediateField.inv_mem _ h₁
  have h_int_top : IntermediateField.adjoin K_bot (Set.range (algebraMap Y₀ L_top)) = ⊤ := by
    rw [eq_top_iff]
    rintro ⟨x, hx⟩ -
    induction hx using IntermediateField.adjoin_induction with
    | mem _ hy => obtain ⟨y, rfl⟩ := hy; exact IntermediateField.subset_adjoin K_bot _ ⟨y, rfl⟩
    | algebraMap c => exact IntermediateField.algebraMap_mem _ (algebraMap k K_bot c)
    | add _ _ _ _ h₁ h₂ => exact IntermediateField.add_mem _ h₁ h₂
    | mul _ _ _ _ h₁ h₂ => exact IntermediateField.mul_mem _ h₁ h₂
    | inv _ _ h₁ => exact IntermediateField.inv_mem _ h₁
  have h_alg_gen : ∀ z ∈ Set.range (algebraMap Y₀ L_top), IsIntegral K_bot z := by
    rintro _ ⟨y, rfl⟩
    exact ((Algebra.IsIntegral.isIntegral (R := B₀) y).map
      (IsScalarTower.toAlgHom B₀ Y₀ L_top)).tower_top
  have _ : Algebra.IsAlgebraic K_bot L_top := by
    rw [Algebra.isAlgebraic_def]
    intro x
    have hx := h_int_top ▸ IntermediateField.mem_top (x := x)
    have h_alg_sub := (IntermediateField.isAlgebraic_adjoin h_alg_gen).isAlgebraic ⟨x, hx⟩
    exact (isAlgebraic_algHom_iff
      (IntermediateField.adjoin K_bot (Set.range (algebraMap Y₀ L_top))).val
      Subtype.val_injective).mpr h_alg_sub
  have h_adj_top : Algebra.adjoin K_bot (Set.range (algebraMap Y₀ L_top)) = ⊤ :=
    IntermediateField.adjoin_eq_top_iff.mp h_int_top
  have hfin_KL : FiniteDimensional K_bot L_top := pullbackCompositum_finiteDimensional (B := B₀) h_adj_top
  have hgal_KL : IsGalois K_bot L_top := pullbackCompositum_isGalois (B := B₀) h_adj_top
  have hK_to_comp : ∀ x : K_bot, algebraMap K_bot L_top x ∈ constantCompositum B₀ k L_top := by
    intro ⟨x, hx⟩
    induction hx using IntermediateField.adjoin_induction with
    | mem _ hb =>
      obtain ⟨b, rfl⟩ := hb
      exact (constantCompositum B₀ k L_top).algebraMap_mem b
    | algebraMap c =>
      rw [constantCompositum_def]
      exact IntermediateField.subset_adjoin B₀ _ ⟨c, rfl⟩
    | add _ _ _ _ h₁ h₂ => exact (constantCompositum B₀ k L_top).add_mem h₁ h₂
    | mul _ _ _ _ h₁ h₂ => exact (constantCompositum B₀ k L_top).mul_mem h₁ h₂
    | inv _ _ h₁ => exact (constantCompositum B₀ k L_top).inv_mem h₁
  have hcomp_to_K : ∀ x ∈ constantCompositum B₀ k L_top, (x : Ω) ∈ K_bot := by
    intro x hx
    rw [constantCompositum_def] at hx
    induction hx using IntermediateField.adjoin_induction with
    | mem _ hc => obtain ⟨c, rfl⟩ := hc; exact K_bot.algebraMap_mem c
    | algebraMap b => exact IntermediateField.subset_adjoin k _ ⟨b, rfl⟩
    | add _ _ _ _ h₁ h₂ => exact K_bot.add_mem h₁ h₂
    | mul _ _ _ _ h₁ h₂ => exact K_bot.mul_mem h₁ h₂
    | inv _ _ h₁ => exact K_bot.inv_mem h₁
  let eK : K_bot ≃+* constantCompositum B₀ k L_top :=
    { toFun := fun x ↦ ⟨algebraMap K_bot L_top x, hK_to_comp x⟩
      invFun := fun x ↦ ⟨(x.1 : Ω), hcomp_to_K x.1 x.2⟩
      left_inv := fun _ ↦ Subtype.ext rfl
      right_inv := fun _ ↦ Subtype.ext (Subtype.ext rfl)
      map_mul' := fun _ _ ↦ Subtype.ext (map_mul _ _ _)
      map_add' := fun _ _ ↦ Subtype.ext (map_add _ _ _) }
  have h_finrank_eq : Module.finrank K_bot L_top = Module.finrank B₀ Y₀ := by
    rw [Algebra.finrank_eq_of_equiv_equiv eK (RingEquiv.refl L_top) (RingHom.ext fun _ ↦ rfl)]
    exact TauCeti.finrank_over_constantCompositum_eq_finrank_of_constantCompositum_eq_top
      (k := ZMod p) (k' := k) (F := Y₀) (F' := L_top) (E := B₀)
      hcov.isIntegrallyClosed_cover hcomp
  refine ⟨h_finrank_eq, hgal_KL, ⟨pullbackCompositumGaloisEquiv h_adj_top h_finrank_eq⟩, fun Q ↦ ?_⟩
  have _ : Algebra.IsSeparable Y₀ L_top := TauCeti.isSeparable_of_constantCompositum_eq_top (k := ZMod p) hcomp
  have _ : Algebra.IsIntegral K_bot L_top := Algebra.IsIntegral.of_finite K_bot L_top
  have _ : Algebra.IsIntegral Y₀ L_top := ⟨fun x ↦ (Algebra.IsSeparable.isSeparable Y₀ x).isIntegral⟩
  have _ : Algebra.IsIntegral B₀ L_top := Algebra.IsIntegral.trans Y₀
  have _ : Algebra.IsIntegral B₀ K_bot := ⟨fun x ↦
    (isIntegral_algHom_iff (IsScalarTower.toAlgHom B₀ K_bot L_top)
      (algebraMap K_bot L_top).injective).mp
      (Algebra.IsIntegral.isIntegral (algebraMap K_bot L_top x))⟩
  have hQY : Place.ramificationIdx Y₀ Q = 1 :=
    TauCeti.Place.ramificationIdx_eq_one_of_constantCompositum_eq_top
      (k := ZMod p) (k' := k) (F := Y₀) (F' := L_top) hcomp Q
  have hYB : Place.ramificationIdx B₀ (Q.restrict (ZMod p) Y₀) = 1 := by
    have hd0 := (Divisor.different_eq_zero_iff (ZMod p) Y₀ hcov.isFunctionField_base).mp
      hcov.different_eq_zero (Q.restrict (ZMod p) Y₀)
    have hle := Place.ramificationIdx_le_differentExponent_add_one (ZMod p) B₀
      (Q.restrict (ZMod p) Y₀)
    have hpos := Place.ramificationIdx_pos B₀ (Q.restrict (ZMod p) Y₀)
    omega
  have hmul1 := Place.ramificationIdx_restrict_mul (k₁ := ZMod p) (k₂ := k)
    (F₀ := B₀) (F₁ := Y₀) (F₂ := L_top) Q
  have hmul2 := Place.ramificationIdx_restrict_mul (k₁ := ZMod p) (k₂ := k)
    (F₀ := B₀) (F₁ := K_bot) (F₂ := L_top) Q
  change Place.ramificationIdx B₀ Q = Place.ramificationIdx Y₀ Q *
    Place.ramificationIdx B₀ (Q.restrict (ZMod p) Y₀) at hmul1
  change Place.ramificationIdx B₀ Q = Place.ramificationIdx K_bot Q *
    Place.ramificationIdx B₀ (Q.restrict (ZMod p) K_bot) at hmul2
  rw [hQY, hYB, mul_one] at hmul1
  rw [hmul1] at hmul2
  have hpos := Place.ramificationIdx_pos B₀ (Q.restrict (ZMod p) K_bot)
  nlinarith [Place.ramificationIdx_pos K_bot Q]

end ConstantExtensionHelpers

section BaseChangeToOneHelpers

section RatFuncBaseChange

private theorem exists_twistScaleParam (p : ℕ) [Fact p.Prime] {d₀ : ZMod p} (hd₀ : d₀ ≠ 0) :
    let k := AlgebraicClosure (ZMod p)
    ∃ lam : kˣ, (1 : k) * (lam : k) ^ 2 = algebraMap (ZMod p) k d₀ := by
  intro k
  let d_k : k := algebraMap (ZMod p) k d₀
  have hd_k : d_k ≠ 0 := (map_ne_zero (algebraMap (ZMod p) k)).mpr hd₀
  obtain ⟨r, hr⟩ := IsAlgClosed.exists_root (Polynomial.X ^ 2 - Polynomial.C d_k) (by
    rw [Polynomial.degree_X_pow_sub_C (by norm_num) d_k]; norm_num)
  have hr2 : r ^ 2 = d_k := by simpa [sub_eq_zero] using Polynomial.IsRoot.def.mp hr
  have hr0 : r ≠ 0 := fun h0 ↦ hd_k (by rw [← hr2, h0, zero_pow (by norm_num)])
  exact ⟨Units.mk0 r hr0, by simpa using hr2⟩

private theorem ratFuncBaseChange_hφ (p : ℕ) [Fact p.Prime] :
    nonZeroDivisors (ZMod p)[X] ≤
      Submonoid.comap
        (Polynomial.mapRingHom (algebraMap (ZMod p) (AlgebraicClosure (ZMod p))))
        (nonZeroDivisors (AlgebraicClosure (ZMod p))[X]) := fun _ hq ↦
  mem_nonZeroDivisors_of_ne_zero fun h0 ↦ nonZeroDivisors.ne_zero hq
    (Polynomial.map_injective _ (algebraMap (ZMod p) (AlgebraicClosure (ZMod p))).injective
      (by simpa using h0))

private noncomputable def ratFuncBaseChange (p : ℕ) [Fact p.Prime] :
    RatFunc (ZMod p) →+* RatFunc (AlgebraicClosure (ZMod p)) :=
  RatFunc.mapRingHom
    (Polynomial.mapRingHom (algebraMap (ZMod p) (AlgebraicClosure (ZMod p))))
    (ratFuncBaseChange_hφ p)

private theorem ratFuncBaseChange_algebraMap_const (p : ℕ) [Fact p.Prime] (c : ZMod p) :
    ratFuncBaseChange p (algebraMap (ZMod p) (RatFunc (ZMod p)) c) =
      algebraMap (AlgebraicClosure (ZMod p)) (RatFunc (AlgebraicClosure (ZMod p)))
        (algebraMap (ZMod p) (AlgebraicClosure (ZMod p)) c) := by
  change (RatFunc.mapRingHom _ (ratFuncBaseChange_hφ p))
      (algebraMap (ZMod p)[X] (RatFunc (ZMod p)) (Polynomial.C c)) = _
  rw [RatFunc.mapRingHom_algebraMap, Polynomial.coe_mapRingHom, Polynomial.map_C,
    RatFunc.algebraMap_C]; rfl

private theorem ratFuncBaseChange_algebraMap_poly (p : ℕ) [Fact p.Prime] (q : (ZMod p)[X]) :
    ratFuncBaseChange p (algebraMap (ZMod p)[X] (RatFunc (ZMod p)) q) =
      algebraMap (AlgebraicClosure (ZMod p))[X] (RatFunc (AlgebraicClosure (ZMod p)))
        (Polynomial.map (algebraMap (ZMod p) (AlgebraicClosure (ZMod p))) q) := by
  dsimp [ratFuncBaseChange]; rw [RatFunc.mapRingHom_algebraMap]; rfl

private theorem ratFuncBaseChange_xRat {p : ℕ} [Fact p.Prime] {E : EllipticModelℤ}
    {g : Polynomial ℤ} (ϕ : OddMorphismData E g) :
    ratFuncBaseChange p (ϕ.xRat (ZMod p)) = ϕ.xRat (AlgebraicClosure (ZMod p)) := by
  simp only [OddMorphismData.xRat, OddMorphismData.xNumK, OddMorphismData.xDenK, map_div₀,
    ratFuncBaseChange_algebraMap_poly, Polynomial.map_map]; rfl

private theorem ratFuncBaseChange_rRat {p : ℕ} [Fact p.Prime] {E : EllipticModelℤ}
    {g : Polynomial ℤ} (ϕ : OddMorphismData E g) :
    ratFuncBaseChange p (ϕ.rRat (ZMod p)) = ϕ.rRat (AlgebraicClosure (ZMod p)) := by
  simp only [OddMorphismData.rRat, OddMorphismData.rNumK, OddMorphismData.rDenK, map_div₀,
    ratFuncBaseChange_algebraMap_poly, Polynomial.map_map]; rfl

end RatFuncBaseChange

section HyperellipticBaseChange

variable {p : ℕ} [Fact p.Prime] (Crv : HyperellipticCurveData) {d₀ : ZMod p}
  (lam : (AlgebraicClosure (ZMod p))ˣ)
  (hlam : (1 : AlgebraicClosure (ZMod p)) * (lam : AlgebraicClosure (ZMod p)) ^ 2 =
    algebraMap (ZMod p) (AlgebraicClosure (ZMod p)) d₀)

include Crv lam hlam

private theorem baseChangeToOneHom_eval_zero :
    let k := AlgebraicClosure (ZMod p)
    let g_p := Polynomial.map (Int.castRingHom (ZMod p)) Crv.g
    let g_k := Polynomial.map (Int.castRingHom k) Crv.g
    let F₁ := HyperellipticField k g_k 1
    let base_map : RatFunc (ZMod p) →+* F₁ :=
      (algebraMap (RatFunc k) F₁).comp (ratFuncBaseChange p)
    let imgW : F₁ := algebraMap k F₁ (lam : k) * HyperellipticField.genW k g_k 1
    Polynomial.eval₂ base_map imgW (twistCurvePoly (ZMod p) g_p d₀) = 0 := by
  intro k g_p g_k F₁ base_map imgW
  have hg_map : Polynomial.map (algebraMap (ZMod p) k) g_p = g_k := by
    simp only [g_p, g_k, Polynomial.map_map]
    rw [RingHom.ext_int ((algebraMap (ZMod p) k).comp (Int.castRingHom (ZMod p))) (Int.castRingHom k)]
  have hsq : imgW ^ 2 = base_map (algebraMap (ZMod p) (RatFunc (ZMod p)) d₀ *
      algebraMap (ZMod p)[X] (RatFunc (ZMod p)) g_p) := by
    dsimp only [base_map, imgW]
    rw [mul_pow, ← map_pow, HyperellipticField.genW_sq, map_mul,
      ← IsScalarTower.algebraMap_apply k (RatFunc k) F₁,
      ← mul_assoc, ← map_mul, mul_comm ((lam : k) ^ 2) 1, hlam,
      RingHom.comp_apply, map_mul (ratFuncBaseChange p),
      ratFuncBaseChange_algebraMap_const, ratFuncBaseChange_algebraMap_poly, hg_map,
      map_mul, ← IsScalarTower.algebraMap_apply k (RatFunc k) F₁]
  change Polynomial.eval₂ base_map imgW
    (Polynomial.X ^ 2 - Polynomial.C (algebraMap (ZMod p) (RatFunc (ZMod p)) d₀ *
      algebraMap (ZMod p)[X] (RatFunc (ZMod p)) g_p)) = 0
  rw [Polynomial.eval₂_sub, Polynomial.eval₂_X_pow, Polynomial.eval₂_C, hsq, sub_self]

private noncomputable def baseChangeToOneHom :
    HyperellipticField (ZMod p) (Polynomial.map (Int.castRingHom (ZMod p)) Crv.g) d₀ →ₐ[ZMod p]
      HyperellipticField (AlgebraicClosure (ZMod p))
        (Polynomial.map (Int.castRingHom (AlgebraicClosure (ZMod p))) Crv.g) 1 :=
  let k := AlgebraicClosure (ZMod p)
  let g_p := Polynomial.map (Int.castRingHom (ZMod p)) Crv.g
  let g_k := Polynomial.map (Int.castRingHom k) Crv.g
  let F₁ := HyperellipticField k g_k 1
  let base_map : RatFunc (ZMod p) →+* F₁ :=
    (algebraMap (RatFunc k) F₁).comp (ratFuncBaseChange p)
  let imgW : F₁ := algebraMap k F₁ (lam : k) * HyperellipticField.genW k g_k 1
  { AdjoinRoot.lift base_map imgW (baseChangeToOneHom_eval_zero Crv lam hlam) with
    commutes' := fun c ↦ by
      have hc1 : algebraMap (ZMod p) (HyperellipticField (ZMod p) g_p d₀) c =
          AdjoinRoot.of _ (algebraMap (ZMod p) (RatFunc (ZMod p)) c) :=
        IsScalarTower.algebraMap_apply (ZMod p) (RatFunc (ZMod p)) _ c
      change AdjoinRoot.lift base_map imgW _ (algebraMap (ZMod p) _ c) = algebraMap (ZMod p) F₁ c
      dsimp only [base_map]
      rw [hc1, AdjoinRoot.lift_of, RingHom.comp_apply, ratFuncBaseChange_algebraMap_const,
        ← IsScalarTower.algebraMap_apply k (RatFunc k) F₁,
        ← IsScalarTower.algebraMap_apply (ZMod p) k F₁] }

private theorem baseChangeToOneHom_algebraMap_ratFunc (r : RatFunc (ZMod p)) :
    baseChangeToOneHom Crv lam hlam
        (algebraMap (RatFunc (ZMod p))
          (HyperellipticField (ZMod p) (Polynomial.map (Int.castRingHom (ZMod p)) Crv.g) d₀) r) =
      algebraMap (RatFunc (AlgebraicClosure (ZMod p)))
        (HyperellipticField (AlgebraicClosure (ZMod p))
          (Polynomial.map (Int.castRingHom (AlgebraicClosure (ZMod p))) Crv.g) 1)
        (ratFuncBaseChange p r) := by
  dsimp only [baseChangeToOneHom]
  exact AdjoinRoot.lift_of (baseChangeToOneHom_eval_zero Crv lam hlam)

private theorem baseChangeToOneHom_genW :
    baseChangeToOneHom Crv lam hlam
        (HyperellipticField.genW (ZMod p) (Polynomial.map (Int.castRingHom (ZMod p)) Crv.g) d₀) =
      algebraMap (AlgebraicClosure (ZMod p))
        (HyperellipticField (AlgebraicClosure (ZMod p))
          (Polynomial.map (Int.castRingHom (AlgebraicClosure (ZMod p))) Crv.g) 1)
          (lam : AlgebraicClosure (ZMod p)) *
        HyperellipticField.genW (AlgebraicClosure (ZMod p))
          (Polynomial.map (Int.castRingHom (AlgebraicClosure (ZMod p))) Crv.g) 1 := by
  dsimp only [baseChangeToOneHom]
  exact AdjoinRoot.lift_root (baseChangeToOneHom_eval_zero Crv lam hlam)

private theorem baseChangeToOneHom_adjoin_eq_top
    [Fact (Irreducible (twistCurvePoly (AlgebraicClosure (ZMod p))
      (Polynomial.map (Int.castRingHom (AlgebraicClosure (ZMod p))) Crv.g) 1))] :
    let k := AlgebraicClosure (ZMod p)
    IntermediateField.adjoin k (Set.range (baseChangeToOneHom Crv lam hlam)) =
      (⊤ : IntermediateField k (HyperellipticField k (Polynomial.map (Int.castRingHom k) Crv.g) 1)) := by
  intro k
  let g_p := Polynomial.map (Int.castRingHom (ZMod p)) Crv.g
  let g_k := Polynomial.map (Int.castRingHom k) Crv.g
  let F₁ := HyperellipticField k g_k 1
  let A := IntermediateField.adjoin k (Set.range (baseChangeToOneHom Crv lam hlam))
  have hX : algebraMap (RatFunc k) F₁ RatFunc.X ∈ A := by
    have hmem : baseChangeToOneHom Crv lam hlam
        (algebraMap (RatFunc (ZMod p)) (HyperellipticField (ZMod p) g_p d₀) RatFunc.X) ∈ A :=
      IntermediateField.subset_adjoin k _ ⟨_, rfl⟩
    rwa [baseChangeToOneHom_algebraMap_ratFunc, ← RatFunc.algebraMap_X,
      ratFuncBaseChange_algebraMap_poly, Polynomial.map_X, RatFunc.algebraMap_X] at hmem
  have h_poly : ∀ q : k[X], algebraMap (RatFunc k) F₁ (algebraMap k[X] (RatFunc k) q) ∈ A := fun q ↦ by
    induction q using Polynomial.induction_on with
    | C c =>
      rw [← Polynomial.algebraMap_eq, ← IsScalarTower.algebraMap_apply k k[X] (RatFunc k),
        ← IsScalarTower.algebraMap_apply k (RatFunc k) F₁ c]
      exact A.algebraMap_mem c
    | add _ _ h₁ h₂ => rw [map_add, map_add]; exact A.add_mem h₁ h₂
    | monomial n _ h => rw [pow_succ, ← mul_assoc, map_mul, map_mul, RatFunc.algebraMap_X]; exact A.mul_mem h hX
  have h_rat : ∀ r : RatFunc k, algebraMap (RatFunc k) F₁ r ∈ A := fun r ↦ by
    rw [← RatFunc.num_div_denom r, map_div₀]; exact A.div_mem (h_poly r.num) (h_poly r.denom)
  have hgenW : HyperellipticField.genW k g_k 1 ∈ A := by
    have hmem : baseChangeToOneHom Crv lam hlam (HyperellipticField.genW (ZMod p) g_p d₀) ∈ A :=
      IntermediateField.subset_adjoin k _ ⟨_, rfl⟩
    rw [baseChangeToOneHom_genW] at hmem
    have hmul := A.mul_mem (A.algebraMap_mem (lam : k)⁻¹) hmem
    rwa [← mul_assoc, ← map_mul, inv_mul_cancel₀ lam.ne_zero, map_one, one_mul] at hmul
  rw [eq_top_iff]; intro z hz; clear hz
  induction z using AdjoinRoot.induction_on with
  | ih q =>
    induction q using Polynomial.induction_on with
    | C r => exact h_rat r
    | add _ _ h₁ h₂ => rw [map_add]; exact A.add_mem h₁ h₂
    | monomial n _ h => rw [pow_succ, ← mul_assoc, map_mul]; exact A.mul_mem h hgenW

end HyperellipticBaseChange

section EllipticBaseChange

variable {p : ℕ} [Fact p.Prime] (E : EllipticModelℤ) {d₀ : ZMod p}
  (lam : (AlgebraicClosure (ZMod p))ˣ)

private noncomputable abbrev ellipticBaseChangeVarChange :
    WeierstrassCurve.VariableChange (AlgebraicClosure (ZMod p)) :=
  { u := lam, r := 0, s := 0, t := 0 }

private theorem ellipticBaseChange_vc_inv
    (hlam : (1 : AlgebraicClosure (ZMod p)) * (lam : AlgebraicClosure (ZMod p)) ^ 2 =
      algebraMap (ZMod p) (AlgebraicClosure (ZMod p)) d₀) :
    (ellipticBaseChangeVarChange lam)⁻¹ • (E.twistCurve (1 : AlgebraicClosure (ZMod p))).toAffine =
      (E.twistCurve d₀).toAffine.map (algebraMap (ZMod p) (AlgebraicClosure (ZMod p))) := by
  have h_vc : ellipticBaseChangeVarChange lam •
      E.twistCurve (algebraMap (ZMod p) (AlgebraicClosure (ZMod p)) d₀) =
      E.twistCurve (1 : AlgebraicClosure (ZMod p)) := by
    rw [← hlam]; exact twistCurve_variableChange_mul_sq E (1 : AlgebraicClosure (ZMod p)) lam
  change ((ellipticBaseChangeVarChange lam)⁻¹ • E.twistCurve (1 : AlgebraicClosure (ZMod p))).toAffine =
    ((E.twistCurve d₀).map (algebraMap (ZMod p) (AlgebraicClosure (ZMod p)))).toAffine
  rw [E.twistCurve_map _ d₀, ← h_vc, inv_smul_smul]

private noncomputable def ellipticBaseChangeToOneHom
    (hlam : (1 : AlgebraicClosure (ZMod p)) * (lam : AlgebraicClosure (ZMod p)) ^ 2 =
      algebraMap (ZMod p) (AlgebraicClosure (ZMod p)) d₀) :
    (E.twistCurve d₀).toAffine.FunctionField →ₐ[ZMod p]
      (E.twistCurve (1 : AlgebraicClosure (ZMod p))).toAffine.FunctionField :=
  let k := AlgebraicClosure (ZMod p)
  let W := (E.twistCurve d₀).toAffine
  let W₁ := (E.twistCurve (1 : k)).toAffine
  let φ_vc := (Isogeny.variableChangeIsogeny (ellipticBaseChangeVarChange lam)⁻¹
    (ellipticBaseChange_vc_inv E lam hlam)).fieldPullback
  { φ_vc.toRingHom.comp (WeierstrassCurve.Affine.FunctionField.map W (algebraMap (ZMod p) k)) with
    commutes' := fun c ↦ by
      change φ_vc ((WeierstrassCurve.Affine.FunctionField.map W (algebraMap (ZMod p) k))
        (algebraMap (ZMod p) W.FunctionField c)) = algebraMap (ZMod p) W₁.FunctionField c
      rw [WeierstrassCurve.Affine.FunctionField.map_algebraMap, AlgHom.commutes,
        ← IsScalarTower.algebraMap_apply (ZMod p) k W₁.FunctionField] }

private theorem ellipticBaseChangeToOneHom_genericX
    (hlam : (1 : AlgebraicClosure (ZMod p)) * (lam : AlgebraicClosure (ZMod p)) ^ 2 =
      algebraMap (ZMod p) (AlgebraicClosure (ZMod p)) d₀) :
    let k := AlgebraicClosure (ZMod p)
    let W := (E.twistCurve d₀).toAffine
    let W₁ := (E.twistCurve (1 : k)).toAffine
    ellipticBaseChangeToOneHom E lam hlam W.genericX =
      algebraMap k W₁.FunctionField ((lam : k) ^ 2) * W₁.genericX := by
  intro k W W₁
  let C_lam := ellipticBaseChangeVarChange lam
  have h_vc_inv := ellipticBaseChange_vc_inv E lam hlam
  change (Isogeny.variableChangeIsogeny C_lam⁻¹ h_vc_inv).fieldPullback
      ((WeierstrassCurve.Affine.FunctionField.map W (algebraMap (ZMod p) k)) W.genericX) = _
  rw [WeierstrassCurve.Affine.FunctionField.map_genericX, WeierstrassCurve.Affine.genericX_def,
    Isogeny.fieldPullback_algebraMap, Isogeny.variableChangeIsogeny_pullback,
    Isogeny.variableChangePullback_apply]
  change algebraMap W₁.CoordinateRing W₁.FunctionField
    ((WeierstrassCurve.Affine.CoordinateRing.variableChangeEquiv
      (W := W.map (algebraMap (ZMod p) k)) (W' := E.twistCurve (1 : k)) C_lam⁻¹ h_vc_inv).symm
      (AdjoinRoot.of _ Polynomial.X)) = _
  rw [WeierstrassCurve.Affine.CoordinateRing.variableChangeEquiv_symm_of_X]
  simp only [inv_inv, map_add, map_mul, map_pow]
  dsimp only [C_lam, ellipticBaseChangeVarChange, W₁]
  simp [WeierstrassCurve.Affine.genericX_def, CoordinateRing.mk, ← IsScalarTower.algebraMap_apply k]

private theorem ellipticBaseChangeToOneHom_genericY
    (hlam : (1 : AlgebraicClosure (ZMod p)) * (lam : AlgebraicClosure (ZMod p)) ^ 2 =
      algebraMap (ZMod p) (AlgebraicClosure (ZMod p)) d₀) :
    let k := AlgebraicClosure (ZMod p)
    let W := (E.twistCurve d₀).toAffine
    let W₁ := (E.twistCurve (1 : k)).toAffine
    ellipticBaseChangeToOneHom E lam hlam W.genericY =
      algebraMap k W₁.FunctionField ((lam : k) ^ 3) * W₁.genericY := by
  intro k W W₁
  let C_lam := ellipticBaseChangeVarChange lam
  have h_vc_inv := ellipticBaseChange_vc_inv E lam hlam
  change (Isogeny.variableChangeIsogeny C_lam⁻¹ h_vc_inv).fieldPullback
      ((WeierstrassCurve.Affine.FunctionField.map W (algebraMap (ZMod p) k)) W.genericY) = _
  rw [WeierstrassCurve.Affine.FunctionField.map_genericY, WeierstrassCurve.Affine.genericY_def,
    Isogeny.fieldPullback_algebraMap, Isogeny.variableChangeIsogeny_pullback,
    Isogeny.variableChangePullback_apply]
  change algebraMap W₁.CoordinateRing W₁.FunctionField
    ((WeierstrassCurve.Affine.CoordinateRing.variableChangeEquiv
      (W := W.map (algebraMap (ZMod p) k)) (W' := E.twistCurve (1 : k)) C_lam⁻¹ h_vc_inv).symm
      (AdjoinRoot.root _)) = _
  rw [WeierstrassCurve.Affine.CoordinateRing.variableChangeEquiv_symm_root]
  simp only [inv_inv, map_add, map_mul, map_pow]
  dsimp only [C_lam, ellipticBaseChangeVarChange, W₁]
  simp [WeierstrassCurve.Affine.genericY_def, CoordinateRing.mk, ← IsScalarTower.algebraMap_apply k]

private theorem adjoin_ellipticBaseChangeToOneHom_eq_top
    (hlam : (1 : AlgebraicClosure (ZMod p)) * (lam : AlgebraicClosure (ZMod p)) ^ 2 =
      algebraMap (ZMod p) (AlgebraicClosure (ZMod p)) d₀) :
    let k := AlgebraicClosure (ZMod p)
    let W₁ := (E.twistCurve (1 : k)).toAffine
    IntermediateField.adjoin k (Set.range (ellipticBaseChangeToOneHom E lam hlam)) =
      (⊤ : IntermediateField k W₁.FunctionField) := by
  intro k W₁
  let W := (E.twistCurve d₀).toAffine
  let A := IntermediateField.adjoin k (Set.range (ellipticBaseChangeToOneHom E lam hlam))
  have hX : W₁.genericX ∈ A := by
    have hmul := A.mul_mem (A.algebraMap_mem ((lam : k)⁻¹ ^ 2))
      (IntermediateField.subset_adjoin k _ ⟨W.genericX, rfl⟩)
    rwa [ellipticBaseChangeToOneHom_genericX E lam hlam, ← mul_assoc, ← map_mul, ← mul_pow,
      inv_mul_cancel₀ lam.ne_zero, one_pow, map_one, one_mul] at hmul
  have hY : W₁.genericY ∈ A := by
    have hmul := A.mul_mem (A.algebraMap_mem ((lam : k)⁻¹ ^ 3))
      (IntermediateField.subset_adjoin k _ ⟨W.genericY, rfl⟩)
    rwa [ellipticBaseChangeToOneHom_genericY E lam hlam, ← mul_assoc, ← map_mul, ← mul_pow,
      inv_mul_cancel₀ lam.ne_zero, one_pow, map_one, one_mul] at hmul
  have h_poly : ∀ q : k[X], algebraMap W₁.CoordinateRing W₁.FunctionField (AdjoinRoot.of _ q) ∈ A := fun q ↦ by
    induction q using Polynomial.induction_on with
    | C c => exact A.algebraMap_mem c
    | add _ _ h₁ h₂ => rw [map_add, map_add]; exact A.add_mem h₁ h₂
    | monomial n _ h =>
      rw [pow_succ, ← mul_assoc, map_mul, map_mul]
      have hX_eq : algebraMap W₁.CoordinateRing W₁.FunctionField (AdjoinRoot.of _ Polynomial.X) = W₁.genericX := by
        rw [WeierstrassCurve.Affine.genericX_def]; rfl
      rw [hX_eq]; exact A.mul_mem h hX
  have h_coord : ∀ a : W₁.CoordinateRing, algebraMap W₁.CoordinateRing W₁.FunctionField a ∈ A := fun a ↦ by
    induction a using AdjoinRoot.induction_on with
    | ih q =>
      induction q using Polynomial.induction_on with
      | C p_poly => exact h_poly p_poly
      | add _ _ h₁ h₂ => rw [map_add, map_add]; exact A.add_mem h₁ h₂
      | monomial n _ h =>
        rw [pow_succ, ← mul_assoc, map_mul, map_mul,
          (WeierstrassCurve.Affine.genericY_def (W := W₁)).symm]
        exact A.mul_mem h hY
  rw [eq_top_iff]; intro z hz; clear hz
  obtain ⟨a, b, _, rfl⟩ := IsFractionRing.div_surjective W₁.CoordinateRing z
  exact A.div_mem (h_coord a) (h_coord b)

end EllipticBaseChange

private theorem baseChangeToOneHom_comp_pullbackAlgHom
    {p : ℕ} [Fact p.Prime] {E : EllipticModelℤ} {Crv : HyperellipticCurveData}
    (ϕ : OddMorphismData E Crv.g) (hp : ϕ.HasGoodReductionAt p)
    {d₀ : ZMod p} (hd₀ : d₀ ≠ 0) (lam : (AlgebraicClosure (ZMod p))ˣ)
    (hlam : (1 : AlgebraicClosure (ZMod p)) * (lam : AlgebraicClosure (ZMod p)) ^ 2 =
      algebraMap (ZMod p) (AlgebraicClosure (ZMod p)) d₀)
    [Fact (Irreducible (twistCurvePoly (ZMod p) (Polynomial.map (Int.castRingHom (ZMod p)) Crv.g) d₀))]
    [Fact (Irreducible (twistCurvePoly (AlgebraicClosure (ZMod p))
      (Polynomial.map (Int.castRingHom (AlgebraicClosure (ZMod p))) Crv.g) 1))]
    (z : (E.twistCurve d₀).toAffine.FunctionField) :
    baseChangeToOneHom Crv lam hlam
        (ϕ.pullbackAlgHom (ZMod p) d₀ (hp.xDenK_ne_zero_of_algebra (ZMod p))
          (hp.rDenK_ne_zero_of_algebra (ZMod p))
          (ϕ.twistXRat_ne_C_of_xRat_ne_C hd₀ (hp.xRat_ne_C_of_algebra (ZMod p))) z) =
      ϕ.pullbackAlgHom (AlgebraicClosure (ZMod p)) 1
          (hp.xDenK_ne_zero_of_algebra (AlgebraicClosure (ZMod p)))
          (hp.rDenK_ne_zero_of_algebra (AlgebraicClosure (ZMod p)))
          (ϕ.twistXRat_ne_C_of_xRat_ne_C (one_ne_zero : (1 : AlgebraicClosure (ZMod p)) ≠ 0)
            (hp.xRat_ne_C_of_algebra (AlgebraicClosure (ZMod p))))
          (ellipticBaseChangeToOneHom E lam hlam z) := by
  let k := AlgebraicClosure (ZMod p)
  let W := (E.twistCurve d₀).toAffine
  let W₁ := (E.twistCurve (1 : k)).toAffine
  let F₁ := HyperellipticField k (Polynomial.map (Int.castRingHom k) Crv.g) 1
  let lhsHom : W.FunctionField →+* F₁ :=
    (baseChangeToOneHom Crv lam hlam).toRingHom.comp
      (ϕ.pullbackAlgHom (ZMod p) d₀ (hp.xDenK_ne_zero_of_algebra _)
        (hp.rDenK_ne_zero_of_algebra _)
        (ϕ.twistXRat_ne_C_of_xRat_ne_C hd₀ (hp.xRat_ne_C_of_algebra _))).toRingHom
  let rhsHom : W.FunctionField →+* F₁ :=
    (ϕ.pullbackAlgHom k 1 (hp.xDenK_ne_zero_of_algebra _) (hp.rDenK_ne_zero_of_algebra _)
      (ϕ.twistXRat_ne_C_of_xRat_ne_C one_ne_zero (hp.xRat_ne_C_of_algebra _))).toRingHom.comp
      (ellipticBaseChangeToOneHom E lam hlam).toRingHom
  suffices hring : lhsHom = rhsHom from congrArg (fun f ↦ f z) hring
  apply IsLocalization.ringHom_ext (nonZeroDivisors W.CoordinateRing)
  apply AdjoinRoot.ringHom_ext
  · apply Polynomial.ringHom_ext
    · intro c
      have hc : algebraMap W.CoordinateRing W.FunctionField (AdjoinRoot.of _ (Polynomial.C c)) =
          algebraMap (ZMod p) W.FunctionField c := rfl
      simp only [RingHom.comp_apply]
      rw [hc]
      dsimp only [lhsHom, rhsHom, RingHom.comp_apply, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom]
      rw [AlgHom.commutes, AlgHom.commutes, AlgHom.commutes,
        IsScalarTower.algebraMap_apply (ZMod p) k W₁.FunctionField, AlgHom.commutes,
        ← IsScalarTower.algebraMap_apply (ZMod p) k F₁]
    · have hX : algebraMap W.CoordinateRing W.FunctionField (AdjoinRoot.of _ Polynomial.X) = W.genericX := by
        rw [WeierstrassCurve.Affine.genericX_def]; rfl
      simp only [RingHom.comp_apply]
      rw [hX]
      dsimp only [lhsHom, rhsHom, RingHom.comp_apply, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom]
      rw [OddMorphismData.pullbackAlgHom_genericX, ellipticBaseChangeToOneHom_genericX,
        baseChangeToOneHom_algebraMap_ratFunc, map_mul, AlgHom.commutes,
        OddMorphismData.pullbackAlgHom_genericX, OddMorphismData.twistXRat, OddMorphismData.twistXRat,
        map_mul, ratFuncBaseChange_algebraMap_const, ratFuncBaseChange_xRat, map_mul, map_mul,
        map_one, map_one, one_mul, ← hlam, one_mul,
        ← IsScalarTower.algebraMap_apply k (RatFunc k) F₁, map_pow]
  · have hY : algebraMap W.CoordinateRing W.FunctionField (AdjoinRoot.root _) = W.genericY := by
      rw [WeierstrassCurve.Affine.genericY_def]; rfl
    simp only [RingHom.comp_apply]
    rw [hY]
    dsimp only [lhsHom, rhsHom, RingHom.comp_apply, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom]
    rw [OddMorphismData.pullbackAlgHom_genericY, ellipticBaseChangeToOneHom_genericY,
      map_mul, map_mul, map_mul, map_mul, baseChangeToOneHom_algebraMap_ratFunc,
      baseChangeToOneHom_algebraMap_ratFunc, baseChangeToOneHom_genW,
      ratFuncBaseChange_algebraMap_const, ratFuncBaseChange_rRat, AlgHom.commutes,
      OddMorphismData.pullbackAlgHom_genericY, map_mul, map_one, map_one, one_mul,
      ← hlam, one_mul, ← IsScalarTower.algebraMap_apply k (RatFunc k) F₁, map_pow, map_pow]
    ring

end BaseChangeToOneHelpers

private theorem isIntegrallyClosedIn_of_baseChange_finrank
    {p : ℕ} [Fact p.Prime] {F Ω : Type*} [Field F] [Field Ω]
    [Algebra (ZMod p) F] [Algebra (ZMod p) Ω] [Algebra F Ω] [IsScalarTower (ZMod p) F Ω]
    [Algebra (AlgebraicClosure (ZMod p)) Ω] [IsScalarTower (ZMod p) (AlgebraicClosure (ZMod p)) Ω]
    (hF_ic : IsIntegrallyClosedIn (ZMod p) F)
    (Z : IntermediateField F Ω) [FiniteDimensional F Z]
    (h_rank :
      let k := AlgebraicClosure (ZMod p)
      let F_k := IntermediateField.adjoin k (Set.range (algebraMap F Ω))
      let Z_k := IntermediateField.adjoin F_k (Z : Set Ω)
      Module.finrank F_k Z_k = Module.finrank F Z) :
    IsIntegrallyClosedIn (ZMod p) Z := by
  let k := AlgebraicClosure (ZMod p)
  let F_k := IntermediateField.adjoin k (Set.range (algebraMap F Ω))
  let Z_k := IntermediateField.adjoin F_k (Z : Set Ω)
  have _ : IsScalarTower (ZMod p) F Z :=
    IsScalarTower.of_algebraMap_eq fun x ↦ Subtype.ext (IsScalarTower.algebraMap_apply (ZMod p) F Ω x)
  refine IsIntegralClosure.mk (algebraMap (ZMod p) Z).injective fun {α} ↦ ⟨fun hα ↦ ?_, ?_⟩
  · have hαΩ : IsIntegral (ZMod p) (α : Ω) := hα.map (IsScalarTower.toAlgHom (ZMod p) Z Ω)
    have ⟨c, hc⟩ := mem_range_algebraMap_of_isIntegral_of_isAlgClosed (k := k) hαΩ
    have hα_Fk : (α : Ω) ∈ F_k := hc ▸ F_k.algebraMap_mem c
    let F_α : IntermediateField F Z := IntermediateField.adjoin F ({α} : Set Z)
    have hFα_Fk : ∀ w ∈ F_α, (w : Ω) ∈ F_k := fun w hw ↦
      (IntermediateField.adjoin_le_iff.mpr (fun _ h ↦ (Set.mem_singleton_iff.mp h) ▸ hα_Fk) :
        F_α ≤ { carrier := { w : Z | (w : Ω) ∈ F_k }
                mul_mem' := fun {a b} hx hy ↦ show ((a * b : Z) : Ω) ∈ F_k by
                  rw [Z.coe_mul]; exact F_k.mul_mem hx hy
                add_mem' := fun {a b} hx hy ↦ show ((a + b : Z) : Ω) ∈ F_k by
                  rw [Z.coe_add]; exact F_k.add_mem hx hy
                inv_mem' := fun {a} hx ↦ show ((a⁻¹ : Z) : Ω) ∈ F_k by
                  rw [Z.coe_inv]; exact F_k.inv_mem hx
                algebraMap_mem' := fun f ↦ IntermediateField.subset_adjoin k _ ⟨f, rfl⟩ }) hw
    have _ : FiniteDimensional F_α Z := Module.Finite.of_restrictScalars_finite F F_α Z
    let bZ := Module.finBasis F_α Z
    let v : Fin (Module.finrank F_α Z) → Z_k := fun i ↦
      ⟨(bZ i : Ω), IntermediateField.subset_adjoin F_k _ (bZ i).2⟩
    have hZ_in_S : ∀ z : Z,
        (⟨(z : Ω), IntermediateField.subset_adjoin F_k _ z.2⟩ : Z_k) ∈
          Submodule.span F_k (Set.range v) := fun z ↦ by
      have heq : (⟨(z : Ω), IntermediateField.subset_adjoin F_k _ z.2⟩ : Z_k) =
          ∑ i, (⟨((bZ.repr z i : Z) : Ω), hFα_Fk _ (bZ.repr z i).2⟩ : F_k) • v i := by
        apply Subtype.ext
        rw [IntermediateField.coe_sum, ← congrArg (fun u : Z ↦ (u : Ω)) (bZ.sum_repr z), Z.coe_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Algebra.smul_def, Algebra.smul_def, Z.coe_mul, Z_k.coe_mul]; rfl
      rw [heq]
      exact Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
    have h1 : (1 : Z_k) ∈ Submodule.span F_k (Set.range v) := by convert hZ_in_S 1
    have hmul_S : ∀ i j, v i * v j ∈ Submodule.span F_k (Set.range v) := fun i j ↦ by
      simpa [v] using hZ_in_S (bZ i * bZ j)
    have hB_top : intermediateFieldOfFinSpan v h1 hmul_S = ⊤ := by
      have hle : Z_k ≤ (intermediateFieldOfFinSpan v h1 hmul_S).map Z_k.val :=
        IntermediateField.adjoin_le_iff.mpr fun z hz ↦
          ⟨⟨z, IntermediateField.subset_adjoin F_k _ hz⟩, hZ_in_S ⟨z, hz⟩, rfl⟩
      rw [eq_top_iff]; intro w _
      obtain ⟨y, hy, hyw⟩ := hle w.2
      exact Subtype.ext hyw ▸ hy
    have h_le_rank : Module.finrank F_k Z_k ≤ Module.finrank F_α Z := by
      simpa [Fintype.card_fin] using
        (finrank_le_card_of_intermediateField_eq_top v h1 hmul_S hB_top).2
    have hmul : Module.finrank F Z = Module.finrank F F_α * Module.finrank F_α Z :=
      (Module.finrank_mul_finrank F F_α Z).symm
    have hpos : 0 < Module.finrank F_α Z := Module.finrank_pos
    have hpos2 : 0 < Module.finrank F F_α := Module.finrank_pos
    have hFα_eq : Module.finrank F F_α = 1 := by
      have hle1 : Module.finrank F F_α * Module.finrank F_α Z ≤ 1 * Module.finrank F_α Z := by
        rw [← hmul, ← h_rank, one_mul]; exact h_le_rank
      have hle2 : Module.finrank F F_α ≤ 1 := Nat.le_of_mul_le_mul_right hle1 hpos
      omega
    obtain ⟨β, hβα⟩ := IntermediateField.mem_bot.mp
      (show α ∈ (⊥ : IntermediateField F Z) from (IntermediateField.finrank_eq_one_iff.mp hFα_eq) ▸
        IntermediateField.subset_adjoin F ({α} : Set Z) (Set.mem_singleton α))
    have hβ_int : IsIntegral (ZMod p) β := by
      have hβΩ : (IsScalarTower.toAlgHom (ZMod p) F Ω) β = (α : Ω) := by
        change algebraMap F Ω β = (α : Ω)
        rw [← hβα]; exact (IsScalarTower.algebraMap_apply F Z Ω β).symm
      exact (isIntegral_algHom_iff (IsScalarTower.toAlgHom (ZMod p) F Ω)
        (algebraMap F Ω).injective).mp (hβΩ ▸ hαΩ)
    obtain ⟨c, hcb⟩ := (IsIntegralClosure.isIntegral_iff (A := ZMod p) (R := ZMod p) (B := F)).mp hβ_int
    exact ⟨c, by rw [← hβα, ← hcb, ← IsScalarTower.algebraMap_apply (ZMod p) F Z]⟩
  · rintro ⟨c, rfl⟩; exact isIntegral_algebraMap

private theorem isUnramifiedAbelianCover_of_baseEquiv
    {Fq B B' Y : Type*} [Field Fq] [Finite Fq] [Field B] [Field B'] [Field Y]
    [Algebra Fq B] [Algebra Fq B'] [Algebra Fq Y]
    [Algebra B Y] [IsScalarTower Fq B Y]
    (e : B' ≃ₐ[Fq] B) (hcov : IsUnramifiedAbelianCover Fq B Y) :
    let _ : Algebra B' Y := Algebra.compHom Y e.toRingHom
    have _ : IsScalarTower Fq B' Y := isScalarTower_compHom_algEquiv e
    IsUnramifiedAbelianCover Fq B' Y ∧ Nonempty (Gal(Y/B') ≃* Gal(Y/B)) := by
  intro _ _
  have _ : FiniteDimensional B Y := hcov.finiteDimensional
  have _ : IsGalois B Y := hcov.isGalois
  have hcov' : IsUnramifiedAbelianCover Fq B' Y := by
    let _ : Algebra B B' := e.symm.toRingHom.toAlgebra
    let _ : Algebra Y Y := Algebra.id Y
    have _ : IsScalarTower Fq B B' := isScalarTower_of_algHom e.symm.toAlgHom
    have _ : IsScalarTower B B' Y := IsScalarTower.of_algebraMap_eq fun b ↦ by
      change algebraMap B Y b = algebraMap B Y (e (e.symm b)); simp
    have _ : IsScalarTower B Y Y := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
    have _ : IsScalarTower B' Y Y := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
    have hgen : Algebra.adjoin B' (Set.range (algebraMap Y Y)) = ⊤ :=
      eq_top_iff.mpr fun y _ ↦ Algebra.subset_adjoin ⟨y, rfl⟩
    exact pullbackCompositum_isUnramifiedAbelianCover hcov
      (isFunctionField_of_algEquiv e.symm hcov.isFunctionField_base)
      (isIntegrallyClosedIn_of_algEquiv e.symm hcov.isIntegrallyClosed_base)
      hcov.isIntegrallyClosed_cover hgen
  exact ⟨hcov', ⟨{
    toFun := fun σ ↦
      { σ with commutes' := fun b ↦ by obtain ⟨b', rfl⟩ := e.surjective b; exact σ.commutes b' }
    invFun := fun σ ↦ { σ with commutes' := fun b' ↦ σ.commutes (e b') }
    left_inv := fun _ ↦ by ext; rfl
    right_inv := fun _ ↦ by ext; rfl
    map_mul' := fun _ _ ↦ by ext; rfl }⟩⟩

section IntermediateFieldCompositumHelpers

private theorem linearDisjoint_of_finrank_mul
    {F Ω : Type*} [Field F] [Field Ω] [Algebra F Ω]
    (X₁ X₂ : IntermediateField F Ω)
    [FiniteDimensional F X₁] [FiniteDimensional F X₂] [IsGalois F X₁]
    (h_rank : Module.finrank F ↥(X₁ ⊔ X₂) = Module.finrank F X₁ * Module.finrank F X₂) :
    X₁.LinearDisjoint X₂ := by
  refine IntermediateField.LinearDisjoint.of_inf_eq_bot ?_
  by_contra hne
  let M : IntermediateField F Ω := X₁ ⊓ X₂
  have hM_ne : Module.finrank F M ≠ 1 := fun h1 ↦
    hne (show X₁ ⊓ X₂ = ⊥ from IntermediateField.finrank_eq_one_iff.mp h1)
  have hM_gt : 1 < Module.finrank F M :=
    Nat.lt_of_le_of_ne (Nat.succ_le_of_lt Module.finrank_pos) hM_ne.symm
  let _ : Algebra M X₁ := (Subalgebra.inclusion (inf_le_left : M ≤ X₁)).toAlgebra
  have _ : IsScalarTower F M X₁ := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  let _ : Algebra M X₂ := (Subalgebra.inclusion (inf_le_right : M ≤ X₂)).toAlgebra
  have _ : IsScalarTower F M X₂ := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have _ : FiniteDimensional M X₂ := Module.Finite.of_restrictScalars_finite F M X₂
  have _ : Module.Free M X₂ := Module.Free.of_divisionRing M X₂
  let b₂ := Module.finBasis M X₂
  let X_top := X₁ ⊔ X₂
  let _ : Algebra X₁ X_top := (Subalgebra.inclusion (le_sup_left : X₁ ≤ X_top)).toAlgebra
  have _ : IsScalarTower F X₁ X_top := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have _ : Module.Free X₁ X_top := Module.Free.of_divisionRing X₁ X_top
  let v : Fin (Module.finrank M X₂) → X_top := fun i ↦
    ⟨(b₂ i : Ω), (le_sup_right : X₂ ≤ X_top) (b₂ i).2⟩
  have hX₂_in_S : ∀ y : X₂,
      (⟨(y : Ω), (le_sup_right : X₂ ≤ X_top) y.2⟩ : X_top) ∈ Submodule.span X₁ (Set.range v) :=
    fun y ↦ by
      have heq : (⟨(y : Ω), (le_sup_right : X₂ ≤ X_top) y.2⟩ : X_top) =
          ∑ i, (⟨((b₂.repr y i : Ω)), (inf_le_left : M ≤ X₁) (b₂.repr y i).2⟩ : X₁) • v i := by
        apply Subtype.ext
        rw [X_top.coe_sum, ← congrArg (fun u : X₂ ↦ (u : Ω)) (b₂.sum_repr y), X₂.coe_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Algebra.smul_def, Algebra.smul_def, X₂.coe_mul, X_top.coe_mul]; rfl
      rw [heq]
      exact Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  have h1 : (1 : X_top) ∈ Submodule.span X₁ (Set.range v) := by convert hX₂_in_S 1
  have hmul_S : ∀ i j, v i * v j ∈ Submodule.span X₁ (Set.range v) := fun i j ↦ by
    simpa [v] using hX₂_in_S (b₂ i * b₂ j)
  let B_field := intermediateFieldOfFinSpan v h1 hmul_S
  have hB_top : B_field = ⊤ := by
    have hle : X_top ≤ (B_field.restrictScalars F).map X_top.val := sup_le
      (fun x hx ↦ ⟨⟨x, (le_sup_left : X₁ ≤ X_top) hx⟩, B_field.algebraMap_mem ⟨x, hx⟩, rfl⟩)
      (fun y hy ↦ ⟨⟨y, (le_sup_right : X₂ ≤ X_top) hy⟩, hX₂_in_S ⟨y, hy⟩, rfl⟩)
    rw [eq_top_iff]; intro z hz; clear hz
    obtain ⟨w, hw, hwz⟩ := hle z.2
    exact Subtype.ext hwz ▸ hw
  have hle_X₁ : Module.finrank X₁ X_top ≤ Module.finrank M X₂ := by
    simpa [Fintype.card_fin] using (finrank_le_card_of_intermediateField_eq_top v h1 hmul_S hB_top).2
  have hmul_top : Module.finrank F X₁ * Module.finrank X₁ X_top = Module.finrank F X_top :=
    Module.finrank_mul_finrank F X₁ X_top
  have hmul_2 : Module.finrank F M * Module.finrank M X₂ = Module.finrank F X₂ :=
    Module.finrank_mul_finrank F M X₂
  have hpos1 : 0 < Module.finrank F X₁ := Module.finrank_pos
  have hpos2 : 0 < Module.finrank M X₂ := Module.finrank_pos
  have hstrict : Module.finrank M X₂ < Module.finrank F X₂ := by
    rw [← hmul_2]; exact lt_mul_of_one_lt_left hpos2 hM_gt
  have hfin_lt : Module.finrank F X_top < Module.finrank F X₁ * Module.finrank F X₂ := by
    rw [← hmul_top]
    exact lt_of_le_of_lt (Nat.mul_le_mul_left _ hle_X₁) (Nat.mul_lt_mul_of_pos_left hstrict hpos1)
  exact absurd h_rank (ne_of_lt hfin_lt)

private theorem divisor_principal_pow {k F : Type*} [Field k] [Field F] [Algebra k F]
    (hF : IsFunctionField k F) (x : Fˣ) (n : ℕ) :
    Divisor.principal hF (x ^ n) = n • Divisor.principal hF x := by
  induction n with
  | zero =>
    rw [pow_zero, zero_smul]
    exact (Divisor.principalHom_apply hF 0).symm.trans (map_zero (Divisor.principalHom hF))
  | succ n ih => rw [pow_succ, Divisor.principal_mul hF, ih, succ_nsmul]

private theorem divisor_principal_inv {k F : Type*} [Field k] [Field F] [Algebra k F]
    (hF : IsFunctionField k F) (x : Fˣ) :
    Divisor.principal hF x⁻¹ = -Divisor.principal hF x := by
  apply eq_neg_of_add_eq_zero_left
  rw [← Divisor.principal_mul hF, inv_mul_cancel]
  exact (Divisor.principalHom_apply hF 0).symm.trans (map_zero (Divisor.principalHom hF))

private theorem goodPrimeUSum_apply_eq_zero_of_mul_principal
    {E : EllipticModelℤ} {C : HyperellipticCurveData}
    {ϕ₁ ϕ₂ : OddMorphismData E C.g} {p : ℕ} [Fact p.Prime]
    (hp₁ : ϕ₁.HasGoodReductionAt p) (hp₂ : ϕ₂.HasGoodReductionAt p)
    [Fact (Irreducible (twistCurvePoly (AlgebraicClosure (ZMod p))
      (Polynomial.map (Int.castRingHom (AlgebraicClosure (ZMod p))) C.g) 1))]
    [(E.twistCurve (1 : AlgebraicClosure (ZMod p))).IsElliptic]
    (ℓ : ℕ) (hℓ0 : ℓ ≠ 0) (a : ℕ)
    (f₁ f₂ : (E.twistCurve (1 : AlgebraicClosure (ZMod p))).toAffine.FunctionFieldˣ)
    (D₁ D₂ : Divisor (AlgebraicClosure (ZMod p))
      (E.twistCurve (1 : AlgebraicClosure (ZMod p))).toAffine.FunctionField)
    (T₁ T₂ : (E.twistCurve (1 : AlgebraicClosure (ZMod p))).toAffine.Point)
    (u : (HyperellipticField (AlgebraicClosure (ZMod p))
      (Polynomial.map (Int.castRingHom (AlgebraicClosure (ZMod p))) C.g) 1)ˣ)
    (hD₁ : ℓ • D₁ =
      Divisor.principal (E.twistCurve (1 : AlgebraicClosure (ZMod p))).toAffine.isFunctionField f₁)
    (hD₂ : ℓ • D₂ =
      Divisor.principal (E.twistCurve (1 : AlgebraicClosure (ZMod p))).toAffine.isFunctionField f₂)
    (hT₁ : ((E.twistCurve (1 : AlgebraicClosure (ZMod p))).toAffine.pointEquivDegreeZeroDivisorClass T₁ :
        (Place.orderSystem (E.twistCurve (1 : AlgebraicClosure (ZMod p))).toAffine.isFunctionField).ClassGroup) =
      (Place.orderSystem (E.twistCurve (1 : AlgebraicClosure (ZMod p))).toAffine.isFunctionField).divisorClass D₁)
    (hT₂ : ((E.twistCurve (1 : AlgebraicClosure (ZMod p))).toAffine.pointEquivDegreeZeroDivisorClass T₂ :
        (Place.orderSystem (E.twistCurve (1 : AlgebraicClosure (ZMod p))).toAffine.isFunctionField).ClassGroup) =
      (Place.orderSystem (E.twistCurve (1 : AlgebraicClosure (ZMod p))).toAffine.isFunctionField).divisorClass D₂)
    (hu : ϕ₁.pullbackAlgHom (AlgebraicClosure (ZMod p)) 1
        (hp₁.xDenK_ne_zero_of_algebra _) (hp₁.rDenK_ne_zero_of_algebra _)
        (ϕ₁.twistXRat_ne_C_of_xRat_ne_C one_ne_zero (hp₁.xRat_ne_C_of_algebra _))
        (f₁ : (E.twistCurve (1 : AlgebraicClosure (ZMod p))).toAffine.FunctionField) ^ a *
      (ϕ₂.pullbackAlgHom (AlgebraicClosure (ZMod p)) 1
        (hp₂.xDenK_ne_zero_of_algebra _) (hp₂.rDenK_ne_zero_of_algebra _)
        (ϕ₂.twistXRat_ne_C_of_xRat_ne_C one_ne_zero (hp₂.xRat_ne_C_of_algebra _))
        (f₂ : (E.twistCurve (1 : AlgebraicClosure (ZMod p))).toAffine.FunctionField))⁻¹ =
      (u : HyperellipticField (AlgebraicClosure (ZMod p))
        (Polynomial.map (Int.castRingHom (AlgebraicClosure (ZMod p))) C.g) 1) ^ ℓ) :
    goodPrimeUSum hp₁ hp₂ (a • T₁, -T₂) = 0 := by
  let k := AlgebraicClosure (ZMod p)
  let W₁ := (E.twistCurve (1 : k)).toAffine
  have _ : W₁.IsElliptic := ‹(E.twistCurve (1 : AlgebraicClosure (ZMod p))).IsElliptic›
  let F₁ := HyperellipticField k (Polynomial.map (Int.castRingHom k) C.g) 1
  have hF₁ := HyperellipticField.isFunctionField (K := k)
    (gK := Polynomial.map (Int.castRingHom k) C.g) (d := (1 : k))
  let φ₁ := ϕ₁.pullbackAlgHom k 1 (hp₁.xDenK_ne_zero_of_algebra k)
    (hp₁.rDenK_ne_zero_of_algebra k)
    (ϕ₁.twistXRat_ne_C_of_xRat_ne_C one_ne_zero (hp₁.xRat_ne_C_of_algebra k))
  let φ₂ := ϕ₂.pullbackAlgHom k 1 (hp₂.xDenK_ne_zero_of_algebra k)
    (hp₂.rDenK_ne_zero_of_algebra k)
    (ϕ₂.twistXRat_ne_C_of_xRat_ne_C one_ne_zero (hp₂.xRat_ne_C_of_algebra k))
  let h1 := algHomConorm W₁.isFunctionField hF₁ φ₁
  let h2 := algHomConorm W₁.isFunctionField hF₁ φ₂
  have h_sum_conorm :
      (ℓ : ℕ) • (h1 (a • D₁) - h2 D₂) = (ℓ : ℕ) • Divisor.principal hF₁ u := by
    rw [smul_sub, ← map_nsmul, ← map_nsmul, nsmul_left_comm, hD₁, hD₂, map_nsmul,
      algHomConorm_principal W₁.isFunctionField hF₁ φ₁ f₁,
      algHomConorm_principal W₁.isFunctionField hF₁ φ₂ f₂]
    have hu_u : (Units.map φ₁.toMonoidHom f₁) ^ a * (Units.map φ₂.toMonoidHom f₂)⁻¹ = u ^ ℓ :=
      Units.ext (by simpa using hu)
    rw [← divisor_principal_pow, sub_eq_add_neg, ← divisor_principal_inv, ← Divisor.principal_mul,
      hu_u, divisor_principal_pow]
  have hD_prin : h1 (a • D₁) - h2 D₂ = Divisor.principal hF₁ u := by
    ext P
    have hP := congrArg (fun E : Divisor k F₁ ↦ E P) h_sum_conorm
    simp only [Finsupp.coe_smul, Pi.smul_apply, nsmul_eq_mul] at hP
    exact mul_left_cancel₀ (Nat.cast_ne_zero.mpr hℓ0) hP
  apply Subtype.ext
  change (pointPullback W₁ hF₁ φ₁ (a • T₁)).1 + (pointPullback W₁ hF₁ φ₂ (-T₂)).1 = 0
  have hc1 : (pointPullback W₁ hF₁ φ₁ (a • T₁)).1 =
      (Place.orderSystem hF₁).divisorClass (h1 (a • D₁)) := by
    rw [map_nsmul, AddSubmonoidClass.coe_nsmul, coe_pointPullback, hT₁,
      Divisor.conormClassGroup_divisorClass, map_nsmul, map_nsmul]; congr 2
  have hc2 : (pointPullback W₁ hF₁ φ₂ (-T₂)).1 =
      -(Place.orderSystem hF₁).divisorClass (h2 D₂) := by
    rw [map_neg, AddSubgroup.coe_neg, coe_pointPullback, hT₂,
      Divisor.conormClassGroup_divisorClass]; congr 2
  rw [hc1, hc2, ← sub_eq_add_neg, ← map_sub, hD_prin]
  exact (Divisor.divisorClass_eq_zero_iff hF₁).mpr ⟨u, rfl⟩

private theorem finrank_adjoin_range_le
    {B Y F Ω : Type*} [Field B] [Field Y] [Field F] [Field Ω]
    [Algebra B Y] [Algebra B F] [Algebra B Ω] [Algebra F Ω]
    [IsScalarTower B F Ω] [FiniteDimensional B Y]
    (θ : Y →ₐ[B] Ω) :
    let X : IntermediateField F Ω := IntermediateField.adjoin F (Set.range θ)
    FiniteDimensional F X ∧ Module.finrank F X ≤ Module.finrank B Y := by
  intro X
  let bY := Module.finBasis B Y
  let v : Fin (Module.finrank B Y) → X := fun i ↦
    ⟨θ (bY i), IntermediateField.subset_adjoin F _ ⟨bY i, rfl⟩⟩
  have hY_in_S : ∀ y : Y,
      (⟨θ y, IntermediateField.subset_adjoin F _ ⟨y, rfl⟩⟩ : X) ∈ Submodule.span F (Set.range v) :=
    fun y ↦ by
      have heq : (⟨θ y, IntermediateField.subset_adjoin F _ ⟨y, rfl⟩⟩ : X) =
          ∑ i, (algebraMap B F (bY.repr y i)) • v i := by
        apply Subtype.ext
        rw [X.coe_sum]
        calc θ y = θ (∑ i, bY.repr y i • bY i) := by rw [bY.sum_repr y]
          _ = ∑ i, algebraMap B Ω (bY.repr y i) * θ (bY i) := by
              simp [map_sum, Algebra.smul_def, θ.commutes]
          _ = ∑ i, ↑(algebraMap B F (bY.repr y i) • v i) := by
              refine Finset.sum_congr rfl fun i _ ↦ ?_
              rw [Algebra.smul_def, X.coe_mul]
              exact congrArg (· * (v i : Ω))
                ((IsScalarTower.algebraMap_apply B F Ω _).trans
                  (IsScalarTower.algebraMap_apply F X Ω _))
      rw [heq]
      exact Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  have h1 : (1 : X) ∈ Submodule.span F (Set.range v) := by
    have h : (1 : X) = ⟨θ 1, IntermediateField.subset_adjoin F _ ⟨1, rfl⟩⟩ :=
      Subtype.ext (map_one θ).symm
    exact h ▸ hY_in_S 1
  have hmul_S : ∀ i j, v i * v j ∈ Submodule.span F (Set.range v) := fun i j ↦ by
    simpa [v, map_mul] using hY_in_S (bY i * bY j)
  have hB_top : intermediateFieldOfFinSpan v h1 hmul_S = ⊤ := by
    have hle : X ≤ (intermediateFieldOfFinSpan v h1 hmul_S).map X.val :=
      IntermediateField.adjoin_le_iff.mpr fun _ ⟨y, hy⟩ ↦
        hy ▸ ⟨⟨θ y, IntermediateField.subset_adjoin F _ ⟨y, rfl⟩⟩, hY_in_S y, rfl⟩
    rw [eq_top_iff]; intro w _
    obtain ⟨z, hz, hzw⟩ := hle w.2
    exact Subtype.ext hzw ▸ hz
  simpa [Fintype.card_fin] using finrank_le_card_of_intermediateField_eq_top v h1 hmul_S hB_top

private theorem finrank_sup_le_mul
    {F Ω : Type*} [Field F] [Field Ω] [Algebra F Ω]
    (X₁ X₂ : IntermediateField F Ω)
    [FiniteDimensional F X₁] [FiniteDimensional F X₂] :
    FiniteDimensional F ↥(X₁ ⊔ X₂) ∧
      Module.finrank F ↥(X₁ ⊔ X₂) ≤ Module.finrank F X₁ * Module.finrank F X₂ := by
  let X_top := X₁ ⊔ X₂
  let b₁ := Module.finBasis F X₁
  let b₂ := Module.finBasis F X₂
  let v : Fin (Module.finrank F X₁) × Fin (Module.finrank F X₂) → X_top := fun p ↦
    ⟨(b₁ p.1 : Ω) * (b₂ p.2 : Ω),
      X_top.mul_mem ((le_sup_left : X₁ ≤ X_top) (b₁ p.1).2)
        ((le_sup_right : X₂ ≤ X_top) (b₂ p.2).2)⟩
  have hmul_in_S : ∀ (x : X₁) (y : X₂),
      (⟨(x : Ω) * (y : Ω), X_top.mul_mem ((le_sup_left : X₁ ≤ X_top) x.2)
        ((le_sup_right : X₂ ≤ X_top) y.2)⟩ : X_top) ∈ Submodule.span F (Set.range v) := fun x y ↦ by
    have heq : (⟨(x : Ω) * (y : Ω), X_top.mul_mem ((le_sup_left : X₁ ≤ X_top) x.2)
        ((le_sup_right : X₂ ≤ X_top) y.2)⟩ : X_top) =
        ∑ p : Fin (Module.finrank F X₁) × Fin (Module.finrank F X₂),
          (b₁.repr x p.1 * b₂.repr y p.2) • v p := by
      have hx_sum : (x : Ω) = ∑ i, (b₁.repr x i • b₁ i : X₁) :=
        (congrArg (fun u : X₁ ↦ (u : Ω)) (b₁.sum_repr x)).symm
      have hy_sum : (y : Ω) = ∑ j, (b₂.repr y j • b₂ j : X₂) :=
        (congrArg (fun u : X₂ ↦ (u : Ω)) (b₂.sum_repr y)).symm
      apply Subtype.ext
      rw [X_top.coe_sum, Fintype.sum_prod_type]
      calc ((⟨(x : Ω) * (y : Ω), X_top.mul_mem ((le_sup_left : X₁ ≤ X_top) x.2)
            ((le_sup_right : X₂ ≤ X_top) y.2)⟩ : X_top) : Ω)
          = (x : Ω) * (y : Ω) := rfl
        _ = (∑ i, ((b₁.repr x i • b₁ i : X₁) : Ω)) * (∑ j, ((b₂.repr y j • b₂ j : X₂) : Ω)) := by
            rw [hx_sum, hy_sum, X₁.coe_sum, X₂.coe_sum]
        _ = ∑ i, ∑ j, ((b₁.repr x i • b₁ i : X₁) : Ω) * ((b₂.repr y j • b₂ j : X₂) : Ω) :=
            Finset.sum_mul_sum _ _ _ _
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      simp [Algebra.smul_def, X₁.coe_mul, X₂.coe_mul, X_top.coe_mul, v]; ring
    rw [heq]
    exact Submodule.sum_mem _ fun p _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨p, rfl⟩)
  have h1 : (1 : X_top) ∈ Submodule.span F (Set.range v) := by
    convert hmul_in_S 1 1 using 1; exact Subtype.ext (by simp)
  have hmul_S : ∀ p q, v p * v q ∈ Submodule.span F (Set.range v) := fun ⟨i₁, j₁⟩ ⟨i₂, j₂⟩ ↦ by
    have hv : v (i₁, j₁) * v (i₂, j₂) =
        ⟨↑(b₁ i₁ * b₁ i₂) * ↑(b₂ j₁ * b₂ j₂),
          X_top.mul_mem ((le_sup_left : X₁ ≤ X_top) (b₁ i₁ * b₁ i₂).2)
            ((le_sup_right : X₂ ≤ X_top) (b₂ j₁ * b₂ j₂).2)⟩ := by
      apply Subtype.ext; simp only [v, X₁.coe_mul, X₂.coe_mul, X_top.coe_mul]; ring
    exact hv ▸ hmul_in_S (b₁ i₁ * b₁ i₂) (b₂ j₁ * b₂ j₂)
  let B_field := intermediateFieldOfFinSpan v h1 hmul_S
  have hB_top : B_field = ⊤ := by
    have hle : X_top ≤ B_field.map X_top.val := sup_le
      (fun x hx ↦ ⟨⟨(x : Ω) * 1, by simpa using (le_sup_left : X₁ ≤ X_top) hx⟩,
        by change (⟨(⟨x, hx⟩ : X₁) * (1 : X₂), _⟩ : X_top) ∈ Submodule.span F (Set.range v)
           exact hmul_in_S ⟨x, hx⟩ 1, by simp⟩)
      (fun y hy ↦ ⟨⟨1 * (y : Ω), by simpa using (le_sup_right : X₂ ≤ X_top) hy⟩,
        by change (⟨(1 : X₁) * (⟨y, hy⟩ : X₂), _⟩ : X_top) ∈ Submodule.span F (Set.range v)
           exact hmul_in_S 1 ⟨y, hy⟩, by simp⟩)
    rw [eq_top_iff]; intro z hz; clear hz
    obtain ⟨w, hw, hwz⟩ := hle z.2
    exact Subtype.ext hwz ▸ hw
  simpa [Fintype.card_prod, Fintype.card_fin] using
    finrank_le_card_of_intermediateField_eq_top v h1 hmul_S hB_top

private theorem finrank_baseChange_le
    {F K_ext Ω : Type*} [Field F] [Field K_ext] [Field Ω]
    [Algebra F Ω] [Algebra K_ext Ω]
    (hF_le : ∀ f : F, algebraMap F Ω f ∈ Set.range (algebraMap K_ext Ω))
    (Z : IntermediateField F Ω) [FiniteDimensional F Z] :
    let Z_K : IntermediateField K_ext Ω := IntermediateField.adjoin K_ext (Z : Set Ω)
    FiniteDimensional K_ext Z_K ∧ Module.finrank K_ext Z_K ≤ Module.finrank F Z := by
  intro Z_K
  let bZ := Module.finBasis F Z
  let v : Fin (Module.finrank F Z) → Z_K := fun i ↦
    ⟨(bZ i : Ω), IntermediateField.subset_adjoin K_ext _ (bZ i).2⟩
  have hZ_in_S : ∀ z : Z,
      (⟨(z : Ω), IntermediateField.subset_adjoin K_ext _ z.2⟩ : Z_K) ∈
        Submodule.span K_ext (Set.range v) := fun z ↦ by
    choose c hc using fun i ↦ hF_le (bZ.repr z i)
    have heq : (⟨(z : Ω), IntermediateField.subset_adjoin K_ext _ z.2⟩ : Z_K) =
        ∑ i, c i • v i := by
      apply Subtype.ext
      rw [Z_K.coe_sum, ← congrArg (fun u : Z ↦ (u : Ω)) (bZ.sum_repr z), Z.coe_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Algebra.smul_def, Algebra.smul_def, Z.coe_mul, Z_K.coe_mul]
      change algebraMap F Ω (bZ.repr z i) * (bZ i : Ω) = algebraMap K_ext Ω (c i) * (v i : Ω)
      rw [hc i]
    rw [heq]
    exact Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  have h1 : (1 : Z_K) ∈ Submodule.span K_ext (Set.range v) := hZ_in_S 1
  have hmul_S : ∀ i j, v i * v j ∈ Submodule.span K_ext (Set.range v) := fun i j ↦ by
    simpa [v] using hZ_in_S (bZ i * bZ j)
  have hB_top : intermediateFieldOfFinSpan v h1 hmul_S = ⊤ := by
    have hle : Z_K ≤ (intermediateFieldOfFinSpan v h1 hmul_S).map Z_K.val :=
      IntermediateField.adjoin_le_iff.mpr fun z hz ↦
        ⟨⟨z, IntermediateField.subset_adjoin K_ext _ hz⟩, hZ_in_S ⟨z, hz⟩, rfl⟩
    rw [eq_top_iff]; intro w _
    obtain ⟨y, hy, hyw⟩ := hle w.2
    exact Subtype.ext hyw ▸ hy
  simpa [Fintype.card_fin] using finrank_le_card_of_intermediateField_eq_top v h1 hmul_S hB_top

private theorem algebra_adjoin_eq_top_of_sup
    {F Ω : Type*} [Field F] [Field Ω] [Algebra F Ω]
    (W Y F_k : IntermediateField F Ω)
    [Algebra W Y] (hcompat_WY : ∀ w : W, (algebraMap W Y w : Ω) = (w : Ω))
    [FiniteDimensional W Y] (hW_F : W ≤ F_k) :
    let X := F_k ⊔ Y
    let _ : Algebra F_k ↥X := (Subalgebra.inclusion (le_sup_left : F_k ≤ X)).toAlgebra
    let _ : Algebra Y ↥X := (Subalgebra.inclusion (le_sup_right : Y ≤ X)).toAlgebra
    Algebra.adjoin ↥F_k (Set.range (algebraMap ↥Y ↥X)) = ⊤ := by
  intro X _ _
  have _ : IsScalarTower F F_k X := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  let _ : Algebra W F_k := (Subalgebra.inclusion hW_F).toAlgebra
  have hW_Y : W ≤ Y := fun x hx ↦ by
    have hw : (algebraMap W Y ⟨x, hx⟩ : Ω) = x := hcompat_WY ⟨x, hx⟩
    exact hw ▸ (algebraMap W Y ⟨x, hx⟩).2
  let _ : Algebra W Ω := W.val.toRingHom.toAlgebra
  let _ : Algebra F_k Ω := F_k.val.toRingHom.toAlgebra
  let Y_W : IntermediateField W Ω := IntermediateField.adjoin W (Y : Set Ω)
  have hY_eq : ∀ x : Ω, x ∈ Y_W ↔ x ∈ Y := fun x ↦ ⟨fun hx ↦
    (IntermediateField.adjoin_le_iff.mpr (fun _ hz ↦ hz) :
      Y_W ≤ { carrier := { z : Ω | z ∈ Y }, zero_mem' := Y.zero_mem, one_mem' := Y.one_mem,
              add_mem' := Y.add_mem, mul_mem' := Y.mul_mem, inv_mem' := fun _ ↦ Y.inv_mem,
              algebraMap_mem' := fun w ↦ by
                have : algebraMap (↥W) Ω w = (w : Ω) := by simp [RingHom.algebraMap_toAlgebra]
                exact this ▸ hW_Y w.2 }) hx,
    fun hz ↦ IntermediateField.subset_adjoin W (Y : Set Ω) hz⟩
  let e_YW : Y_W ≃ₐ[W] Y :=
    { toFun := fun y ↦ ⟨y.1, (hY_eq y.1).mp y.2⟩, invFun := fun y ↦ ⟨y.1, (hY_eq y.1).mpr y.2⟩
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl,
      map_mul' := fun _ _ ↦ rfl, map_add' := fun _ _ ↦ rfl
      commutes' := fun w ↦ Subtype.ext <| by
        have h0 : ((⟨((algebraMap (↥W) (↥Y_W) w : Y_W) : Ω),
            (hY_eq _).mp (algebraMap (↥W) (↥Y_W) w).2⟩ : Y) : Ω) =
            Y_W.val (algebraMap (↥W) (↥Y_W) w) := rfl
        rw [h0, Y_W.val.commutes w]; simp [RingHom.algebraMap_toAlgebra, (hcompat_WY w).symm] }
  have _ : FiniteDimensional W Y_W := e_YW.symm.toLinearEquiv.finiteDimensional
  let Y_F : IntermediateField F_k Ω := IntermediateField.adjoin F_k (Y_W : Set Ω)
  have hfin_YF : FiniteDimensional F_k Y_F :=
    (finrank_baseChange_le (fun w ↦ ⟨⟨w.1, hW_F w.2⟩, by simp [RingHom.algebraMap_toAlgebra]⟩) Y_W).1
  let S_k : IntermediateField F Ω :=
    { toSubsemiring := Y_F.toSubsemiring
      algebraMap_mem' := fun c ↦ by
        change algebraMap F Ω c ∈ Y_F
        rw [IsScalarTower.algebraMap_apply F F_k Ω]
        exact Y_F.algebraMap_mem (algebraMap F F_k c)
      inv_mem' := fun _ hx ↦ Y_F.inv_mem hx }
  have hX_S : X ≤ S_k := sup_le (fun x hx ↦ show x ∈ Y_F from Y_F.algebraMap_mem ⟨x, hx⟩)
    (fun y hy ↦ IntermediateField.subset_adjoin F_k _ ((hY_eq y).mpr hy))
  have hfin_X : FiniteDimensional F_k X :=
    Module.Finite.of_injective
      ({ toFun := fun x : X ↦ ⟨x.1, hX_S x.2⟩, map_add' := fun _ _ ↦ rfl,
         map_smul' := fun _ _ ↦ rfl } : X →ₗ[F_k] Y_F)
      fun _ _ hxy ↦ Subtype.ext (congrArg (fun z : Y_F ↦ (z : Ω)) hxy)
  let A : Subalgebra F_k X := Algebra.adjoin F_k (Set.range (algebraMap Y X))
  have hfin_A : FiniteDimensional F_k A :=
    Module.Finite.of_injective A.val.toLinearMap Subtype.val_injective
  let A_field : IntermediateField F_k X :=
    { A with inv_mem' := fun _ hx ↦ inv_mem_of_finiteDimensional_subalgebra A hfin_A hx }
  let A_Ω : IntermediateField F Ω :=
    { carrier := { x : Ω | ∃ hx : x ∈ X, (⟨x, hx⟩ : X) ∈ A_field }
      zero_mem' := ⟨X.zero_mem, A_field.zero_mem⟩, one_mem' := ⟨X.one_mem, A_field.one_mem⟩
      add_mem' := fun ⟨hx, hxA⟩ ⟨hy, hyA⟩ ↦ ⟨X.add_mem hx hy, A_field.add_mem hxA hyA⟩
      mul_mem' := fun ⟨hx, hxA⟩ ⟨hy, hyA⟩ ↦ ⟨X.mul_mem hx hy, A_field.mul_mem hxA hyA⟩
      algebraMap_mem' := fun c ↦ ⟨X.algebraMap_mem c, A_field.algebraMap_mem (algebraMap F F_k c)⟩
      inv_mem' := fun _ ⟨hx, hxA⟩ ↦ ⟨X.inv_mem hx, A_field.inv_mem hxA⟩ }
  have hX_A : X ≤ A_Ω := sup_le
    (fun x hx ↦ ⟨(le_sup_left : F_k ≤ X) hx, A_field.algebraMap_mem ⟨x, hx⟩⟩)
    (fun y hy ↦ ⟨(le_sup_right : Y ≤ X) hy, Algebra.subset_adjoin ⟨⟨y, hy⟩, rfl⟩⟩)
  exact eq_top_iff.mpr fun x _ ↦ (hX_A x.2).2

end IntermediateFieldCompositumHelpers

section NoCollapseHelpers

private noncomputable abbrev pullbackOneAlgHom {p : ℕ} [Fact p.Prime] {E : EllipticModelℤ}
    {C : HyperellipticCurveData} (ϕ : OddMorphismData E C.g) (hp : ϕ.HasGoodReductionAt p)
    [Fact (Irreducible (twistCurvePoly (AlgebraicClosure (ZMod p))
      (Polynomial.map (Int.castRingHom (AlgebraicClosure (ZMod p))) C.g) 1))] :
    (E.twistCurve (1 : AlgebraicClosure (ZMod p))).toAffine.FunctionField →ₐ[AlgebraicClosure (ZMod p)]
      HyperellipticField (AlgebraicClosure (ZMod p))
        (Polynomial.map (Int.castRingHom (AlgebraicClosure (ZMod p))) C.g) 1 :=
  ϕ.pullbackAlgHom (AlgebraicClosure (ZMod p)) 1
    (hp.xDenK_ne_zero_of_algebra _) (hp.rDenK_ne_zero_of_algebra _)
    (ϕ.twistXRat_ne_C_of_xRat_ne_C one_ne_zero (hp.xRat_ne_C_of_algebra _))

private abbrev KummerTorsionWitness {p : ℕ} [Fact p.Prime] {E : EllipticModelℤ}
    {C : HyperellipticCurveData} (ϕ : OddMorphismData E C.g) (hp : ϕ.HasGoodReductionAt p)
    [Fact (Irreducible (twistCurvePoly (AlgebraicClosure (ZMod p))
      (Polynomial.map (Int.castRingHom (AlgebraicClosure (ZMod p))) C.g) 1))]
    [(E.twistCurve (1 : AlgebraicClosure (ZMod p))).IsElliptic]
    (ℓ : ℕ) :
    let k := AlgebraicClosure (ZMod p)
    let W₁ := (E.twistCurve (1 : k)).toAffine
    let F₁ := HyperellipticField k (Polynomial.map (Int.castRingHom k) C.g) 1
    W₁.FunctionFieldˣ → Divisor k W₁.FunctionField → W₁.Point → F₁ˣ → Prop :=
  fun f D T z ↦
    let k := AlgebraicClosure (ZMod p)
    let W₁ := (E.twistCurve (1 : k)).toAffine
    have _ : W₁.IsElliptic := ‹(E.twistCurve (1 : k)).IsElliptic›
    ℓ • D = Divisor.principal W₁.isFunctionField f ∧
    (W₁.pointEquivDegreeZeroDivisorClass T :
      (Place.orderSystem W₁.isFunctionField).ClassGroup) =
      (Place.orderSystem W₁.isFunctionField).divisorClass D ∧
    T ≠ 0 ∧ ℓ • T = 0 ∧
    pullbackOneAlgHom ϕ hp (f : W₁.FunctionField) = (z : _) ^ ℓ

private lemma natCast_ne_zero_algClosure_of_prime_ne {p ℓ : ℕ} [Fact p.Prime]
    (hℓ_prime : Nat.Prime ℓ) (hℓp : ℓ ≠ p) : (ℓ : AlgebraicClosure (ZMod p)) ≠ 0 := by
  have hp_char : (ℓ : ZMod p) ≠ 0 := by
    intro hz
    rw [ZMod.natCast_eq_zero_iff] at hz
    exact hℓp (((Nat.dvd_prime hℓ_prime).mp hz).resolve_left (Fact.out : Nat.Prime p).ne_one).symm
  exact mt (map_eq_zero (algebraMap (ZMod p) (AlgebraicClosure (ZMod p)))).mp hp_char

private theorem ramificationIdx_of_tower_eq_one
    {k W K Y : Type*} [Field k] [Field W] [Field K] [Field Y]
    [Algebra k K] [Algebra k Y] [Algebra W K] [Algebra K Y] [Algebra W Y]
    [IsScalarTower k K Y] [IsScalarTower W K Y]
    [FiniteDimensional K Y] (hYk_ff : IsFunctionField k Y)
    (hunram : ∀ Q : Place k Y, Place.ramificationIdx W Q = 1) :
    ∀ Q : Place k K, Place.ramificationIdx W Q = 1 := by
  have _ : Algebra.IsIntegral K Y := Algebra.IsIntegral.of_finite K Y
  intro Q
  obtain ⟨Q_Y, hQY⟩ := Place.restrict_surjective (k := k) (k' := k) (F := K) (F' := Y) hYk_ff Q
  have h1 := hunram Q_Y
  rw [Place.ramificationIdx_eq_one_iff_ramificationIdx_eq_one_and_restrict (k₁ := k) (F₁ := K)] at h1
  exact hQY ▸ h1.2

private theorem kummer_generator_abs
    {p ℓ : ℕ} [Fact p.Prime] (hℓ_prime : Nat.Prime ℓ) (hℓp : ℓ ≠ p)
    {E : EllipticModelℤ}
    [(E.twistCurve (1 : AlgebraicClosure (ZMod p))).IsElliptic]
    {W K : Type*} [Field W] [Field K]
    [Algebra (AlgebraicClosure (ZMod p)) W] [Algebra (AlgebraicClosure (ZMod p)) K]
    [Algebra W K] [IsScalarTower (AlgebraicClosure (ZMod p)) W K]
    [FiniteDimensional W K] [IsGalois W K]
    (hunram_K : ∀ Q : Place (AlgebraicClosure (ZMod p)) K, Place.ramificationIdx W Q = 1)
    (eW : (E.twistCurve (1 : AlgebraicClosure (ZMod p))).toAffine.FunctionField ≃ₐ[AlgebraicClosure (ZMod p)] W)
    (e_gal : Gal(K/W) ≃* Multiplicative (ZMod ℓ)) :
    let k := AlgebraicClosure (ZMod p)
    let W₁ := (E.twistCurve (1 : k)).toAffine
    have _ : W₁.IsElliptic := ‹(E.twistCurve (1 : k)).IsElliptic›
    ∃ (z : Kˣ) (f : W₁.FunctionFieldˣ) (D : Divisor k W₁.FunctionField) (T : W₁.Point),
      (z : K) ^ ℓ = algebraMap W K (eW (f : W₁.FunctionField)) ∧
      ℓ • D = Divisor.principal W₁.isFunctionField f ∧
      (W₁.pointEquivDegreeZeroDivisorClass T :
        (Place.orderSystem W₁.isFunctionField).ClassGroup) =
        (Place.orderSystem W₁.isFunctionField).divisorClass D ∧
      T ≠ 0 ∧ ℓ • T = 0 := by
  intro k W₁ _
  have _ : NeZero ℓ := ⟨hℓ_prime.ne_zero⟩
  have _ : Fact (Nat.Prime ℓ) := ⟨hℓ_prime⟩
  exact exists_kummer_generator_of_unramified_cyclic W₁ eW hℓ_prime
    (natCast_ne_zero_algClosure_of_prime_ne hℓ_prime hℓp) e_gal hunram_K

private theorem no_collapse_step1_kill_abs
    {p ℓ : ℕ} [Fact p.Prime] (hℓ_prime : Nat.Prime ℓ) (hℓp : ℓ ≠ p)
    {E : EllipticModelℤ} {C : HyperellipticCurveData}
    (ϕ : OddMorphismData E C.g) (hp : ϕ.HasGoodReductionAt p)
    [Fact (Irreducible (twistCurvePoly (AlgebraicClosure (ZMod p))
      (Polynomial.map (Int.castRingHom (AlgebraicClosure (ZMod p))) C.g) 1))]
    [(E.twistCurve (1 : AlgebraicClosure (ZMod p))).IsElliptic]
    {W K F : Type*} [Field W] [Field K] [Field F]
    [Algebra (AlgebraicClosure (ZMod p)) W] [Algebra (AlgebraicClosure (ZMod p)) K]
    [Algebra (AlgebraicClosure (ZMod p)) F] [Algebra W K]
    [IsScalarTower (AlgebraicClosure (ZMod p)) W K] [FiniteDimensional W K] [IsGalois W K]
    (hunram_K : ∀ Q : Place (AlgebraicClosure (ZMod p)) K, Place.ramificationIdx W Q = 1)
    (eW : (E.twistCurve (1 : AlgebraicClosure (ZMod p))).toAffine.FunctionField ≃ₐ[AlgebraicClosure (ZMod p)] W)
    (eF : HyperellipticField (AlgebraicClosure (ZMod p))
      (Polynomial.map (Int.castRingHom (AlgebraicClosure (ZMod p))) C.g) 1 ≃ₐ[AlgebraicClosure (ZMod p)] F)
    (iKF : K →ₐ[AlgebraicClosure (ZMod p)] F)
    (hcompat_WK : ∀ w, iKF (algebraMap W K (eW w)) = eF (pullbackOneAlgHom ϕ hp w))
    (e_gal : Gal(K/W) ≃* Multiplicative (ZMod ℓ))
    (h_kill_ℓ : ∀ f D T z, KummerTorsionWitness ϕ hp ℓ f D T z → False) : False := by
  let k := AlgebraicClosure (ZMod p)
  let W₁ := (E.twistCurve (1 : k)).toAffine
  let F₁ := HyperellipticField k (Polynomial.map (Int.castRingHom k) C.g) 1
  obtain ⟨z, f, D, T, hz_pow, hℓD, hTD, hT0, hℓT⟩ :=
    kummer_generator_abs hℓ_prime hℓp hunram_K eW e_gal
  let zF : F₁ˣ := Units.map (eF.symm.toAlgHom.toMonoidHom.comp iKF.toMonoidHom) z
  have hz_eq : pullbackOneAlgHom ϕ hp (f : W₁.FunctionField) = (zF : F₁) ^ ℓ := by
    apply eF.injective
    rw [← hcompat_WK (f : W₁.FunctionField), ← hz_pow, map_pow]
    change iKF (z : K) ^ ℓ = eF ((eF.symm (iKF (z : K))) ^ ℓ)
    rw [map_pow, eF.apply_symm_apply]
  exact h_kill_ℓ f D T zF ⟨hℓD, hTD, hT0, hℓT, hz_eq⟩

private theorem exists_prime_cyclic_quotient_subcover
    {W Y : Type*} [Field W] [Field Y] [Algebra W Y] [FiniteDimensional W Y] [IsGalois W Y]
    (hcomm : ∀ σ τ : Gal(Y/W), σ * τ = τ * σ)
    (M : IntermediateField W Y) (hM : M ≠ ⊥) :
    ∃ (ℓ : ℕ) (_ : Nat.Prime ℓ) (H₀ : Subgroup Gal(Y/W))
      (φ_gal : Gal(Y/W) →* Multiplicative (ZMod ℓ)) (K₀ : IntermediateField W Y),
      ℓ ∣ Module.finrank W Y ∧ Function.Surjective φ_gal ∧
      H₀ = φ_gal.ker ∧ K₀ = IntermediateField.fixedField H₀ ∧
      K₀ ≤ M ∧ IsGalois W K₀ ∧ FiniteDimensional W K₀ ∧
      Module.finrank W K₀ = ℓ ∧ Nonempty (Gal(K₀/W) ≃* Multiplicative (ZMod ℓ)) := by
  let H_int : Subgroup Gal(Y/W) := M.fixingSubgroup
  have hH_ne : H_int ≠ ⊤ := fun htop ↦ hM <| by
    rw [← IsGalois.fixedField_fixingSubgroup M]; change IntermediateField.fixedField H_int = ⊥
    rw [htop]; exact IsGalois.fixedField_top
  have hH_norm : H_int.Normal := ⟨fun n hn g ↦ by
    rw [mul_assoc, hcomm n g⁻¹]; simpa [mul_assoc] using hn⟩
  have hidx_gt : 1 < Nat.card (Gal(Y/W) ⧸ H_int) := by
    rw [← Subgroup.index_eq_card]
    have hpos := Nat.pos_of_ne_zero (Subgroup.index_ne_zero_of_finite (H := H_int))
    exact lt_of_le_of_ne hpos (Ne.symm (mt Subgroup.index_eq_one.mp hH_ne))
  obtain ⟨ℓ, hℓ_prime, hℓ_dvd_q⟩ := Nat.exists_prime_and_dvd hidx_gt.ne'
  have _ : NeZero ℓ := ⟨hℓ_prime.ne_zero⟩
  have _ : Fact (Nat.Prime ℓ) := ⟨hℓ_prime⟩
  have hℓ_dvd_fin : ℓ ∣ Module.finrank W Y := by
    rw [← Subgroup.index_eq_card] at hℓ_dvd_q
    have hd2 := Subgroup.index_dvd_card H_int
    rw [IsGalois.card_aut_eq_finrank] at hd2
    exact hℓ_dvd_q.trans hd2
  let _ : CommGroup Gal(Y/W) := { mul_comm := hcomm }
  obtain ⟨ψ, hψ_surj⟩ := exists_surjective_monoidHom_zmod_of_dvd_card hℓ_prime hℓ_dvd_q
  let φ_gal : Gal(Y/W) →* Multiplicative (ZMod ℓ) := ψ.comp (QuotientGroup.mk' H_int)
  have hφ_surj : Function.Surjective φ_gal := hψ_surj.comp (QuotientGroup.mk'_surjective H_int)
  let H₀ : Subgroup Gal(Y/W) := φ_gal.ker
  have hH_le : H_int ≤ H₀ := fun g hg ↦ by
    change ψ (QuotientGroup.mk' H_int g) = 1
    rw [QuotientGroup.mk'_apply, (QuotientGroup.eq_one_iff g).mpr hg, map_one]
  let K₀ : IntermediateField W Y := IntermediateField.fixedField H₀
  have hK₀_le : K₀ ≤ M :=
    (IntermediateField.fixedField_antitone hH_le).trans_eq (IsGalois.fixedField_fixingSubgroup M)
  have hH₀_norm : H₀.Normal := MonoidHom.normal_ker φ_gal
  let e_gal : Gal(K₀/W) ≃* Multiplicative (ZMod ℓ) :=
    (IsGalois.normalAutEquivQuotient H₀).symm.trans
      (QuotientGroup.quotientKerEquivOfSurjective φ_gal hφ_surj)
  have hrank_K₀ : Module.finrank W K₀ = ℓ := by
    rw [← IsGalois.card_aut_eq_finrank W K₀, Nat.card_congr e_gal.toEquiv,
      Nat.card_congr Multiplicative.toAdd, Nat.card_eq_fintype_card, ZMod.card]
  exact ⟨ℓ, hℓ_prime, H₀, φ_gal, K₀, hℓ_dvd_fin, hφ_surj, rfl, rfl, hK₀_le, inferInstance,
    inferInstance, hrank_K₀, ⟨e_gal⟩⟩

private theorem pullback_subcover_of_quotient
    {W F Y X : Type*} [Field W] [Field F] [Field Y] [Field X]
    [Algebra W F] [Algebra W Y] [Algebra W X] [Algebra F X] [Algebra Y X]
    [IsScalarTower W F X] [IsScalarTower W Y X] [FiniteDimensional W Y] [IsGalois W Y]
    (hgen : Algebra.adjoin F (Set.range (algebraMap Y X)) = ⊤)
    (hrank : Module.finrank F X = Module.finrank W Y)
    {ℓ : ℕ} (_hℓ_prime : Nat.Prime ℓ)
    (H₀ : Subgroup Gal(X/F)) (φ_X : Gal(X/F) →* Multiplicative (ZMod ℓ))
    (hφX_surj : Function.Surjective φ_X) (hH₀_eq : H₀ = φ_X.ker) :
    ∃ (K₁ : IntermediateField W Y), IsGalois W K₁ ∧ FiniteDimensional W K₁ ∧
      Nonempty (Gal(K₁/W) ≃* Multiplicative (ZMod ℓ)) ∧
      (∀ z : K₁, algebraMap Y X (z : Y) ∈ IntermediateField.fixedField H₀) := by
  let res : Gal(X/F) ≃* Gal(Y/W) := pullbackCompositumGaloisEquiv hgen hrank
  let H₁ : Subgroup Gal(Y/W) := Subgroup.map res.toMonoidHom H₀
  let φ₁_gal : Gal(Y/W) →* Multiplicative (ZMod ℓ) := φ_X.comp res.symm.toMonoidHom
  have hφ₁_surj : Function.Surjective φ₁_gal := hφX_surj.comp res.symm.surjective
  have hH₁_eq : H₁ = φ₁_gal.ker := by
    ext γ
    simp only [H₁, Subgroup.mem_map, φ₁_gal, MonoidHom.mem_ker, MonoidHom.comp_apply, hH₀_eq]
    exact ⟨by rintro ⟨σ, hσ, rfl⟩; simpa using hσ,
      fun hγ ↦ ⟨res.symm γ, hγ, res.apply_symm_apply γ⟩⟩
  have hH₁_norm : H₁.Normal := hH₁_eq ▸ MonoidHom.normal_ker φ₁_gal
  let K₁ : IntermediateField W Y := IntermediateField.fixedField H₁
  let e_quot₁ : Gal(Y/W) ⧸ H₁ ≃* Multiplicative (ZMod ℓ) :=
    (QuotientGroup.quotientMulEquivOfEq hH₁_eq).trans
      (QuotientGroup.quotientKerEquivOfSurjective φ₁_gal hφ₁_surj)
  refine ⟨K₁, inferInstance, inferInstance, ⟨(IsGalois.normalAutEquivQuotient H₁).symm.trans e_quot₁⟩,
    fun z ↦ ?_⟩
  rw [IntermediateField.mem_fixedField_iff]; intro σ hσ
  have hσz : (pullbackRestrictHom W F Y X σ) (z : Y) = (z : Y) :=
    (IntermediateField.mem_fixedField_iff _ _).mp z.2 (res.toMonoidHom σ) ⟨σ, hσ, rfl⟩
  rw [← algebraMap_pullbackRestrictHom (B := W) (C := F) σ (z : Y), hσz]

private theorem subgroup_quotient_prime_surj
    {G : Type*} [Group G] [Finite G] (hcomm : ∀ a b : G, a * b = b * a)
    {ℓ : ℕ} (hℓ_prime : Nat.Prime ℓ) (H : Subgroup G) (hidx : H.index = ℓ) :
    ∃ φ : G →* Multiplicative (ZMod ℓ), Function.Surjective φ ∧ H = φ.ker := by
  have _ : NeZero ℓ := ⟨hℓ_prime.ne_zero⟩
  have _ : Fact (Nat.Prime ℓ) := ⟨hℓ_prime⟩
  have hH_norm : H.Normal := ⟨fun n hn g ↦ by
    rw [mul_assoc, hcomm n g⁻¹]; simpa [mul_assoc] using hn⟩
  have hcard_q : Nat.card (G ⧸ H) = ℓ := (Subgroup.index_eq_card H).trans hidx
  let _ : CommGroup G := { mul_comm := hcomm }
  obtain ⟨ψ, hψ_surj⟩ := exists_surjective_monoidHom_zmod_of_dvd_card hℓ_prime (by rw [hcard_q])
  let φ : G →* Multiplicative (ZMod ℓ) := ψ.comp (QuotientGroup.mk' H)
  have hφ_surj : Function.Surjective φ := hψ_surj.comp (QuotientGroup.mk'_surjective H)
  refine ⟨φ, hφ_surj, ?_⟩
  ext σ
  simp only [φ, MonoidHom.mem_ker, MonoidHom.comp_apply, QuotientGroup.mk'_apply]
  refine ⟨fun hσ ↦ by rw [(QuotientGroup.eq_one_iff σ).mpr hσ, map_one], fun hσ ↦ ?_⟩
  let _ := Fintype.ofFinite (G ⧸ H)
  have hcard_eq : Fintype.card (G ⧸ H) = Fintype.card (Multiplicative (ZMod ℓ)) := by
    rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card, hcard_q,
      Nat.card_congr Multiplicative.toAdd, Nat.card_eq_fintype_card, ZMod.card]
  exact (QuotientGroup.eq_one_iff σ).mp
    (((Fintype.bijective_iff_surjective_and_card ψ).mpr ⟨hψ_surj, hcard_eq⟩).injective
      (hσ.trans (map_one ψ).symm))

private theorem finrank_sup_eq_of_inter_bot
    {k Ω : Type*} [Field k] [Field Ω] [Algebra k Ω]
    (W_k Y_k F_k : IntermediateField k Ω)
    [Algebra W_k Y_k] (hcompat_WY : ∀ w : W_k, (algebraMap W_k Y_k w : Ω) = (w : Ω))
    (hWk_le_Fk : W_k ≤ F_k) [FiniteDimensional W_k Y_k] [IsGalois W_k Y_k]
    (hinter : ∀ y : Y_k, (y : Ω) ∈ F_k → y ∈ (⊥ : IntermediateField W_k Y_k)) :
    let _ : Algebra F_k ↥(F_k ⊔ Y_k) := (Subalgebra.inclusion (le_sup_left : F_k ≤ F_k ⊔ Y_k)).toAlgebra
    Module.finrank F_k ↥(F_k ⊔ Y_k) = Module.finrank W_k Y_k := by
  intro _
  let _ : Algebra W_k F_k := (Subalgebra.inclusion hWk_le_Fk).toAlgebra
  let _ : Algebra W_k ↥(F_k ⊔ Y_k) := (Subalgebra.inclusion (hWk_le_Fk.trans le_sup_left)).toAlgebra
  let _ : Algebra Y_k ↥(F_k ⊔ Y_k) := (Subalgebra.inclusion (le_sup_right : Y_k ≤ F_k ⊔ Y_k)).toAlgebra
  have _ : IsScalarTower W_k F_k ↥(F_k ⊔ Y_k) := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have _ : IsScalarTower W_k Y_k ↥(F_k ⊔ Y_k) :=
    IsScalarTower.of_algebraMap_eq fun w ↦ Subtype.ext (hcompat_WY w).symm
  have hgen : Algebra.adjoin F_k (Set.range (algebraMap Y_k ↥(F_k ⊔ Y_k))) = ⊤ :=
    algebra_adjoin_eq_top_of_sup W_k Y_k F_k hcompat_WY hWk_le_Fk
  have _ : FiniteDimensional F_k ↥(F_k ⊔ Y_k) := pullbackCompositum_finiteDimensional (B := W_k) hgen
  have _ : IsGalois F_k ↥(F_k ⊔ Y_k) := pullbackCompositum_isGalois (B := W_k) hgen
  let res : Gal(↥(F_k ⊔ Y_k)/F_k) →* Gal(Y_k/W_k) :=
    pullbackRestrictHom (↥W_k) (↥F_k) (↥Y_k) (↥(F_k ⊔ Y_k))
  have hres_inj := pullbackRestrictHom_injective (↥W_k) (↥F_k) (↥Y_k) (↥(F_k ⊔ Y_k)) hgen
  let H : Subgroup Gal(Y_k/W_k) := res.range
  have hfix_bot : IntermediateField.fixedField H = ⊥ := eq_bot_iff.mpr fun y hy ↦ by
    have hbot : algebraMap Y_k ↥(F_k ⊔ Y_k) y ∈ (⊥ : IntermediateField F_k ↥(F_k ⊔ Y_k)) :=
      (IsGalois.mem_bot_iff_fixed _).mpr fun σ ↦ by
        rw [← algebraMap_pullbackRestrictHom (B := ↥W_k) (C := ↥F_k) σ y,
          (IntermediateField.mem_fixedField_iff _ _).mp hy _ ⟨σ, rfl⟩]
    obtain ⟨c, hc⟩ := IntermediateField.mem_bot.mp hbot
    exact hinter y ((congrArg (fun u : ↥(F_k ⊔ Y_k) ↦ (u : Ω)) hc).symm ▸ c.2)
  have hH_top : H = ⊤ := by
    rw [← IntermediateField.fixingSubgroup_fixedField H, hfix_bot, eq_top_iff]
    intro σ _; rw [IntermediateField.mem_fixingSubgroup_iff]
    intro y hy; obtain ⟨w, rfl⟩ := IntermediateField.mem_bot.mp hy; exact σ.commutes w
  rw [← IsGalois.card_aut_eq_finrank F_k ↥(F_k ⊔ Y_k),
    Nat.card_congr ((Equiv.ofInjective (⇑res) hres_inj).trans
      (Equiv.subtypeEquivRight fun γ ↦ show γ ∈ Set.range (⇑res) ↔ γ ∈ (H : Set Gal(Y_k/W_k)) from Iff.rfl)),
    hH_top, Subgroup.coe_top, Nat.card_congr (Equiv.Set.univ _), IsGalois.card_aut_eq_finrank W_k Y_k]

private theorem no_collapse_step1
    {p : ℕ} [Fact p.Prime] {E : EllipticModelℤ} {C : HyperellipticCurveData}
    (ϕ : OddMorphismData E C.g) (hp : ϕ.HasGoodReductionAt p)
    [Fact (Irreducible (twistCurvePoly (AlgebraicClosure (ZMod p))
      (Polynomial.map (Int.castRingHom (AlgebraicClosure (ZMod p))) C.g) 1))]
    [(E.twistCurve (1 : AlgebraicClosure (ZMod p))).IsElliptic]
    {Ω : Type*} [Field Ω] [Algebra (AlgebraicClosure (ZMod p)) Ω]
    (W_k Y_k F_k : IntermediateField (AlgebraicClosure (ZMod p)) Ω)
    [Algebra W_k Y_k] [IsScalarTower (AlgebraicClosure (ZMod p)) W_k Y_k]
    (hcompat_WY : ∀ w : W_k, (algebraMap W_k Y_k w : Ω) = (w : Ω))
    (hWk_le_Fk : W_k ≤ F_k) [FiniteDimensional W_k Y_k] [IsGalois W_k Y_k]
    (hcomm : ∀ σ τ : Gal(Y_k/W_k), σ * τ = τ * σ)
    (hunram : ∀ Q : Place (AlgebraicClosure (ZMod p)) Y_k, Place.ramificationIdx W_k Q = 1)
    (eW : (E.twistCurve (1 : AlgebraicClosure (ZMod p))).toAffine.FunctionField ≃ₐ[AlgebraicClosure (ZMod p)] W_k)
    (eF : HyperellipticField (AlgebraicClosure (ZMod p))
      (Polynomial.map (Int.castRingHom (AlgebraicClosure (ZMod p))) C.g) 1 ≃ₐ[AlgebraicClosure (ZMod p)] F_k)
    (hcompat : ∀ w, (eW w : Ω) = (eF (pullbackOneAlgHom ϕ hp w) : Ω))
    (h_kill : ∀ (ℓ : ℕ), Nat.Prime ℓ → ℓ ∣ Module.finrank W_k Y_k →
      ∀ f D T z, KummerTorsionWitness ϕ hp ℓ f D T z → False)
    (hp_disjoint : ∀ K₀ : IntermediateField W_k Y_k,
      Module.finrank W_k K₀ = p → ¬ (∀ x : K₀, ((x : Y_k) : Ω) ∈ F_k)) :
    let _ : Algebra F_k ↥(F_k ⊔ Y_k) := (Subalgebra.inclusion (le_sup_left : F_k ≤ F_k ⊔ Y_k)).toAlgebra
    Module.finrank F_k ↥(F_k ⊔ Y_k) = Module.finrank W_k Y_k := by
  intro _
  let k := AlgebraicClosure (ZMod p)
  let W₁ := (E.twistCurve (1 : k)).toAffine
  have hWk_ff : IsFunctionField k W_k := isFunctionField_of_algEquiv eW W₁.isFunctionField
  have hYk_ff : IsFunctionField k Y_k := hWk_ff.finite_extension
  let K_int : IntermediateField W_k Y_k :=
    { carrier := { y : Y_k | (y : Ω) ∈ F_k }
      zero_mem' := F_k.zero_mem, one_mem' := F_k.one_mem
      add_mem' := fun hx hy ↦ F_k.add_mem hx hy, mul_mem' := fun hx hy ↦ F_k.mul_mem hx hy
      inv_mem' := fun _ hx ↦ F_k.inv_mem hx
      algebraMap_mem' := fun w ↦ by
        change (algebraMap W_k Y_k w : Ω) ∈ F_k; rw [hcompat_WY w]; exact hWk_le_Fk w.2 }
  have hK_int_bot : K_int = ⊥ := by
    by_contra hne
    obtain ⟨ℓ, hℓ_prime, H₀, φ_gal, K₀, hℓ_dvd_fin, _, _, _, hK₀_le, _, _, hrank_K₀, ⟨e_gal⟩⟩ :=
      exists_prime_cyclic_quotient_subcover hcomm K_int hne
    have hK₀_in_Fk : ∀ x : K₀, ((x : Y_k) : Ω) ∈ F_k := fun x ↦ hK₀_le x.2
    by_cases hℓp : ℓ = p
    · exact hp_disjoint K₀ (hℓp ▸ hrank_K₀) hK₀_in_Fk
    · have _ : IsScalarTower k W_k K₀ := IsScalarTower.of_algebraMap_eq fun c ↦
        Subtype.ext (IsScalarTower.algebraMap_apply k W_k Y_k c)
      have hunram_K₀ : ∀ Q : Place k K₀, Place.ramificationIdx W_k Q = 1 := by
        have _ : IsScalarTower k K₀ Y_k := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
        have _ : FiniteDimensional K₀ Y_k := Module.Finite.of_restrictScalars_finite W_k K₀ Y_k
        exact ramificationIdx_of_tower_eq_one hYk_ff hunram
      let iKF : K₀ →ₐ[k] F_k :=
        { toFun := fun x ↦ ⟨((x : Y_k) : Ω), hK₀_in_Fk x⟩
          map_one' := rfl, map_mul' := fun _ _ ↦ rfl, map_add' := fun _ _ ↦ rfl
          map_zero' := rfl, commutes' := fun _ ↦ Subtype.ext rfl }
      exact no_collapse_step1_kill_abs hℓ_prime hℓp ϕ hp hunram_K₀ eW eF iKF
        (fun w ↦ Subtype.ext <| (hcompat_WY (eW w)).trans (hcompat w))
        e_gal (h_kill ℓ hℓ_prime hℓ_dvd_fin)
  exact finrank_sup_eq_of_inter_bot W_k Y_k F_k hcompat_WY hWk_le_Fk fun y hy ↦ by
    rwa [← hK_int_bot]

private theorem exists_kummer_in_pullback_subcover
    {p ℓ : ℕ} [Fact p.Prime] (hℓ_prime : Nat.Prime ℓ) (hℓp : ℓ ≠ p)
    {E : EllipticModelℤ} {C : HyperellipticCurveData}
    (ϕ : OddMorphismData E C.g) (hp : ϕ.HasGoodReductionAt p)
    [Fact (Irreducible (twistCurvePoly (AlgebraicClosure (ZMod p))
      (Polynomial.map (Int.castRingHom (AlgebraicClosure (ZMod p))) C.g) 1))]
    [(E.twistCurve (1 : AlgebraicClosure (ZMod p))).IsElliptic]
    {Ω : Type*} [Field Ω] [Algebra (AlgebraicClosure (ZMod p)) Ω]
    (W_k Y_k F_k : IntermediateField (AlgebraicClosure (ZMod p)) Ω)
    [Algebra W_k Y_k] [IsScalarTower (AlgebraicClosure (ZMod p)) W_k Y_k]
    (hcompat_WY : ∀ w : W_k, (algebraMap W_k Y_k w : Ω) = (w : Ω))
    (_hW_le_Fk : W_k ≤ F_k) [FiniteDimensional W_k Y_k] [IsGalois W_k Y_k]
    (hYk_ff : IsFunctionField (AlgebraicClosure (ZMod p)) Y_k)
    (hunram : ∀ Q : Place (AlgebraicClosure (ZMod p)) Y_k, Place.ramificationIdx W_k Q = 1)
    (eW : (E.twistCurve (1 : AlgebraicClosure (ZMod p))).toAffine.FunctionField ≃ₐ[AlgebraicClosure (ZMod p)] W_k)
    (eF : HyperellipticField (AlgebraicClosure (ZMod p))
      (Polynomial.map (Int.castRingHom (AlgebraicClosure (ZMod p))) C.g) 1 ≃ₐ[AlgebraicClosure (ZMod p)] F_k)
    (hcompat : ∀ w, (eW w : Ω) = (eF (pullbackOneAlgHom ϕ hp w) : Ω))
    [Algebra W_k F_k] [Algebra W_k ↥(F_k ⊔ Y_k)] [Algebra F_k ↥(F_k ⊔ Y_k)] [Algebra Y_k ↥(F_k ⊔ Y_k)]
    [IsScalarTower W_k F_k ↥(F_k ⊔ Y_k)] [IsScalarTower W_k Y_k ↥(F_k ⊔ Y_k)]
    (hcompat_YX : ∀ y : Y_k, (algebraMap Y_k ↥(F_k ⊔ Y_k) y : Ω) = (y : Ω))
    (hgen : Algebra.adjoin F_k (Set.range (algebraMap Y_k ↥(F_k ⊔ Y_k))) = ⊤)
    (hrank : Module.finrank F_k ↥(F_k ⊔ Y_k) = Module.finrank W_k Y_k)
    (H₀ : Subgroup Gal(↥(F_k ⊔ Y_k)/F_k))
    (φ_X : Gal(↥(F_k ⊔ Y_k)/F_k) →* Multiplicative (ZMod ℓ))
    (hφX_surj : Function.Surjective φ_X) (hH₀_eq : H₀ = φ_X.ker) :
    let k := AlgebraicClosure (ZMod p)
    let W₁ := (E.twistCurve (1 : k)).toAffine
    have _ : W₁.IsElliptic := ‹(E.twistCurve (1 : k)).IsElliptic›
    ∃ (z : ↥(F_k ⊔ Y_k)) (f : W₁.FunctionFieldˣ) (D : Divisor k W₁.FunctionField) (T : W₁.Point),
      z ∈ IntermediateField.fixedField H₀ ∧
      (z : Ω) ^ ℓ = (eF (pullbackOneAlgHom ϕ hp (f : W₁.FunctionField)) : Ω) ∧
      ℓ • D = Divisor.principal W₁.isFunctionField f ∧
      (W₁.pointEquivDegreeZeroDivisorClass T :
        (Place.orderSystem W₁.isFunctionField).ClassGroup) =
        (Place.orderSystem W₁.isFunctionField).divisorClass D ∧
      T ≠ 0 ∧ ℓ • T = 0 := by
  intro k W₁ _
  obtain ⟨K₁, _, _, ⟨e_gal₁⟩, hK₁_in_fix⟩ :=
    pullback_subcover_of_quotient hgen hrank hℓ_prime H₀ φ_X hφX_surj hH₀_eq
  have _ : IsScalarTower k W_k K₁ := IsScalarTower.of_algebraMap_eq fun c ↦
    Subtype.ext (IsScalarTower.algebraMap_apply k W_k Y_k c)
  have hunram_K₁ : ∀ Q : Place k K₁, Place.ramificationIdx W_k Q = 1 := by
    have _ : IsScalarTower k K₁ Y_k := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
    have _ : FiniteDimensional K₁ Y_k := Module.Finite.of_restrictScalars_finite W_k K₁ Y_k
    exact ramificationIdx_of_tower_eq_one hYk_ff hunram
  obtain ⟨z₁, f₁, D₁, T₁, hz₁_pow, hℓD₁, hTD₁, hT₁0, hℓT₁⟩ :=
    kummer_generator_abs hℓ_prime hℓp hunram_K₁ eW e_gal₁
  have hz₁_pow_eq : (algebraMap Y_k ↥(F_k ⊔ Y_k) (z₁ : K₁).1 : Ω) ^ ℓ =
      (eF (pullbackOneAlgHom ϕ hp (f₁ : W₁.FunctionField)) : Ω) := by
    rw [hcompat_YX]
    calc ((((z₁ : K₁) : Y_k) : Ω)) ^ ℓ
        = (((z₁ : K₁).1 ^ ℓ : Y_k) : Ω) := (Y_k.coe_pow _ _).symm
      _ = (algebraMap W_k Y_k (eW (f₁ : W₁.FunctionField)) : Ω) := by
          have hz₁' : (z₁ : K₁).1 ^ ℓ = algebraMap W_k Y_k (eW (f₁ : W₁.FunctionField)) :=
            congrArg K₁.val hz₁_pow
          rw [hz₁']
      _ = (eW (f₁ : W₁.FunctionField) : Ω) := hcompat_WY _
      _ = (eF (pullbackOneAlgHom ϕ hp (f₁ : W₁.FunctionField)) : Ω) := hcompat _
  exact ⟨algebraMap Y_k ↥(F_k ⊔ Y_k) (z₁ : K₁).1, f₁, D₁, T₁, hK₁_in_fix (z₁ : K₁),
    hz₁_pow_eq, hℓD₁, hTD₁, hT₁0, hℓT₁⟩

private theorem finrank_sup_of_inter_le_bot
    {k Ω : Type*} [Field k] [Field Ω] [Algebra k Ω]
    (F_k X₁_k X₂_k : IntermediateField k Ω)
    (h₁ : F_k ≤ X₁_k) (h₂ : F_k ≤ X₂_k)
    (hinf : ∀ x : Ω, x ∈ X₁_k → x ∈ X₂_k → x ∈ F_k)
    [Algebra F_k ↥X₁_k] (hcompat₁ : ∀ c : F_k, (algebraMap F_k ↥X₁_k c : Ω) = (c : Ω))
    [Algebra F_k ↥X₂_k] (hcompat₂ : ∀ c : F_k, (algebraMap F_k ↥X₂_k c : Ω) = (c : Ω))
    [FiniteDimensional F_k ↥X₁_k] [IsGalois F_k ↥X₁_k] :
    let _ : Algebra F_k ↥(X₁_k ⊔ X₂_k) :=
      (Subalgebra.inclusion (h₁.trans le_sup_left : F_k ≤ X₁_k ⊔ X₂_k)).toAlgebra
    Module.finrank F_k ↥(X₁_k ⊔ X₂_k) =
      Module.finrank F_k ↥X₁_k * Module.finrank F_k ↥X₂_k := by
  intro _
  have _ : IsScalarTower k F_k ↥X₁_k := IsScalarTower.of_algebraMap_eq fun c ↦
    Subtype.ext (by rw [hcompat₁]; rfl)
  have hrank_right :
      let _ : Algebra X₂_k ↥(X₂_k ⊔ X₁_k) := (Subalgebra.inclusion (le_sup_left : X₂_k ≤ X₂_k ⊔ X₁_k)).toAlgebra
      Module.finrank X₂_k ↥(X₂_k ⊔ X₁_k) = Module.finrank F_k ↥X₁_k :=
    finrank_sup_eq_of_inter_bot F_k X₁_k X₂_k hcompat₁ h₂ fun y hy ↦
      IntermediateField.mem_bot.mpr ⟨⟨(y : Ω), hinf (y : Ω) y.2 hy⟩, Subtype.ext (hcompat₁ _)⟩
  let _ : Algebra X₂_k ↥(X₂_k ⊔ X₁_k) := (Subalgebra.inclusion (le_sup_left : X₂_k ≤ X₂_k ⊔ X₁_k)).toAlgebra
  let _ : Algebra F_k ↥(X₂_k ⊔ X₁_k) :=
    (Subalgebra.inclusion (h₂.trans le_sup_left : F_k ≤ X₂_k ⊔ X₁_k)).toAlgebra
  have _ : IsScalarTower F_k X₂_k ↥(X₂_k ⊔ X₁_k) := IsScalarTower.of_algebraMap_eq fun c ↦
    Subtype.ext (by change (c : Ω) = (algebraMap F_k ↥X₂_k c : Ω); exact (hcompat₂ c).symm)
  have _ : Module.Free F_k ↥X₂_k := Module.Free.of_divisionRing F_k ↥X₂_k
  have _ : Module.Free X₂_k ↥(X₂_k ⊔ X₁_k) := Module.Free.of_divisionRing X₂_k ↥(X₂_k ⊔ X₁_k)
  have _ : Module.Finite X₂_k ↥(X₂_k ⊔ X₁_k) :=
    Module.finite_of_finrank_pos (hrank_right.symm ▸ Module.finrank_pos)
  let e_comm : ↥(X₂_k ⊔ X₁_k) ≃ₗ[F_k] ↥(X₁_k ⊔ X₂_k) :=
    { toFun := fun x ↦ ⟨x.1, sup_comm X₂_k X₁_k ▸ x.2⟩
      invFun := fun x ↦ ⟨x.1, (sup_comm X₂_k X₁_k).symm ▸ x.2⟩
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl
      map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  rw [← e_comm.finrank_eq, ← Module.finrank_mul_finrank F_k ↥X₂_k ↥(X₂_k ⊔ X₁_k),
    hrank_right, mul_comm]

private theorem no_collapse_step2_ell_contra
    {H : HypothesesH0ToH2} {p ℓ : ℕ} [Fact p.Prime] (hp₀ : H.P₀ ≤ p) (hℓ_prime : Nat.Prime ℓ)
    [Fact (Irreducible (twistCurvePoly (AlgebraicClosure (ZMod p))
      (Polynomial.map (Int.castRingHom (AlgebraicClosure (ZMod p))) H.C.g) 1))]
    [(H.E.twistCurve (1 : AlgebraicClosure (ZMod p))).IsElliptic]
    {F_k M₀ : Type*} [Field F_k] [Field M₀]
    [Algebra (AlgebraicClosure (ZMod p)) F_k] [Algebra (AlgebraicClosure (ZMod p)) M₀]
    [Algebra F_k M₀]
    [FiniteDimensional F_k M₀] [IsGalois F_k M₀]
    (hrank_M₀ : Module.finrank F_k M₀ = ℓ)
    (eF : HyperellipticField (AlgebraicClosure (ZMod p))
      (Polynomial.map (Int.castRingHom (AlgebraicClosure (ZMod p))) H.C.g) 1 ≃ₐ[AlgebraicClosure (ZMod p)] F_k)
    (hp₁ : H.ϕ₁.HasGoodReductionAt p := H.good₁ p hp₀ Fact.out)
    (hp₂ : H.ϕ₂.HasGoodReductionAt p := H.good₂ p hp₀ Fact.out)
    (hcop₁ : ¬ ℓ ∣ H.c_ker)
    (h_kill₁ : ∀ f D T z, KummerTorsionWitness H.ϕ₁ hp₁ ℓ f D T z → False)
    (h_kill₂ : ∀ f D T z, KummerTorsionWitness H.ϕ₂ hp₂ ℓ f D T z → False)
    (z₁M z₂M : M₀)
    (f₁ f₂ : (H.E.twistCurve (1 : AlgebraicClosure (ZMod p))).toAffine.FunctionFieldˣ)
    (D₁ D₂ : Divisor (AlgebraicClosure (ZMod p)) (H.E.twistCurve (1 : AlgebraicClosure (ZMod p))).toAffine.FunctionField)
    (T₁ T₂ : (H.E.twistCurve (1 : AlgebraicClosure (ZMod p))).toAffine.Point)
    (hz₁_pow : z₁M ^ ℓ = algebraMap F_k M₀ (eF (pullbackOneAlgHom H.ϕ₁ hp₁ (f₁ : _))))
    (hz₂_pow : z₂M ^ ℓ = algebraMap F_k M₀ (eF (pullbackOneAlgHom H.ϕ₂ hp₂ (f₂ : _))))
    (hℓD₁ : ℓ • D₁ = Divisor.principal (H.E.twistCurve (1 : AlgebraicClosure (ZMod p))).toAffine.isFunctionField f₁)
    (hℓD₂ : ℓ • D₂ = Divisor.principal (H.E.twistCurve (1 : AlgebraicClosure (ZMod p))).toAffine.isFunctionField f₂)
    (hTD₁ : ((H.E.twistCurve (1 : AlgebraicClosure (ZMod p))).toAffine.pointEquivDegreeZeroDivisorClass T₁ :
      (Place.orderSystem (H.E.twistCurve (1 : AlgebraicClosure (ZMod p))).toAffine.isFunctionField).ClassGroup) =
      (Place.orderSystem (H.E.twistCurve (1 : AlgebraicClosure (ZMod p))).toAffine.isFunctionField).divisorClass D₁)
    (hTD₂ : ((H.E.twistCurve (1 : AlgebraicClosure (ZMod p))).toAffine.pointEquivDegreeZeroDivisorClass T₂ :
      (Place.orderSystem (H.E.twistCurve (1 : AlgebraicClosure (ZMod p))).toAffine.isFunctionField).ClassGroup) =
      (Place.orderSystem (H.E.twistCurve (1 : AlgebraicClosure (ZMod p))).toAffine.isFunctionField).divisorClass D₂)
    (hT₁0 : T₁ ≠ 0) (hT₂0 : T₂ ≠ 0) (hℓT₁ : ℓ • T₁ = 0) (hℓT₂ : ℓ • T₂ = 0) : False := by
  let k := AlgebraicClosure (ZMod p)
  let W₁ := (H.E.twistCurve (1 : k)).toAffine
  have _ : W₁.IsElliptic := ‹(H.E.twistCurve (1 : k)).IsElliptic›
  let F₁ := HyperellipticField k (Polynomial.map (Int.castRingHom k) H.C.g) 1
  have _ : NeZero ℓ := ⟨hℓ_prime.ne_zero⟩
  have _ : Fact (Nat.Prime ℓ) := ⟨hℓ_prime⟩
  have hker_dvd := H.ker_u_card_dvd p hp₀ Fact.out
  have hfin_ker := H.ker_u_finite p hp₀ Fact.out
  have hcard_galM₀ : Nat.card Gal(M₀/F_k) = ℓ := (IsGalois.card_aut_eq_finrank F_k M₀).trans hrank_M₀
  have hntriv : Nontrivial Gal(M₀/F_k) :=
    Finite.one_lt_card_iff_nontrivial.mp (by rw [hcard_galM₀]; exact hℓ_prime.one_lt)
  obtain ⟨σ, hσ_ne⟩ := exists_ne (1 : Gal(M₀/F_k))
  have hzpowers_top : Subgroup.zpowers σ = ⊤ := by
    have hord := ((Nat.dvd_prime hℓ_prime).mp (hcard_galM₀ ▸ orderOf_dvd_natCard σ)).resolve_left
      (by simpa [orderOf_eq_one_iff] using hσ_ne)
    exact Subgroup.eq_top_of_le_card _ (by rw [Nat.card_zpowers, hcard_galM₀, hord])
  have hz_bot : ∀ w : M₀, σ w = w → w ∈ (⊥ : IntermediateField F_k M₀) := fun w hw ↦
    (IsGalois.mem_bot_iff_fixed _).mpr fun τ ↦ by
      obtain ⟨n, rfl⟩ := Subgroup.mem_zpowers_iff.mp (hzpowers_top ▸ Subgroup.mem_top τ)
      have hnat : ∀ (g : Gal(M₀/F_k)), g w = w → ∀ m : ℕ, (g ^ m) w = w := fun g hg m ↦ by
        induction m with | zero => rfl | succ m ih => rw [pow_succ, AlgEquiv.mul_apply, hg, ih]
      cases n with
      | ofNat m => exact hnat σ hw m
      | negSucc m =>
        change (σ ^ (-((m + 1 : ℕ) : ℤ))) w = w
        rw [zpow_neg, zpow_natCast, ← inv_pow]
        exact hnat σ⁻¹ (by conv_lhs => rw [← hw]; exact σ.symm_apply_apply w) (m + 1)
  have hextract : ∀ (ϕ : OddMorphismData H.E H.C.g) (hp : ϕ.HasGoodReductionAt p)
      (h_kill : ∀ f D T z, KummerTorsionWitness ϕ hp ℓ f D T z → False)
      (zM : M₀) (f : W₁.FunctionFieldˣ) (D : Divisor k W₁.FunctionField) (T : W₁.Point)
      (hz : zM ^ ℓ = algebraMap F_k M₀ (eF (pullbackOneAlgHom ϕ hp (f : W₁.FunctionField))))
      (hℓD : ℓ • D = Divisor.principal W₁.isFunctionField f)
      (hTD : (W₁.pointEquivDegreeZeroDivisorClass T :
        (Place.orderSystem W₁.isFunctionField).ClassGroup) =
        (Place.orderSystem W₁.isFunctionField).divisorClass D)
      (hT0 : T ≠ 0) (hℓT : ℓ • T = 0),
      zM ≠ 0 ∧ ∃ ζ : kˣ, ζ ^ ℓ = 1 ∧ ζ ≠ 1 ∧ σ zM = algebraMap k M₀ (ζ : k) * zM := by
    intro ϕ hp h_kill zM f D T hz hℓD hTD hT0 hℓT
    have hzM_ne : zM ≠ 0 := fun h0 ↦ f.ne_zero <|
      (pullbackOneAlgHom ϕ hp).injective <| eF.injective <| (algebraMap F_k M₀).injective <| by
        simp [← hz, h0, hℓ_prime.ne_zero]
    have hz_not_Fk : zM ∉ (⊥ : IntermediateField F_k M₀) := fun hbot ↦ by
      obtain ⟨c, hc⟩ := IntermediateField.mem_bot.mp hbot
      have hce : (eF.symm c : F₁) ^ ℓ = pullbackOneAlgHom ϕ hp (f : W₁.FunctionField) :=
        eF.injective <| (algebraMap F_k M₀).injective <| by
          rw [map_pow, map_pow, AlgEquiv.apply_symm_apply, hc, hz]
      have hc0 : eF.symm c ≠ 0 := fun h0 ↦ f.ne_zero <|
        (pullbackOneAlgHom ϕ hp).injective <| by simp [← hce, h0, hℓ_prime.ne_zero]
      exact h_kill f D T (Units.mk0 _ hc0) ⟨hℓD, hTD, hT0, hℓT, hce.symm⟩
    have hσ_pow : (σ zM / zM) ^ ℓ = 1 := by
      rw [div_pow, ← map_pow, hz, AlgEquiv.commutes, ← hz, div_self (pow_ne_zero ℓ hzM_ne)]
    obtain ⟨r, hr⟩ := mem_range_algebraMap_of_isIntegral_of_isAlgClosed (k := k) (k₀ := k)
      (⟨Polynomial.X ^ ℓ - 1, Polynomial.monic_X_pow_sub_C _ hℓ_prime.ne_zero, by
        rw [Polynomial.eval₂_sub, Polynomial.eval₂_X_pow, Polynomial.eval₂_one, hσ_pow, sub_self]⟩ :
        IsIntegral k (σ zM / zM))
    have hr_pow : r ^ ℓ = 1 := (algebraMap k M₀).injective (by rw [map_pow, map_one, hr, hσ_pow])
    have hr0 : r ≠ 0 := fun h0 ↦ zero_ne_one (by rw [h0, zero_pow hℓ_prime.ne_zero] at hr_pow; exact hr_pow)
    let ζ := Units.mk0 r hr0
    have hζ_ne : ζ ≠ 1 := fun h1 ↦ hz_not_Fk <| hz_bot zM <| by
      have h := hr; rw [show r = (ζ : k) from rfl, h1, Units.val_one, map_one] at h
      exact ((div_eq_iff hzM_ne).mp h.symm).trans (one_mul _)
    exact ⟨hzM_ne, ζ, Units.ext hr_pow, hζ_ne, by
      rw [show (ζ : k) = r from rfl, hr, div_mul_cancel₀ _ hzM_ne]⟩
  obtain ⟨hz₁M_ne, ζ₁, hζ₁_pow, hζ₁_ne, hσ_z₁⟩ :=
    hextract H.ϕ₁ hp₁ h_kill₁ z₁M f₁ D₁ T₁ hz₁_pow hℓD₁ hTD₁ hT₁0 hℓT₁
  obtain ⟨hz₂M_ne, ζ₂, hζ₂_pow, _, hσ_z₂⟩ :=
    hextract H.ϕ₂ hp₂ h_kill₂ z₂M f₂ D₂ T₂ hz₂_pow hℓD₂ hTD₂ hT₂0 hℓT₂
  have hprim₁ : IsPrimitiveRoot (ζ₁ : k) ℓ :=
    IsPrimitiveRoot.iff_orderOf.mpr <| orderOf_eq_prime
      (by rw [← Units.val_pow_eq_pow_val, hζ₁_pow, Units.val_one])
      (mt (fun h : (ζ₁ : k) = 1 ↦ Units.ext h) hζ₁_ne)
  obtain ⟨a, _, ha_eq⟩ := hprim₁.eq_pow_of_pow_eq_one
    (by rw [← Units.val_pow_eq_pow_val, hζ₂_pow, Units.val_one])
  let w₀ : M₀ := z₁M ^ a * z₂M⁻¹
  have hσ_w₀ : σ w₀ = w₀ := by
    calc σ w₀ = (σ z₁M) ^ a * (σ z₂M)⁻¹ := by simp [w₀]
      _ = (algebraMap k M₀ (ζ₁ : k) * z₁M) ^ a * (algebraMap k M₀ (ζ₂ : k) * z₂M)⁻¹ := by
            rw [hσ_z₁, hσ_z₂]
      _ = (algebraMap k M₀ (ζ₂ : k) * (algebraMap k M₀ (ζ₂ : k))⁻¹) * (z₁M ^ a * z₂M⁻¹) := by
            rw [mul_pow, ← map_pow, ha_eq, mul_inv]; ring
      _ = w₀ := by rw [mul_inv_cancel₀ ((map_ne_zero (algebraMap k M₀)).mpr ζ₂.ne_zero), one_mul]
  obtain ⟨c₀, hc₀⟩ := IntermediateField.mem_bot.mp (hz_bot w₀ hσ_w₀)
  have hc₀_ne : c₀ ≠ 0 := fun h0 ↦
    (mul_ne_zero (pow_ne_zero a hz₁M_ne) (inv_ne_zero hz₂M_ne))
      (by dsimp only [w₀] at hc₀; rw [← hc₀, h0, map_zero])
  let z₀ : F₁ˣ := Units.map eF.symm.toMonoidHom (Units.mk0 c₀ hc₀_ne)
  have hz₀_pow : pullbackOneAlgHom H.ϕ₁ hp₁ (f₁ : W₁.FunctionField) ^ a *
      (pullbackOneAlgHom H.ϕ₂ hp₂ (f₂ : W₁.FunctionField))⁻¹ = (z₀ : F₁) ^ ℓ := by
    apply eF.injective; apply (algebraMap F_k M₀).injective
    calc algebraMap F_k M₀ (eF (pullbackOneAlgHom H.ϕ₁ hp₁ (f₁ : W₁.FunctionField) ^ a *
          (pullbackOneAlgHom H.ϕ₂ hp₂ (f₂ : W₁.FunctionField))⁻¹))
        = (algebraMap F_k M₀ (eF (pullbackOneAlgHom H.ϕ₁ hp₁ (f₁ : W₁.FunctionField)))) ^ a *
            (algebraMap F_k M₀ (eF (pullbackOneAlgHom H.ϕ₂ hp₂ (f₂ : W₁.FunctionField))))⁻¹ := by
              simp [map_mul, map_pow, map_inv₀]
      _ = (z₁M ^ a * z₂M⁻¹) ^ ℓ := by
            rw [← hz₁_pow, ← hz₂_pow, ← pow_mul, mul_comm ℓ a, pow_mul, ← inv_pow, ← mul_pow]
      _ = algebraMap F_k M₀ (eF ((z₀ : F₁) ^ ℓ)) := by
            dsimp only [w₀] at hc₀; rw [← hc₀]; simp [z₀, map_pow]
  have hmem : ((a • T₁, -T₂) : W₁.Point × W₁.Point) ∈ (goodPrimeUSum hp₁ hp₂).ker :=
    goodPrimeUSum_apply_eq_zero_of_mul_principal hp₁ hp₂ ℓ hℓ_prime.ne_zero a
      f₁ f₂ D₁ D₂ T₁ T₂ z₀ hℓD₁ hℓD₂ hTD₁ hTD₂ hz₀_pow
  have hord_ker : addOrderOf (⟨(a • T₁, -T₂), hmem⟩ : (goodPrimeUSum hp₁ hp₂).ker) = ℓ := by
    rw [← AddSubgroup.addOrderOf_coe]
    exact addOrderOf_eq_prime (by ext <;> simp [smul_comm ℓ a T₁, hℓT₁, hℓT₂])
      (fun h0 ↦ hT₂0 (neg_eq_zero.mp (congrArg Prod.snd h0)))
  exact hcop₁ ((hord_ker ▸ addOrderOf_dvd_natCard _).trans hker_dvd)

private theorem kill_of_coprime_c_ker_left
    (H : HypothesesH0ToH2) {p : ℕ} [Fact p.Prime] (hp₀ : H.P₀ ≤ p)
    [Fact (Irreducible (twistCurvePoly (AlgebraicClosure (ZMod p))
      (Polynomial.map (Int.castRingHom (AlgebraicClosure (ZMod p))) H.C.g) 1))]
    [(H.E.twistCurve (1 : AlgebraicClosure (ZMod p))).IsElliptic]
    {m : ℕ} (hcop : Nat.Coprime m H.c_ker)
    (hp₁ : H.ϕ₁.HasGoodReductionAt p := H.good₁ p hp₀ Fact.out)
    (hp₂ : H.ϕ₂.HasGoodReductionAt p := H.good₂ p hp₀ Fact.out) :
    ∀ (ℓ : ℕ), Nat.Prime ℓ → ℓ ∣ m →
      ∀ f D T z, KummerTorsionWitness H.ϕ₁ hp₁ ℓ f D T z → False := by
  intro ℓ hℓ_prime hℓ_dvd f D T z ⟨hℓD, hTD, hT0, hℓT, hz⟩
  let k := AlgebraicClosure (ZMod p)
  let W₁ := (H.E.twistCurve (1 : k)).toAffine
  have _ : W₁.IsElliptic := ‹(H.E.twistCurve (1 : k)).IsElliptic›
  have _ : Fact (Nat.Prime ℓ) := ⟨hℓ_prime⟩
  have hfin_ker := H.ker_u_finite p hp₀ Fact.out
  have hmem : ((T, (0 : W₁.Point)) : W₁.Point × W₁.Point) ∈ (goodPrimeUSum hp₁ hp₂).ker := by
    change goodPrimeUSum hp₁ hp₂ (T, 0) = 0
    simpa using goodPrimeUSum_apply_eq_zero_of_mul_principal hp₁ hp₂ ℓ hℓ_prime.ne_zero 1
      f 1 D 0 T 0 z hℓD (by simp) hTD (by simp) (by simpa using hz)
  have hord_ker : addOrderOf (⟨(T, 0), hmem⟩ : (goodPrimeUSum hp₁ hp₂).ker) = ℓ := by
    rw [← AddSubgroup.addOrderOf_coe]
    exact addOrderOf_eq_prime (by ext <;> simp [hℓT]) (fun h0 ↦ hT0 (congrArg Prod.fst h0))
  have hg := Nat.dvd_gcd hℓ_dvd ((hord_ker ▸ addOrderOf_dvd_natCard _).trans (H.ker_u_card_dvd p hp₀ Fact.out))
  exact hℓ_prime.ne_one (Nat.dvd_one.mp (hcop ▸ hg))

private theorem kill_of_coprime_c_ker_right
    (H : HypothesesH0ToH2) {p : ℕ} [Fact p.Prime] (hp₀ : H.P₀ ≤ p)
    [Fact (Irreducible (twistCurvePoly (AlgebraicClosure (ZMod p))
      (Polynomial.map (Int.castRingHom (AlgebraicClosure (ZMod p))) H.C.g) 1))]
    [(H.E.twistCurve (1 : AlgebraicClosure (ZMod p))).IsElliptic]
    {m : ℕ} (hcop : Nat.Coprime m H.c_ker)
    (hp₁ : H.ϕ₁.HasGoodReductionAt p := H.good₁ p hp₀ Fact.out)
    (hp₂ : H.ϕ₂.HasGoodReductionAt p := H.good₂ p hp₀ Fact.out) :
    ∀ (ℓ : ℕ), Nat.Prime ℓ → ℓ ∣ m →
      ∀ f D T z, KummerTorsionWitness H.ϕ₂ hp₂ ℓ f D T z → False := by
  intro ℓ hℓ_prime hℓ_dvd f D T z ⟨hℓD, hTD, hT0, hℓT, hz⟩
  let k := AlgebraicClosure (ZMod p)
  let W₁ := (H.E.twistCurve (1 : k)).toAffine
  have _ : W₁.IsElliptic := ‹(H.E.twistCurve (1 : k)).IsElliptic›
  have _ : Fact (Nat.Prime ℓ) := ⟨hℓ_prime⟩
  have hfin_ker := H.ker_u_finite p hp₀ Fact.out
  have hmem : (((0 : W₁.Point), -T) : W₁.Point × W₁.Point) ∈ (goodPrimeUSum hp₁ hp₂).ker := by
    change goodPrimeUSum hp₁ hp₂ (0, -T) = 0
    simpa using goodPrimeUSum_apply_eq_zero_of_mul_principal hp₁ hp₂ ℓ hℓ_prime.ne_zero 1
      1 f 0 D 0 T z⁻¹ (by simp) hℓD (by simp) hTD (by simpa [inv_pow] using hz)
  have hord_ker : addOrderOf (⟨(0, -T), hmem⟩ : (goodPrimeUSum hp₁ hp₂).ker) = ℓ := by
    rw [← AddSubgroup.addOrderOf_coe]
    exact addOrderOf_eq_prime (by ext <;> simp [hℓT]) (fun h0 ↦ hT0 (neg_eq_zero.mp (congrArg Prod.snd h0)))
  have hg := Nat.dvd_gcd hℓ_dvd ((hord_ker ▸ addOrderOf_dvd_natCard _).trans (H.ker_u_card_dvd p hp₀ Fact.out))
  exact hℓ_prime.ne_one (Nat.dvd_one.mp (hcop ▸ hg))

private theorem transfer_prime_subcover
    {F X₂ M₀ : Type*} [Field F] [Field X₂] [Field M₀]
    [Algebra F X₂] [Algebra F M₀] [FiniteDimensional F X₂] [IsGalois F X₂]
    (hcomm₂ : ∀ σ τ : Gal(X₂/F), σ * τ = τ * σ)
    {ℓ : ℕ} (hℓ_prime : Nat.Prime ℓ) (hrank_M₀ : Module.finrank F M₀ = ℓ) (i₂ : M₀ →ₐ[F] X₂) :
    ∃ (H₂ : Subgroup Gal(X₂/F)) (φ₂ : Gal(X₂/F) →* Multiplicative (ZMod ℓ)),
      Function.Surjective φ₂ ∧ H₂ = φ₂.ker ∧ H₂.index = ℓ ∧
      ∀ x ∈ IntermediateField.fixedField H₂, ∃ m : M₀, i₂ m = x := by
  let M₂ : IntermediateField F X₂ :=
    { toSubalgebra := i₂.range, inv_mem' := by rintro _ ⟨m, rfl⟩; exact ⟨m⁻¹, map_inv₀ i₂ m⟩ }
  let eM₀ : M₀ ≃ₐ[F] M₂ := AlgEquiv.ofBijective
    ({ toFun := fun m ↦ ⟨i₂ m, m, rfl⟩, map_one' := Subtype.ext (map_one i₂),
       map_mul' := fun a b ↦ Subtype.ext (map_mul i₂ a b), map_zero' := Subtype.ext (map_zero i₂),
       map_add' := fun a b ↦ Subtype.ext (map_add i₂ a b),
       commutes' := fun c ↦ Subtype.ext (i₂.commutes c) } : M₀ →ₐ[F] M₂)
    ⟨fun _ _ h ↦ i₂.injective (congrArg Subtype.val h), fun ⟨_, m, hm⟩ ↦ ⟨m, Subtype.ext hm⟩⟩
  have hrank_M₂ : Module.finrank F M₂ = ℓ := eM₀.toLinearEquiv.finrank_eq.symm ▸ hrank_M₀
  have _ : Module.Free F M₂ := Module.Free.of_divisionRing F M₂
  have _ : Module.Free M₂ X₂ := Module.Free.of_divisionRing M₂ X₂
  let H₂ : Subgroup Gal(X₂/F) := M₂.fixingSubgroup
  have hH₂_idx : H₂.index = ℓ := by
    have h2 := IntermediateField.finrank_fixedField_eq_card H₂ (F := F) (E := X₂)
    rw [IsGalois.fixedField_fixingSubgroup M₂] at h2
    have h3 := Subgroup.index_mul_card H₂
    rw [IsGalois.card_aut_eq_finrank, ← Module.finrank_mul_finrank F M₂ X₂, h2] at h3
    exact Nat.eq_of_mul_eq_mul_right Nat.card_pos (h3.trans (by rw [hrank_M₂]))
  obtain ⟨φ₂, hφ₂_surj, hH₂_eq⟩ := subgroup_quotient_prime_surj hcomm₂ hℓ_prime H₂ hH₂_idx
  exact ⟨H₂, φ₂, hφ₂_surj, hH₂_eq, hH₂_idx, fun x hx ↦ by
    have hxM₂ : x ∈ M₂ := IsGalois.fixedField_fixingSubgroup M₂ ▸ hx
    exact hxM₂⟩

private theorem pullback_sup_galois_comm
    {k Ω : Type*} [Field k] [Field Ω] [Algebra k Ω]
    (W_k Y_k F_k : IntermediateField k Ω)
    [Algebra W_k Y_k] (hcompat_WY : ∀ w : W_k, (algebraMap W_k Y_k w : Ω) = (w : Ω))
    (hW_le_Fk : W_k ≤ F_k) [FiniteDimensional W_k Y_k] [IsGalois W_k Y_k]
    (hcomm : ∀ σ τ : Gal(Y_k/W_k), σ * τ = τ * σ) :
    let _ : Algebra F_k ↥(F_k ⊔ Y_k) := (Subalgebra.inclusion (le_sup_left : F_k ≤ F_k ⊔ Y_k)).toAlgebra
    FiniteDimensional F_k ↥(F_k ⊔ Y_k) ∧ IsGalois F_k ↥(F_k ⊔ Y_k) ∧
      (∀ σ τ : Gal(↥(F_k ⊔ Y_k)/F_k), σ * τ = τ * σ) := by
  intro _
  let _ : Algebra W_k F_k := (Subalgebra.inclusion hW_le_Fk).toAlgebra
  let _ : Algebra W_k ↥(F_k ⊔ Y_k) := (Subalgebra.inclusion (hW_le_Fk.trans le_sup_left)).toAlgebra
  let _ : Algebra Y_k ↥(F_k ⊔ Y_k) := (Subalgebra.inclusion (le_sup_right : Y_k ≤ F_k ⊔ Y_k)).toAlgebra
  have _ : IsScalarTower W_k F_k ↥(F_k ⊔ Y_k) := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have _ : IsScalarTower W_k Y_k ↥(F_k ⊔ Y_k) :=
    IsScalarTower.of_algebraMap_eq fun w ↦ Subtype.ext (hcompat_WY w).symm
  have hgen := algebra_adjoin_eq_top_of_sup W_k Y_k F_k hcompat_WY hW_le_Fk
  exact ⟨pullbackCompositum_finiteDimensional (B := W_k) hgen,
    pullbackCompositum_isGalois (B := W_k) hgen,
    pullbackCompositum_comm (B := W_k) hcomm hgen⟩

private theorem pullback_sup_kummer_data
    {p ℓ : ℕ} [Fact p.Prime] (hℓ_prime : Nat.Prime ℓ) (hℓp : ℓ ≠ p)
    {E : EllipticModelℤ} {C : HyperellipticCurveData}
    (ϕ : OddMorphismData E C.g) (hp : ϕ.HasGoodReductionAt p)
    [Fact (Irreducible (twistCurvePoly (AlgebraicClosure (ZMod p))
      (Polynomial.map (Int.castRingHom (AlgebraicClosure (ZMod p))) C.g) 1))]
    [(E.twistCurve (1 : AlgebraicClosure (ZMod p))).IsElliptic]
    {Ω : Type*} [Field Ω] [Algebra (AlgebraicClosure (ZMod p)) Ω]
    (W_k Y_k F_k : IntermediateField (AlgebraicClosure (ZMod p)) Ω)
    [Algebra W_k Y_k] [IsScalarTower (AlgebraicClosure (ZMod p)) W_k Y_k]
    (hcompat_WY : ∀ w : W_k, (algebraMap W_k Y_k w : Ω) = (w : Ω))
    (hW_le_Fk : W_k ≤ F_k) [FiniteDimensional W_k Y_k] [IsGalois W_k Y_k]
    (hunram : ∀ Q : Place (AlgebraicClosure (ZMod p)) Y_k, Place.ramificationIdx W_k Q = 1)
    (eW : (E.twistCurve (1 : AlgebraicClosure (ZMod p))).toAffine.FunctionField ≃ₐ[AlgebraicClosure (ZMod p)] W_k)
    (eF : HyperellipticField (AlgebraicClosure (ZMod p))
      (Polynomial.map (Int.castRingHom (AlgebraicClosure (ZMod p))) C.g) 1 ≃ₐ[AlgebraicClosure (ZMod p)] F_k)
    (hcompat : ∀ w, (eW w : Ω) = (eF (pullbackOneAlgHom ϕ hp w) : Ω)) :
    let k := AlgebraicClosure (ZMod p)
    let W₁ := (E.twistCurve (1 : k)).toAffine
    have _ : W₁.IsElliptic := ‹(E.twistCurve (1 : k)).IsElliptic›
    let _ : Algebra F_k ↥(F_k ⊔ Y_k) := (Subalgebra.inclusion (le_sup_left : F_k ≤ F_k ⊔ Y_k)).toAlgebra
    Module.finrank F_k ↥(F_k ⊔ Y_k) = Module.finrank W_k Y_k →
    ∀ (H₀ : Subgroup Gal(↥(F_k ⊔ Y_k)/F_k))
      (φ_X : Gal(↥(F_k ⊔ Y_k)/F_k) →* Multiplicative (ZMod ℓ)),
      Function.Surjective φ_X → H₀ = φ_X.ker →
      ∃ (z : ↥(F_k ⊔ Y_k)) (f : W₁.FunctionFieldˣ) (D : Divisor k W₁.FunctionField) (T : W₁.Point),
        z ∈ IntermediateField.fixedField H₀ ∧
        (z : Ω) ^ ℓ = (eF (pullbackOneAlgHom ϕ hp (f : W₁.FunctionField)) : Ω) ∧
        ℓ • D = Divisor.principal W₁.isFunctionField f ∧
        (W₁.pointEquivDegreeZeroDivisorClass T :
          (Place.orderSystem W₁.isFunctionField).ClassGroup) =
          (Place.orderSystem W₁.isFunctionField).divisorClass D ∧
        T ≠ 0 ∧ ℓ • T = 0 := by
  intro k W₁ _ _ hrank H₀ φ_X hφX_surj hH₀_eq
  have hWk_ff : IsFunctionField k W_k := isFunctionField_of_algEquiv eW W₁.isFunctionField
  have hYk_ff : IsFunctionField k Y_k := hWk_ff.finite_extension
  let _ : Algebra W_k F_k := (Subalgebra.inclusion hW_le_Fk).toAlgebra
  let _ : Algebra W_k ↥(F_k ⊔ Y_k) := (Subalgebra.inclusion (hW_le_Fk.trans le_sup_left)).toAlgebra
  let _ : Algebra Y_k ↥(F_k ⊔ Y_k) := (Subalgebra.inclusion (le_sup_right : Y_k ≤ F_k ⊔ Y_k)).toAlgebra
  have _ : IsScalarTower W_k F_k ↥(F_k ⊔ Y_k) := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have _ : IsScalarTower W_k Y_k ↥(F_k ⊔ Y_k) :=
    IsScalarTower.of_algebraMap_eq fun w ↦ Subtype.ext (hcompat_WY w).symm
  have hgen := algebra_adjoin_eq_top_of_sup W_k Y_k F_k hcompat_WY hW_le_Fk
  exact exists_kummer_in_pullback_subcover hℓ_prime hℓp ϕ hp W_k Y_k F_k hcompat_WY hW_le_Fk
    hYk_ff hunram eW eF hcompat (fun _ ↦ rfl) hgen hrank H₀ φ_X hφX_surj hH₀_eq

private def inter_algHom_of_subset
    {k Ω : Type*} [Field k] [Field Ω] [Algebra k Ω]
    (F X₁ X₂ : IntermediateField k Ω) [Algebra F ↥X₁] [Algebra F ↥X₂]
    (M : IntermediateField F ↥X₁)
    (hcompat₁ : ∀ c : F, (algebraMap F ↥X₁ c : Ω) = (c : Ω))
    (hcompat₂ : ∀ c : F, (algebraMap F ↥X₂ c : Ω) = (c : Ω))
    (hsub : ∀ m : M, ((m : ↥X₁) : Ω) ∈ X₂) : M →ₐ[F] ↥X₂ :=
  { toFun := fun m ↦ ⟨((m : ↥X₁) : Ω), hsub m⟩
    map_one' := Subtype.ext rfl, map_mul' := fun _ _ ↦ Subtype.ext rfl
    map_add' := fun _ _ ↦ Subtype.ext rfl, map_zero' := Subtype.ext rfl
    commutes' := fun c ↦ Subtype.ext (by
      change ((algebraMap F ↥X₁ c : ↥X₁) : Ω) = (algebraMap F ↥X₂ c : Ω)
      rw [hcompat₁ c, hcompat₂ c]) }

private theorem no_collapse_step2_p_contra
    {k Ω : Type*} [Field k] [Field Ω] [Algebra k Ω] {p : ℕ}
    (F_k X₁_k X₂_k : IntermediateField k Ω) (hFX₁ : F_k ≤ X₁_k)
    [Algebra F_k ↥X₁_k] (hcompat₁ : ∀ c : F_k, (algebraMap F_k ↥X₁_k c : Ω) = (c : Ω))
    (M₀ : IntermediateField F_k ↥X₁_k) (hrank_M₀ : Module.finrank F_k M₀ = p)
    (hM₀_in_X₂ : ∀ x : M₀, ((x : ↥X₁_k) : Ω) ∈ X₂_k)
    (hp_disj_pair : ∀ (K₀ : IntermediateField k Ω) (hFK₀ : F_k ≤ K₀), K₀ ≤ X₁_k → K₀ ≤ X₂_k →
      let _ : Algebra F_k K₀ := (Subalgebra.inclusion hFK₀).toAlgebra
      Module.finrank F_k K₀ ≠ p) : False := by
  let M₀_k : IntermediateField k Ω :=
    { carrier := { x : Ω | ∃ hx : x ∈ X₁_k, (⟨x, hx⟩ : ↥X₁_k) ∈ M₀ }
      zero_mem' := ⟨X₁_k.zero_mem, M₀.zero_mem⟩, one_mem' := ⟨X₁_k.one_mem, M₀.one_mem⟩
      add_mem' := fun ⟨hx, hxM⟩ ⟨hy, hyM⟩ ↦ ⟨X₁_k.add_mem hx hy, M₀.add_mem hxM hyM⟩
      mul_mem' := fun ⟨hx, hxM⟩ ⟨hy, hyM⟩ ↦ ⟨X₁_k.mul_mem hx hy, M₀.mul_mem hxM hyM⟩
      algebraMap_mem' := fun c ↦ ⟨X₁_k.algebraMap_mem c, by
        rw [show (⟨algebraMap k Ω c, X₁_k.algebraMap_mem c⟩ : ↥X₁_k) =
          algebraMap F_k ↥X₁_k (algebraMap k F_k c) from Subtype.ext (by rw [hcompat₁]; rfl)]
        exact M₀.algebraMap_mem _⟩
      inv_mem' := fun _ ⟨hx, hxM⟩ ↦ ⟨X₁_k.inv_mem hx, M₀.inv_mem hxM⟩ }
  have hFk_M₀k : F_k ≤ M₀_k := fun c hc ↦ ⟨hFX₁ hc, by
    rw [show (⟨c, hFX₁ hc⟩ : ↥X₁_k) = algebraMap F_k ↥X₁_k ⟨c, hc⟩ from
      Subtype.ext (hcompat₁ ⟨c, hc⟩).symm]
    exact M₀.algebraMap_mem _⟩
  let _ : Algebra F_k M₀_k := (Subalgebra.inclusion hFk_M₀k).toAlgebra
  let e_M₀k : M₀ ≃ₐ[F_k] M₀_k :=
    { toFun := fun x ↦ ⟨((x : ↥X₁_k) : Ω), x.1.2, x.2⟩, invFun := fun x ↦ ⟨⟨x.1, x.2.1⟩, x.2.2⟩
      left_inv := fun _ ↦ Subtype.ext (Subtype.ext rfl), right_inv := fun _ ↦ Subtype.ext rfl
      map_mul' := fun _ _ ↦ Subtype.ext rfl, map_add' := fun _ _ ↦ Subtype.ext rfl
      commutes' := fun c ↦ Subtype.ext (by
        change ((algebraMap F_k ↥X₁_k c : ↥X₁_k) : Ω) = (c : Ω); exact hcompat₁ c) }
  exact hp_disj_pair M₀_k hFk_M₀k (fun _ ⟨hx, _⟩ ↦ hx) (fun x ⟨hx, hxM⟩ ↦ hM₀_in_X₂ ⟨⟨x, hx⟩, hxM⟩)
    (e_M₀k.toLinearEquiv.finrank_eq.symm.trans hrank_M₀)

private theorem no_collapse_step2_inter_bot_abs
    {k Ω : Type*} [Field k] [Field Ω] [Algebra k Ω] (p : ℕ)
    (F_k X₁_k X₂_k : IntermediateField k Ω) (hFX₁ : F_k ≤ X₁_k) (hFX₂ : F_k ≤ X₂_k)
    [Algebra F_k ↥X₁_k] (hcompat₁ : ∀ c : F_k, (algebraMap F_k ↥X₁_k c : Ω) = (c : Ω))
    [Algebra F_k ↥X₂_k] (hcompat₂ : ∀ c : F_k, (algebraMap F_k ↥X₂_k c : Ω) = (c : Ω))
    [FiniteDimensional F_k ↥X₁_k] [IsGalois F_k ↥X₁_k]
    (hcommX₁ : ∀ σ τ : Gal(↥X₁_k/F_k), σ * τ = τ * σ)
    [FiniteDimensional F_k ↥X₂_k] [IsGalois F_k ↥X₂_k]
    (hcommX₂ : ∀ σ τ : Gal(↥X₂_k/F_k), σ * τ = τ * σ)
    (hp_disj_pair : ∀ (K₀ : IntermediateField k Ω) (hFK₀ : F_k ≤ K₀), K₀ ≤ X₁_k → K₀ ≤ X₂_k →
      let _ : Algebra F_k K₀ := (Subalgebra.inclusion hFK₀).toAlgebra
      Module.finrank F_k K₀ ≠ p)
    (h_ell_contra : ∀ (ℓ : ℕ), Nat.Prime ℓ → ℓ ≠ p →
      ℓ ∣ Module.finrank F_k ↥X₁_k → ℓ ∣ Module.finrank F_k ↥X₂_k →
      ∀ (H₀ : Subgroup Gal(↥X₁_k/F_k)) (φ_X : Gal(↥X₁_k/F_k) →* Multiplicative (ZMod ℓ)),
        Function.Surjective φ_X → H₀ = φ_X.ker →
        ∀ (M₀ : IntermediateField F_k ↥X₁_k), M₀ = IntermediateField.fixedField H₀ →
          IsGalois F_k M₀ → FiniteDimensional F_k M₀ → Module.finrank F_k M₀ = ℓ →
          ∀ (H₂ : Subgroup Gal(↥X₂_k/F_k)) (φ₂ : Gal(↥X₂_k/F_k) →* Multiplicative (ZMod ℓ)),
            Function.Surjective φ₂ → H₂ = φ₂.ker →
            ∀ (i₂ : M₀ →ₐ[F_k] ↥X₂_k), (∀ m : M₀, (i₂ m : Ω) = ((m : ↥X₁_k) : Ω)) →
              (∀ x ∈ IntermediateField.fixedField H₂, ∃ m : M₀, i₂ m = x) → False) :
    ∀ x : Ω, x ∈ X₁_k → x ∈ X₂_k → x ∈ F_k := by
  let M_sub : IntermediateField F_k ↥X₁_k :=
    { carrier := { x : ↥X₁_k | (x : Ω) ∈ X₂_k }
      zero_mem' := X₂_k.zero_mem, one_mem' := X₂_k.one_mem
      add_mem' := fun hx hy ↦ X₂_k.add_mem hx hy, mul_mem' := fun hx hy ↦ X₂_k.mul_mem hx hy
      inv_mem' := fun _ hx ↦ X₂_k.inv_mem hx
      algebraMap_mem' := fun c ↦ by
        change (algebraMap F_k ↥X₁_k c : Ω) ∈ X₂_k; rw [hcompat₁ c]; exact hFX₂ c.2 }
  have hM_bot : M_sub = ⊥ := by
    by_contra hne
    obtain ⟨ℓ, hℓ_prime, H₀, φ_X, M₀, hℓ_dvd_X₁, hφX_surj, hH₀_eq, hM₀_eq, hM₀_le, hgal_M₀,
      hfin_M₀, hrank_M₀, _⟩ := exists_prime_cyclic_quotient_subcover hcommX₁ M_sub hne
    let _ : Algebra F_k M₀ := M₀.algebra'
    have _ : IsGalois F_k M₀ := hgal_M₀
    have _ : FiniteDimensional F_k M₀ := hfin_M₀
    have _ : Module.Free F_k M₀ := Module.Free.of_divisionRing F_k M₀
    have hM₀_in_X₂ : ∀ x : M₀, ((x : ↥X₁_k) : Ω) ∈ X₂_k := fun x ↦ hM₀_le x.2
    by_cases hℓp : ℓ = p
    · exact no_collapse_step2_p_contra F_k X₁_k X₂_k hFX₁ hcompat₁ M₀ (hℓp ▸ hrank_M₀)
        hM₀_in_X₂ hp_disj_pair
    · let i₂ := inter_algHom_of_subset F_k X₁_k X₂_k M₀ hcompat₁ hcompat₂ hM₀_in_X₂
      obtain ⟨H₂_X, φ₂X, hφ₂X_surj, hH₂X_eq_ker, hH₂X_idx, hfix_in_i₂⟩ :=
        transfer_prime_subcover hcommX₂ hℓ_prime hrank_M₀ i₂
      have hℓ_dvd_X₂ : ℓ ∣ Module.finrank F_k ↥X₂_k := by
        have hd := Subgroup.index_dvd_card H₂_X
        rwa [hH₂X_idx, IsGalois.card_aut_eq_finrank] at hd
      exact h_ell_contra ℓ hℓ_prime hℓp hℓ_dvd_X₁ hℓ_dvd_X₂ H₀ φ_X hφX_surj hH₀_eq M₀ hM₀_eq
        hgal_M₀ hfin_M₀ hrank_M₀ H₂_X φ₂X hφ₂X_surj hH₂X_eq_ker i₂ (fun _ ↦ rfl) hfix_in_i₂
  intro x hx₁ hx₂
  obtain ⟨c, hc⟩ := IntermediateField.mem_bot.mp
    (show (⟨x, hx₁⟩ : ↥X₁_k) ∈ (⊥ : IntermediateField F_k ↥X₁_k) from
      hM_bot ▸ (hx₂ : (⟨x, hx₁⟩ : ↥X₁_k) ∈ M_sub))
  have hcx : (c : Ω) = x := (hcompat₁ c).symm.trans (congrArg Subtype.val hc)
  exact hcx ▸ c.2

private theorem no_collapse_step2_ell_kill
    (H : HypothesesH0ToH2) {p : ℕ} [Fact p.Prime] (hp₀ : H.P₀ ≤ p)
    [Fact (Irreducible (twistCurvePoly (AlgebraicClosure (ZMod p))
      (Polynomial.map (Int.castRingHom (AlgebraicClosure (ZMod p))) H.C.g) 1))]
    [(H.E.twistCurve (1 : AlgebraicClosure (ZMod p))).IsElliptic]
    {Ω : Type*} [Field Ω] [Algebra (AlgebraicClosure (ZMod p)) Ω]
    (F_k X₁_k X₂_k : IntermediateField (AlgebraicClosure (ZMod p)) Ω)
    [Algebra F_k ↥X₁_k] (hcompat_FX₁ : ∀ c : F_k, (algebraMap F_k ↥X₁_k c : Ω) = (c : Ω))
    [Algebra F_k ↥X₂_k]
    (eF : HyperellipticField (AlgebraicClosure (ZMod p))
      (Polynomial.map (Int.castRingHom (AlgebraicClosure (ZMod p))) H.C.g) 1 ≃ₐ[AlgebraicClosure (ZMod p)] F_k)
    (hp₁ : H.ϕ₁.HasGoodReductionAt p) (hp₂ : H.ϕ₂.HasGoodReductionAt p)
    (m₁ m₂ : ℕ) (hcop₁ : Nat.Coprime m₁ H.c_ker) (hcop₂ : Nat.Coprime m₂ H.c_ker)
    (hrank₁ : Module.finrank F_k ↥X₁_k = m₁) (hrank₂ : Module.finrank F_k ↥X₂_k = m₂)
    (h_kummer₁ : ∀ {ℓ : ℕ}, Nat.Prime ℓ → ℓ ≠ p →
      ∀ (H₀ : Subgroup Gal(↥X₁_k/F_k)) (φ_X : Gal(↥X₁_k/F_k) →* Multiplicative (ZMod ℓ)),
        Function.Surjective φ_X → H₀ = φ_X.ker →
        let k := AlgebraicClosure (ZMod p)
        let W₁ := (H.E.twistCurve (1 : k)).toAffine
        have _ : W₁.IsElliptic := ‹(H.E.twistCurve (1 : k)).IsElliptic›
        ∃ (z : ↥X₁_k) (f : W₁.FunctionFieldˣ) (D : Divisor k W₁.FunctionField) (T : W₁.Point),
          z ∈ IntermediateField.fixedField H₀ ∧
          (z : Ω) ^ ℓ = (eF (pullbackOneAlgHom H.ϕ₁ hp₁ (f : W₁.FunctionField)) : Ω) ∧
          ℓ • D = Divisor.principal W₁.isFunctionField f ∧
          (W₁.pointEquivDegreeZeroDivisorClass T :
            (Place.orderSystem W₁.isFunctionField).ClassGroup) =
            (Place.orderSystem W₁.isFunctionField).divisorClass D ∧ T ≠ 0 ∧ ℓ • T = 0)
    (h_kummer₂ : ∀ {ℓ : ℕ}, Nat.Prime ℓ → ℓ ≠ p →
      ∀ (H₂ : Subgroup Gal(↥X₂_k/F_k)) (φ₂ : Gal(↥X₂_k/F_k) →* Multiplicative (ZMod ℓ)),
        Function.Surjective φ₂ → H₂ = φ₂.ker →
        let k := AlgebraicClosure (ZMod p)
        let W₁ := (H.E.twistCurve (1 : k)).toAffine
        have _ : W₁.IsElliptic := ‹(H.E.twistCurve (1 : k)).IsElliptic›
        ∃ (z : ↥X₂_k) (f : W₁.FunctionFieldˣ) (D : Divisor k W₁.FunctionField) (T : W₁.Point),
          z ∈ IntermediateField.fixedField H₂ ∧
          (z : Ω) ^ ℓ = (eF (pullbackOneAlgHom H.ϕ₂ hp₂ (f : W₁.FunctionField)) : Ω) ∧
          ℓ • D = Divisor.principal W₁.isFunctionField f ∧
          (W₁.pointEquivDegreeZeroDivisorClass T :
            (Place.orderSystem W₁.isFunctionField).ClassGroup) =
            (Place.orderSystem W₁.isFunctionField).divisorClass D ∧ T ≠ 0 ∧ ℓ • T = 0) :
    ∀ (ℓ : ℕ), Nat.Prime ℓ → ℓ ≠ p →
      ℓ ∣ Module.finrank F_k ↥X₁_k → ℓ ∣ Module.finrank F_k ↥X₂_k →
      ∀ (H₀ : Subgroup Gal(↥X₁_k/F_k)) (φ_X : Gal(↥X₁_k/F_k) →* Multiplicative (ZMod ℓ)),
        Function.Surjective φ_X → H₀ = φ_X.ker →
        ∀ (M₀ : IntermediateField F_k ↥X₁_k), M₀ = IntermediateField.fixedField H₀ →
          IsGalois F_k M₀ → FiniteDimensional F_k M₀ → Module.finrank F_k M₀ = ℓ →
          ∀ (H₂ : Subgroup Gal(↥X₂_k/F_k)) (φ₂ : Gal(↥X₂_k/F_k) →* Multiplicative (ZMod ℓ)),
            Function.Surjective φ₂ → H₂ = φ₂.ker →
            ∀ (i₂ : M₀ →ₐ[F_k] ↥X₂_k), (∀ m : M₀, (i₂ m : Ω) = ((m : ↥X₁_k) : Ω)) →
              (∀ x ∈ IntermediateField.fixedField H₂, ∃ m : M₀, i₂ m = x) → False := by
  intro ℓ hℓ_prime hℓp hℓ_dvd_X₁ hℓ_dvd_X₂ H₀ φ_X hφX_surj hH₀_eq
    M₀ hM₀_eq hgal_M₀ hfin_M₀ hrank_M₀ H₂_X φ₂X hφ₂X_surj hH₂X_eq_ker i₂ hi₂_val hfix_in_i₂
  let k := AlgebraicClosure (ZMod p)
  let W₁ := (H.E.twistCurve (1 : k)).toAffine
  have _ : W₁.IsElliptic := ‹(H.E.twistCurve (1 : k)).IsElliptic›
  have _ : Fact (Nat.Prime ℓ) := ⟨hℓ_prime⟩
  let _ : Algebra F_k M₀ := M₀.algebra'
  have _ : IsGalois F_k M₀ := hgal_M₀
  have _ : FiniteDimensional F_k M₀ := hfin_M₀
  let _ : Algebra k M₀ := Algebra.compHom M₀ (algebraMap k F_k)
  have hℓ_dvd₁ : ℓ ∣ m₁ := hrank₁ ▸ hℓ_dvd_X₁
  have hℓ_dvd₂ : ℓ ∣ m₂ := hrank₂ ▸ hℓ_dvd_X₂
  obtain ⟨z₁_X, f₁, D₁, T₁, hz₁_in_fix, hz₁_pow_Ω, hℓD₁, hTD₁, hT₁0, hℓT₁⟩ :=
    h_kummer₁ hℓ_prime hℓp H₀ φ_X hφX_surj hH₀_eq
  obtain ⟨z₂_X, f₂, D₂, T₂, hz₂_in_fix, hz₂_pow_Ω, hℓD₂, hTD₂, hT₂0, hℓT₂⟩ :=
    h_kummer₂ hℓ_prime hℓp H₂_X φ₂X hφ₂X_surj hH₂X_eq_ker
  obtain ⟨z₂_M₀, hz₂_M₀⟩ := hfix_in_i₂ z₂_X hz₂_in_fix
  let z₁M : M₀ := ⟨z₁_X, hM₀_eq ▸ hz₁_in_fix⟩
  have hz₁M_pow : z₁M ^ ℓ = algebraMap F_k M₀ (eF (pullbackOneAlgHom H.ϕ₁ hp₁ (f₁ : W₁.FunctionField))) := by
    apply Subtype.ext; apply Subtype.ext; rw [M₀.coe_pow, X₁_k.coe_pow]
    exact hz₁_pow_Ω.trans (hcompat_FX₁ _).symm
  have hz₂M_pow : z₂_M₀ ^ ℓ = algebraMap F_k M₀ (eF (pullbackOneAlgHom H.ϕ₂ hp₂ (f₂ : W₁.FunctionField))) := by
    apply Subtype.ext; apply Subtype.ext; rw [M₀.coe_pow, X₁_k.coe_pow]
    rw [show (((z₂_M₀ : M₀) : ↥X₁_k) : Ω) = (z₂_X : Ω) by rw [← hi₂_val z₂_M₀, hz₂_M₀]]
    exact hz₂_pow_Ω.trans (hcompat_FX₁ _).symm
  have hnot_dvd : ¬ ℓ ∣ H.c_ker := fun hdvd ↦
    hℓ_prime.ne_one (Nat.dvd_one.mp (hcop₁ ▸ Nat.dvd_gcd hℓ_dvd₁ hdvd))
  exact no_collapse_step2_ell_contra hp₀ hℓ_prime hrank_M₀ eF (hp₁ := hp₁) (hp₂ := hp₂) hnot_dvd
    (kill_of_coprime_c_ker_left H hp₀ hcop₁ (hp₁ := hp₁) (hp₂ := hp₂) ℓ hℓ_prime hℓ_dvd₁)
    (kill_of_coprime_c_ker_right H hp₀ hcop₂ (hp₁ := hp₁) (hp₂ := hp₂) ℓ hℓ_prime hℓ_dvd₂)
    z₁M z₂_M₀ f₁ f₂ D₁ D₂ T₁ T₂ hz₁M_pow hz₂M_pow hℓD₁ hℓD₂ hTD₁ hTD₂ hT₁0 hT₂0 hℓT₁ hℓT₂

private theorem no_collapse_step2
    (H : HypothesesH0ToH2) {p : ℕ} [Fact p.Prime] (hp₀ : H.P₀ ≤ p)
    [Fact (Irreducible (twistCurvePoly (AlgebraicClosure (ZMod p))
      (Polynomial.map (Int.castRingHom (AlgebraicClosure (ZMod p))) H.C.g) 1))]
    [(H.E.twistCurve (1 : AlgebraicClosure (ZMod p))).IsElliptic]
    {Ω : Type*} [Field Ω] [Algebra (AlgebraicClosure (ZMod p)) Ω]
    (W₁_k Y₁_k W₂_k Y₂_k F_k : IntermediateField (AlgebraicClosure (ZMod p)) Ω)
    [Algebra W₁_k Y₁_k] [IsScalarTower (AlgebraicClosure (ZMod p)) W₁_k Y₁_k]
    (hcompat_WY₁ : ∀ w : W₁_k, (algebraMap W₁_k Y₁_k w : Ω) = (w : Ω))
    (hW₁_le_Fk : W₁_k ≤ F_k) [FiniteDimensional W₁_k Y₁_k] [IsGalois W₁_k Y₁_k]
    (hcomm₁ : ∀ σ τ : Gal(Y₁_k/W₁_k), σ * τ = τ * σ)
    (hunram₁ : ∀ Q : Place (AlgebraicClosure (ZMod p)) Y₁_k, Place.ramificationIdx W₁_k Q = 1)
    [Algebra W₂_k Y₂_k] [IsScalarTower (AlgebraicClosure (ZMod p)) W₂_k Y₂_k]
    (hcompat_WY₂ : ∀ w : W₂_k, (algebraMap W₂_k Y₂_k w : Ω) = (w : Ω))
    (hW₂_le_Fk : W₂_k ≤ F_k) [FiniteDimensional W₂_k Y₂_k] [IsGalois W₂_k Y₂_k]
    (hcomm₂ : ∀ σ τ : Gal(Y₂_k/W₂_k), σ * τ = τ * σ)
    (hunram₂ : ∀ Q : Place (AlgebraicClosure (ZMod p)) Y₂_k, Place.ramificationIdx W₂_k Q = 1)
    (eW₁ : (H.E.twistCurve (1 : AlgebraicClosure (ZMod p))).toAffine.FunctionField ≃ₐ[AlgebraicClosure (ZMod p)] W₁_k)
    (eW₂ : (H.E.twistCurve (1 : AlgebraicClosure (ZMod p))).toAffine.FunctionField ≃ₐ[AlgebraicClosure (ZMod p)] W₂_k)
    (eF : HyperellipticField (AlgebraicClosure (ZMod p))
      (Polynomial.map (Int.castRingHom (AlgebraicClosure (ZMod p))) H.C.g) 1 ≃ₐ[AlgebraicClosure (ZMod p)] F_k)
    (hp₁ : H.ϕ₁.HasGoodReductionAt p := H.good₁ p hp₀ Fact.out)
    (hp₂ : H.ϕ₂.HasGoodReductionAt p := H.good₂ p hp₀ Fact.out)
    (hcompat₁ : ∀ w, (eW₁ w : Ω) = (eF (pullbackOneAlgHom H.ϕ₁ hp₁ w) : Ω))
    (hcompat₂ : ∀ w, (eW₂ w : Ω) = (eF (pullbackOneAlgHom H.ϕ₂ hp₂ w) : Ω))
    (hcop₁ : Nat.Coprime (Module.finrank W₁_k Y₁_k) H.c_ker)
    (hcop₂ : Nat.Coprime (Module.finrank W₂_k Y₂_k) H.c_ker)
    (hp_disj₁ : ∀ K₀ : IntermediateField W₁_k Y₁_k,
      Module.finrank W₁_k K₀ = p → ¬ (∀ x : K₀, ((x : Y₁_k) : Ω) ∈ F_k))
    (hp_disj₂ : ∀ K₀ : IntermediateField W₂_k Y₂_k,
      Module.finrank W₂_k K₀ = p → ¬ (∀ x : K₀, ((x : Y₂_k) : Ω) ∈ F_k))
    (hp_disj_pair : ∀ (K₀ : IntermediateField (AlgebraicClosure (ZMod p)) Ω)
      (hFK₀ : F_k ≤ K₀), K₀ ≤ F_k ⊔ Y₁_k → K₀ ≤ F_k ⊔ Y₂_k →
        let _ : Algebra F_k K₀ := (Subalgebra.inclusion hFK₀).toAlgebra
        Module.finrank F_k K₀ ≠ p) :
    let _ : Algebra F_k ↥((F_k ⊔ Y₁_k) ⊔ (F_k ⊔ Y₂_k)) :=
      (Subalgebra.inclusion (le_sup_left.trans le_sup_left : F_k ≤ (F_k ⊔ Y₁_k) ⊔ (F_k ⊔ Y₂_k))).toAlgebra
    Module.finrank F_k ↥((F_k ⊔ Y₁_k) ⊔ (F_k ⊔ Y₂_k)) =
      Module.finrank W₁_k Y₁_k * Module.finrank W₂_k Y₂_k := by
  intro _
  let _ : Algebra F_k ↥(F_k ⊔ Y₁_k) := (Subalgebra.inclusion (le_sup_left : F_k ≤ F_k ⊔ Y₁_k)).toAlgebra
  let _ : Algebra F_k ↥(F_k ⊔ Y₂_k) := (Subalgebra.inclusion (le_sup_left : F_k ≤ F_k ⊔ Y₂_k)).toAlgebra
  have hrank₁ := no_collapse_step1 H.ϕ₁ hp₁ W₁_k Y₁_k F_k hcompat_WY₁ hW₁_le_Fk hcomm₁ hunram₁ eW₁ eF
    hcompat₁ (kill_of_coprime_c_ker_left H hp₀ hcop₁) hp_disj₁
  have hrank₂ := no_collapse_step1 H.ϕ₂ hp₂ W₂_k Y₂_k F_k hcompat_WY₂ hW₂_le_Fk hcomm₂ hunram₂ eW₂ eF
    hcompat₂ (kill_of_coprime_c_ker_right H hp₀ hcop₂) hp_disj₂
  obtain ⟨hfinX₁, hgalX₁, hcommX₁⟩ :=
    pullback_sup_galois_comm W₁_k Y₁_k F_k hcompat_WY₁ hW₁_le_Fk hcomm₁
  obtain ⟨hfinX₂, hgalX₂, hcommX₂⟩ :=
    pullback_sup_galois_comm W₂_k Y₂_k F_k hcompat_WY₂ hW₂_le_Fk hcomm₂
  have _ := hfinX₁; have _ := hgalX₁; have _ := hfinX₂; have _ := hgalX₂
  have hinter := no_collapse_step2_inter_bot_abs p F_k (F_k ⊔ Y₁_k) (F_k ⊔ Y₂_k)
    le_sup_left le_sup_left (fun _ ↦ rfl) (fun _ ↦ rfl) hcommX₁ hcommX₂ hp_disj_pair
    (no_collapse_step2_ell_kill H hp₀ F_k (F_k ⊔ Y₁_k) (F_k ⊔ Y₂_k) (fun _ ↦ rfl) eF hp₁ hp₂
      (Module.finrank W₁_k Y₁_k) (Module.finrank W₂_k Y₂_k) hcop₁ hcop₂ hrank₁ hrank₂
      (fun hℓp' hℓp H₀ φ_X hφX_surj hH₀_eq ↦
        pullback_sup_kummer_data hℓp' hℓp H.ϕ₁ hp₁ W₁_k Y₁_k F_k
          hcompat_WY₁ hW₁_le_Fk hunram₁ eW₁ eF hcompat₁ hrank₁ H₀ φ_X hφX_surj hH₀_eq)
      (fun hℓp' hℓp H₂ φ₂ hφ₂_surj hH₂_eq ↦
        pullback_sup_kummer_data hℓp' hℓp H.ϕ₂ hp₂ W₂_k Y₂_k F_k
          hcompat_WY₂ hW₂_le_Fk hunram₂ eW₂ eF hcompat₂ hrank₂ H₂ φ₂ hφ₂_surj hH₂_eq))
  have hsup_eq := finrank_sup_of_inter_le_bot F_k (F_k ⊔ Y₁_k) (F_k ⊔ Y₂_k)
    le_sup_left le_sup_left hinter (fun _ ↦ rfl) (fun _ ↦ rfl)
  rw [hsup_eq, hrank₁, hrank₂]

end NoCollapseHelpers

section AlgebraicBaseChangeHelpers

private theorem ratFuncBaseChange_surjective_range
    (p : ℕ) [Fact p.Prime] :
    let k := AlgebraicClosure (ZMod p)
    let _ : Algebra (RatFunc (ZMod p)) (RatFunc k) := (ratFuncBaseChange p).toAlgebra
    (IntermediateField.adjoin (RatFunc (ZMod p))
      (Set.range (algebraMap k (RatFunc k))) : IntermediateField (RatFunc (ZMod p)) (RatFunc k)) = ⊤ := by
  intro k _
  let A : IntermediateField (RatFunc (ZMod p)) (RatFunc k) :=
    IntermediateField.adjoin (RatFunc (ZMod p)) (Set.range (algebraMap k (RatFunc k)))
  have hX : RatFunc.X ∈ A := by
    have hmem : algebraMap (RatFunc (ZMod p)) (RatFunc k) RatFunc.X ∈ A := A.algebraMap_mem _
    change ratFuncBaseChange p RatFunc.X ∈ A at hmem
    rwa [← RatFunc.algebraMap_X, ratFuncBaseChange_algebraMap_poly,
      Polynomial.map_X, RatFunc.algebraMap_X] at hmem
  have h_poly : ∀ q : k[X], algebraMap k[X] (RatFunc k) q ∈ A := fun q ↦ by
    induction q using Polynomial.induction_on with
    | C c => exact IntermediateField.subset_adjoin (RatFunc (ZMod p)) _ ⟨c, rfl⟩
    | add _ _ h₁ h₂ => rw [map_add]; exact A.add_mem h₁ h₂
    | monomial n _ hq => rw [pow_succ, ← mul_assoc, map_mul, RatFunc.algebraMap_X]; exact A.mul_mem hq hX
  rw [eq_top_iff]; intro z hz; clear hz
  obtain ⟨a, b, _, rfl⟩ := IsFractionRing.div_surjective k[X] z
  exact A.div_mem (h_poly a) (h_poly b)

private theorem hyperellipticField_isAlgebraic_baseChange
    {p : ℕ} [Fact p.Prime] (Crv : HyperellipticCurveData)
    {d₀ : ZMod p} (lam : (AlgebraicClosure (ZMod p))ˣ)
    (hlam : (1 : AlgebraicClosure (ZMod p)) * (lam : AlgebraicClosure (ZMod p)) ^ 2 =
      algebraMap (ZMod p) (AlgebraicClosure (ZMod p)) d₀)
    [Fact (Irreducible (twistCurvePoly (ZMod p)
      (Polynomial.map (Int.castRingHom (ZMod p)) Crv.g) d₀))]
    [Fact (Irreducible (twistCurvePoly (AlgebraicClosure (ZMod p))
      (Polynomial.map (Int.castRingHom (AlgebraicClosure (ZMod p))) Crv.g) 1))] :
    let k := AlgebraicClosure (ZMod p)
    let F := HyperellipticField (ZMod p) (Polynomial.map (Int.castRingHom (ZMod p)) Crv.g) d₀
    let F₁ := HyperellipticField k (Polynomial.map (Int.castRingHom k) Crv.g) 1
    let _ : Algebra F F₁ := (baseChangeToOneHom Crv lam hlam).toRingHom.toAlgebra
    Algebra.IsAlgebraic F F₁ := by
  intro k F F₁ _
  let R₀ := RatFunc (ZMod p)
  let R₁ := RatFunc k
  let _ : Algebra R₀ R₁ := (ratFuncBaseChange p).toAlgebra
  have hR₁_alg : Algebra.IsAlgebraic R₀ R₁ := by
    let A : IntermediateField R₀ R₁ :=
      IntermediateField.adjoin R₀ (Set.range (algebraMap k R₁))
    have hA_alg : Algebra.IsAlgebraic R₀ A := IntermediateField.isAlgebraic_adjoin fun _ ⟨c, hc⟩ ↦ by
      subst hc
      obtain ⟨Q, hQ_monic, hQc⟩ := (Algebra.IsAlgebraic.isAlgebraic (R := ZMod p) c).isIntegral
      refine ⟨Q.map (algebraMap (ZMod p) R₀), hQ_monic.map _, ?_⟩
      have heq : (algebraMap R₀ R₁).comp (algebraMap (ZMod p) R₀) =
          (algebraMap k R₁).comp (algebraMap (ZMod p) k) :=
        RingHom.ext fun a ↦ ratFuncBaseChange_algebraMap_const p a
      rw [Polynomial.eval₂_map, heq, ← Polynomial.hom_eval₂ Q _ _ c]
      change algebraMap k R₁ (Polynomial.eval₂ (algebraMap (ZMod p) k) c Q) = 0
      rw [hQc, map_zero]
    rw [Algebra.isAlgebraic_def]; intro x
    have hxA : x ∈ A := by dsimp only [A, R₀, R₁]; rw [ratFuncBaseChange_surjective_range p]; trivial
    exact ((hA_alg.isAlgebraic ⟨x, hxA⟩).isIntegral.algebraMap : IsIntegral R₀ (A.val ⟨x, hxA⟩)).isAlgebraic
  have hF₁_fin : FiniteDimensional R₁ F₁ :=
    Module.Finite.of_basis (AdjoinRoot.powerBasis (Fact.out : Irreducible _).ne_zero).basis
  have hF₁_alg_R₀ : Algebra.IsAlgebraic R₀ F₁ := Algebra.IsAlgebraic.trans R₀ R₁ F₁
  rw [Algebra.isAlgebraic_def]; intro x
  obtain ⟨P, hP_monic, hPx⟩ := (hF₁_alg_R₀.isAlgebraic x).isIntegral
  refine IsIntegral.isAlgebraic ⟨P.map (algebraMap R₀ F), hP_monic.map _, ?_⟩
  have hcomp : ((algebraMap F F₁).comp (algebraMap R₀ F)) = algebraMap R₀ F₁ := RingHom.ext fun r ↦ by
    rw [RingHom.comp_apply, IsScalarTower.algebraMap_apply R₀ R₁ F₁]
    exact baseChangeToOneHom_algebraMap_ratFunc Crv lam hlam r
  simpa only [Polynomial.eval₂_map, RingHom.comp_apply, Polynomial.eval₂_at_apply, hcomp] using hPx

end AlgebraicBaseChangeHelpers

section PullbackCompositumBounds

private theorem finrank_adjoin_baseChange_le
    {F F_k Ω : Type*} [Field F] [Field F_k] [Field Ω]
    [Algebra F F_k] [Algebra F Ω] [Algebra F_k Ω] [IsScalarTower F F_k Ω]
    (X : IntermediateField F Ω) [FiniteDimensional F X] :
    Module.finrank F_k ↥(IntermediateField.adjoin F_k (X : Set Ω)) ≤ Module.finrank F X := by
  have hset : Set.range X.val = (X : Set Ω) := Set.ext fun z ↦
    ⟨fun ⟨x, hx⟩ ↦ hx ▸ x.2, fun hz ↦ ⟨⟨z, hz⟩, rfl⟩⟩
  rw [← (IntermediateField.equivOfEq (congrArg (IntermediateField.adjoin F_k) hset)).toLinearEquiv.finrank_eq]
  exact (finrank_adjoin_range_le (B := F) (Y := X) (F := F_k) (Ω := Ω) X.val).2

private theorem adjoin_baseChange_eq_sup
    {k F Ω : Type*} [Field k] [Field F] [Field Ω] [Algebra k Ω] [Algebra F Ω] (S : Set Ω)
    (hS_sub : S ⊆ (IntermediateField.adjoin k (Set.range (algebraMap F Ω)) ⊔
      IntermediateField.adjoin k S : IntermediateField k Ω)) :
    let F_k := IntermediateField.adjoin k (Set.range (algebraMap F Ω))
    (IntermediateField.adjoin F_k (IntermediateField.adjoin F S : Set Ω) : Set Ω) =
      ((F_k ⊔ IntermediateField.adjoin k S : IntermediateField k Ω) : Set Ω) := by
  intro F_k
  let Y_k := IntermediateField.adjoin k S
  let K := F_k ⊔ Y_k
  let K_F : IntermediateField F Ω :=
    { carrier := (K : Set Ω), zero_mem' := K.zero_mem, one_mem' := K.one_mem,
      add_mem' := K.add_mem, mul_mem' := K.mul_mem, inv_mem' := fun _ hx ↦ K.inv_mem hx,
      algebraMap_mem' := fun a ↦ (le_sup_left : F_k ≤ K) (IntermediateField.subset_adjoin k _ ⟨a, rfl⟩) }
  have hX_le_K : (IntermediateField.adjoin F S : Set Ω) ⊆ (K : Set Ω) :=
    (IntermediateField.adjoin_le_iff.mpr hS_sub : IntermediateField.adjoin F S ≤ K_F)
  let M : IntermediateField F_k Ω :=
    IntermediateField.adjoin F_k (IntermediateField.adjoin F S : Set Ω)
  let K_Fk : IntermediateField F_k Ω :=
    { carrier := (K : Set Ω), zero_mem' := K.zero_mem, one_mem' := K.one_mem,
      add_mem' := K.add_mem, mul_mem' := K.mul_mem, inv_mem' := fun _ hx ↦ K.inv_mem hx,
      algebraMap_mem' := fun a ↦ (le_sup_left : F_k ≤ K) a.2 }
  have hM_le_K : M ≤ K_Fk := IntermediateField.adjoin_le_iff.mpr hX_le_K
  let M_k : IntermediateField k Ω :=
    { carrier := (M : Set Ω), zero_mem' := M.zero_mem, one_mem' := M.one_mem,
      add_mem' := M.add_mem, mul_mem' := M.mul_mem, inv_mem' := fun _ hx ↦ M.inv_mem hx,
      algebraMap_mem' := fun c ↦ M.algebraMap_mem (algebraMap k F_k c) }
  have hK_le_M : K ≤ M_k := sup_le
    (fun x hx ↦ M.algebraMap_mem ⟨x, hx⟩)
    (IntermediateField.adjoin_le_iff.mpr fun _ hs ↦
      IntermediateField.subset_adjoin F_k _ (IntermediateField.subset_adjoin F S hs))
  exact Set.ext fun _ ↦ ⟨fun hx ↦ hM_le_K hx, fun hx ↦ hK_le_M hx⟩

private theorem finrank_sub_algEquiv_of_set_eq
    {k Ω : Type*} [Field k] [Field Ω] [Algebra k Ω]
    (F_k K : IntermediateField k Ω) (hFk_le : F_k ≤ K)
    (M : IntermediateField F_k Ω) (hset : (M : Set Ω) = (K : Set Ω)) :
    let _ : Algebra F_k ↥K := (Subalgebra.inclusion hFk_le).toAlgebra
    Module.finrank F_k ↥M = Module.finrank F_k ↥K :=
  let _ : Algebra F_k ↥K := (Subalgebra.inclusion hFk_le).toAlgebra
  ({ toFun := fun ⟨x, hx⟩ ↦ ⟨x, (Set.ext_iff.mp hset x).mp hx⟩
     invFun := fun ⟨x, hx⟩ ↦ ⟨x, (Set.ext_iff.mp hset x).mpr hx⟩
     left_inv := fun ⟨_, _⟩ ↦ rfl, right_inv := fun ⟨_, _⟩ ↦ rfl
     map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl } : ↥M ≃ₗ[F_k] ↥K).finrank_eq

end PullbackCompositumBounds

section HyperellipticGoodAndTwistedBase

private theorem hyperelliptic_good_squarefree_k
    (C : HyperellipticCurveData) {p : ℕ} [Fact p.Prime] (hp : C.HasGoodReductionAt p) :
    Squarefree (C.polyK (AlgebraicClosure (ZMod p))) := by
  let k := AlgebraicClosure (ZMod p)
  have hsep_k : (Polynomial.map (algebraMap (ZMod p) k) (C.polyK (ZMod p))).Separable :=
    ((PerfectField.separable_iff_squarefree).mpr hp.2.2.2).map
  rw [show Polynomial.map (algebraMap (ZMod p) k) (C.polyK (ZMod p)) = C.polyK k from by
    simp only [HyperellipticCurveData.polyK, Polynomial.map_map]; congr 1] at hsep_k
  exact hsep_k.squarefree

private theorem hyperelliptic_good_irreducible_one_k
    (C : HyperellipticCurveData) {p : ℕ} [Fact p.Prime] (hp : C.HasGoodReductionAt p) :
    Irreducible (twistCurvePoly (AlgebraicClosure (ZMod p))
      (C.polyK (AlgebraicClosure (ZMod p))) 1) := by
  let k := AlgebraicClosure (ZMod p)
  have hdeg_pos : 0 < (C.polyK k).natDegree := by
    rw [hp.natDegree_polyK_of_algebra k]; rcases C.deg_range with h | h <;> omega
  exact irreducible_twistCurvePoly k (hyperelliptic_good_squarefree_k C hp) hdeg_pos one_ne_zero

/-- Type wrapper isolating a base field copy when twisting the `W.FunctionField → Y` map. -/
private def TwistedBase (K : Type*) : Type _ := K

private instance {K : Type*} [Field K] : Field (TwistedBase K) :=
  inferInstanceAs (Field K)

private instance {F K : Type*} [Field F] [Field K] [Algebra F K] :
    Algebra F (TwistedBase K) :=
  inferInstanceAs (Algebra F K)

private noncomputable def twistedBaseEquiv (F K : Type*) [Field F] [Field K] [Algebra F K] :
    TwistedBase K ≃ₐ[F] K :=
  AlgEquiv.refl

private theorem isUnramifiedAbelianCover_equiv_gal_finrank
    {Fq B₁ B₂ Y : Type*} [Field Fq] [Finite Fq] [Field B₁] [Field B₂] [Field Y]
    [Algebra Fq B₁] [Algebra Fq B₂] [Algebra Fq Y]
    [Algebra B₁ Y] [IsScalarTower Fq B₁ Y]
    (e : B₂ ≃ₐ[Fq] B₁) (hcov : IsUnramifiedAbelianCover Fq B₁ Y) :
    let _ : Algebra B₂ Y := Algebra.compHom Y e.toRingHom
    have _ : IsScalarTower Fq B₂ Y := isScalarTower_compHom_algEquiv e
    IsUnramifiedAbelianCover Fq B₂ Y ∧
      Nonempty (Gal(Y/B₂) ≃* Gal(Y/B₁)) ∧
      Module.finrank B₂ Y = Module.finrank B₁ Y := by
  intro _ _
  obtain ⟨hcov', ⟨e_gal⟩⟩ := isUnramifiedAbelianCover_of_baseEquiv e hcov
  have _ := hcov.finiteDimensional; have _ := hcov.isGalois
  have _ := hcov'.finiteDimensional; have _ := hcov'.isGalois
  exact ⟨hcov', ⟨e_gal⟩, by
    rw [← IsGalois.card_aut_eq_finrank B₂ Y, ← IsGalois.card_aut_eq_finrank B₁ Y]
    exact Nat.card_congr e_gal.toEquiv⟩

private theorem transfer_intermediateField_props
    {k Ω : Type*} [Field k] [Field Ω] [Algebra k Ω]
    {W Y W' Y' : IntermediateField k Ω} (hW : W = W') (hY : Y = Y')
    (hWY : W ≤ Y) (hWY' : W' ≤ Y')
    (hfin' : let _ : Algebra W' Y' := (Subalgebra.inclusion hWY').toAlgebra; FiniteDimensional W' Y')
    (hgal' : let _ : Algebra W' Y' := (Subalgebra.inclusion hWY').toAlgebra; IsGalois W' Y')
    (d : ℕ)
    (hrank' : let _ : Algebra W' Y' := (Subalgebra.inclusion hWY').toAlgebra; Module.finrank W' Y' = d)
    (hcomm' : let _ : Algebra W' Y' := (Subalgebra.inclusion hWY').toAlgebra;
      ∀ σ τ : Gal(Y'/W'), σ * τ = τ * σ)
    (hunram' : let _ : Algebra W' Y' := (Subalgebra.inclusion hWY').toAlgebra;
      ∀ Q : Place k Y', Place.ramificationIdx W' Q = 1) :
    let _ : Algebra W Y := (Subalgebra.inclusion hWY).toAlgebra
    FiniteDimensional W Y ∧ IsGalois W Y ∧ Module.finrank W Y = d ∧
      (∀ σ τ : Gal(Y/W), σ * τ = τ * σ) ∧ (∀ Q : Place k Y, Place.ramificationIdx W Q = 1) := by
  subst hW hY
  exact ⟨hfin', hgal', hrank', hcomm', hunram'⟩

end HyperellipticGoodAndTwistedBase

section PullbackCoverFactoring

private theorem constant_extension_pullback_unramified
    {p : ℕ} [Fact p.Prime] {E : EllipticModelℤ} {C : HyperellipticCurveData}
    {d₀ : ZMod p} (hd₀ : d₀ ≠ 0)
    [Fact (Irreducible (twistCurvePoly (ZMod p)
      (Polynomial.map (Int.castRingHom (ZMod p)) C.g) d₀))]
    [Fact (Irreducible (twistCurvePoly (AlgebraicClosure (ZMod p))
      (Polynomial.map (Int.castRingHom (AlgebraicClosure (ZMod p))) C.g) 1))]
    (lam : (AlgebraicClosure (ZMod p))ˣ)
    (hlam : (1 : AlgebraicClosure (ZMod p)) * (lam : AlgebraicClosure (ZMod p)) ^ 2 =
      algebraMap (ZMod p) (AlgebraicClosure (ZMod p)) d₀)
    {Ω : Type*} [Field Ω]
    [Algebra (HyperellipticField (ZMod p) (Polynomial.map (Int.castRingHom (ZMod p)) C.g) d₀) Ω]
    [Algebra (ZMod p) Ω]
    [IsScalarTower (ZMod p)
      (HyperellipticField (ZMod p) (Polynomial.map (Int.castRingHom (ZMod p)) C.g) d₀) Ω]
    [Algebra (AlgebraicClosure (ZMod p)) Ω]
    [IsScalarTower (ZMod p) (AlgebraicClosure (ZMod p)) Ω]
    (f₁_to_Ω :
      let k := AlgebraicClosure (ZMod p)
      let F := HyperellipticField (ZMod p) (Polynomial.map (Int.castRingHom (ZMod p)) C.g) d₀
      let F₁ := HyperellipticField k (Polynomial.map (Int.castRingHom k) C.g) 1
      let _ : Algebra F F₁ := (baseChangeToOneHom C lam hlam).toRingHom.toAlgebra
      F₁ →ₐ[F] Ω)
    (hf₁_k : ∀ c : AlgebraicClosure (ZMod p),
      f₁_to_Ω (algebraMap (AlgebraicClosure (ZMod p)) _ c) =
        algebraMap (AlgebraicClosure (ZMod p)) Ω c)
    (ϕ : OddMorphismData E C.g) (hpϕ : ϕ.HasGoodReductionAt p)
    (t : (E.twistCurve d₀).toAffine.FunctionField ≃ₐ[ZMod p]
      (E.twistCurve d₀).toAffine.FunctionField)
    (Y : Type*) [Field Y] [Algebra (ZMod p) Y]
    [Algebra (E.twistCurve d₀).toAffine.FunctionField Y]
    [IsScalarTower (ZMod p) (E.twistCurve d₀).toAffine.FunctionField Y]
    (hcov : IsUnramifiedAbelianCover (ZMod p) (E.twistCurve d₀).toAffine.FunctionField Y)
    (y_to_Ω : Y →ₐ[ZMod p] Ω)
    (hy_compat : ∀ w : (E.twistCurve d₀).toAffine.FunctionField,
      y_to_Ω (algebraMap (E.twistCurve d₀).toAffine.FunctionField Y w) =
        algebraMap (HyperellipticField (ZMod p) (Polynomial.map (Int.castRingHom (ZMod p)) C.g) d₀) Ω
          (ϕ.pullbackAlgHom (ZMod p) d₀ (hpϕ.xDenK_ne_zero_of_algebra (ZMod p))
            (hpϕ.rDenK_ne_zero_of_algebra (ZMod p))
            (ϕ.twistXRat_ne_C_of_xRat_ne_C hd₀ (hpϕ.xRat_ne_C_of_algebra (ZMod p))) (t w))) :
    let k := AlgebraicClosure (ZMod p)
    let F := HyperellipticField (ZMod p) (Polynomial.map (Int.castRingHom (ZMod p)) C.g) d₀
    let F₁ := HyperellipticField k (Polynomial.map (Int.castRingHom k) C.g) 1
    let _ : Algebra F F₁ := (baseChangeToOneHom C lam hlam).toRingHom.toAlgebra
    let f₁_k_hom : F₁ →ₐ[k] Ω := { f₁_to_Ω with commutes' := hf₁_k }
    let F_k : IntermediateField k Ω := f₁_k_hom.fieldRange
    let W₁ := (E.twistCurve (1 : k)).toAffine
    let w_to_Ω : W₁.FunctionField →ₐ[k] Ω :=
      f₁_k_hom.comp (ϕ.pullbackAlgHom k 1 (hpϕ.xDenK_ne_zero_of_algebra k)
        (hpϕ.rDenK_ne_zero_of_algebra k)
        (ϕ.twistXRat_ne_C_of_xRat_ne_C one_ne_zero (hpϕ.xRat_ne_C_of_algebra k)))
    let W_k : IntermediateField k Ω := w_to_Ω.fieldRange
    let Y_k : IntermediateField k Ω := IntermediateField.adjoin k (Set.range y_to_Ω)
    ∃ (hWY : W_k ≤ Y_k),
      let _ : Algebra W_k Y_k := (Subalgebra.inclusion hWY).toAlgebra
      W_k ≤ F_k ∧
      F_k = IntermediateField.adjoin k (Set.range (algebraMap F Ω)) ∧
      Module.finrank W_k Y_k = Module.finrank (E.twistCurve d₀).toAffine.FunctionField Y ∧
      IsGalois W_k Y_k ∧
      (∀ σ τ : Gal(Y_k/W_k), σ * τ = τ * σ) ∧
      (∀ Q : Place k Y_k, Place.ramificationIdx W_k Q = 1) := by
  intro k F F₁ instFF₁ f₁_k_hom F_k W₁ w_to_Ω W_k Y_k
  let W := (E.twistCurve d₀).toAffine
  let B_tw := TwistedBase W.FunctionField
  let e_B : B_tw ≃ₐ[ZMod p] W.FunctionField := twistedBaseEquiv (ZMod p) W.FunctionField
  let e_tw : B_tw ≃ₐ[ZMod p] W.FunctionField := e_B.trans t.symm
  let _ : Algebra B_tw Y := Algebra.compHom Y e_tw.toRingHom
  have _ : IsScalarTower (ZMod p) B_tw Y := isScalarTower_compHom_algEquiv e_tw
  obtain ⟨hcov_B, ⟨_⟩, hrank_B⟩ := isUnramifiedAbelianCover_equiv_gal_finrank e_tw hcov
  let b_to_Ω : B_tw →ₐ[ZMod p] Ω :=
    (IsScalarTower.toAlgHom (ZMod p) F Ω).comp
      ((ϕ.pullbackAlgHom (ZMod p) d₀ (hpϕ.xDenK_ne_zero_of_algebra (ZMod p))
        (hpϕ.rDenK_ne_zero_of_algebra (ZMod p))
        (ϕ.twistXRat_ne_C_of_xRat_ne_C hd₀ (hpϕ.xRat_ne_C_of_algebra (ZMod p)))).comp
          e_B.toAlgHom)
  let _ : Algebra B_tw Ω := b_to_Ω.toRingHom.toAlgebra
  have _ : IsScalarTower (ZMod p) B_tw Ω := isScalarTower_of_algHom b_to_Ω
  let _ : Algebra Y Ω := y_to_Ω.toRingHom.toAlgebra
  have _ : IsScalarTower (ZMod p) Y Ω := isScalarTower_of_algHom y_to_Ω
  have _ : IsScalarTower B_tw Y Ω := IsScalarTower.mk fun b y z ↦ by
    simp only [Algebra.smul_def, RingHom.algebraMap_toAlgebra]
    change y_to_Ω (algebraMap W.FunctionField Y (t.symm (e_B b)) * y) * z =
      b_to_Ω b * (y_to_Ω y * z)
    rw [map_mul, hy_compat (t.symm (e_B b)), t.apply_symm_apply]
    simp only [b_to_Ω, AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, IsScalarTower.coe_toAlgHom']
    rw [mul_assoc]
  have hcomm_bw : ∀ b : B_tw, algebraMap B_tw Ω b =
      w_to_Ω (ellipticBaseChangeToOneHom E lam hlam (e_B b)) := fun b ↦ by
    change algebraMap F Ω (ϕ.pullbackAlgHom (ZMod p) d₀ _ _ _ (e_B b)) =
      f₁_to_Ω (ϕ.pullbackAlgHom k 1 _ _ _ (ellipticBaseChangeToOneHom E lam hlam (e_B b)))
    rw [← baseChangeToOneHom_comp_pullbackAlgHom ϕ hpϕ hd₀ lam hlam (e_B b)]
    exact (f₁_to_Ω.commutes _).symm
  have hKbot_eq : IntermediateField.adjoin k (Set.range (algebraMap B_tw Ω)) = W_k := by
    have hfr := fieldRange_eq_adjoin_of_adjoin_top (ellipticBaseChangeToOneHom E lam hlam)
      w_to_Ω (fun w ↦ algebraMap B_tw Ω (e_B.symm w))
      (adjoin_ellipticBaseChangeToOneHom_eq_top E lam hlam)
      (fun w ↦ by simpa [e_B.apply_symm_apply] using (hcomm_bw (e_B.symm w)).symm)
    change W_k = _ at hfr
    rw [hfr, ← e_B.symm.surjective.range_comp (algebraMap B_tw Ω)]
    rfl
  have hFk_eq : F_k = IntermediateField.adjoin k (Set.range (algebraMap F Ω)) :=
    fieldRange_eq_adjoin_of_adjoin_top (baseChangeToOneHom C lam hlam) f₁_k_hom
      (algebraMap F Ω) (baseChangeToOneHom_adjoin_eq_top C lam hlam) (fun a ↦ f₁_to_Ω.commutes a)
  have hWk_le_Yk : W_k ≤ Y_k := by
    rw [← hKbot_eq]
    refine IntermediateField.adjoin_le_iff.mpr ?_
    rintro _ ⟨b, rfl⟩
    rw [IsScalarTower.algebraMap_apply B_tw Y Ω]
    exact IntermediateField.subset_adjoin k _ ⟨algebraMap B_tw Y b, rfl⟩
  have hWk_le_Fk : W_k ≤ F_k := by
    rintro _ ⟨z, rfl⟩
    exact ⟨ϕ.pullbackAlgHom k 1 (hpϕ.xDenK_ne_zero_of_algebra k)
      (hpϕ.rDenK_ne_zero_of_algebra k)
      (ϕ.twistXRat_ne_C_of_xRat_ne_C one_ne_zero (hpϕ.xRat_ne_C_of_algebra k)) z, rfl⟩
  have hce := constant_extension_galois_unramified (Ω := Ω) hcov_B
  dsimp only at hce
  obtain ⟨hrank_ce, hgal_ce, ⟨e_ce⟩, hunram_ce⟩ := hce
  let K_bot := IntermediateField.adjoin k (Set.range (algebraMap B_tw Ω))
  let L_top := IntermediateField.adjoin k (Set.range (algebraMap Y Ω))
  have hKbot_le_Ltop : K_bot ≤ L_top := IntermediateField.adjoin_le_iff.mpr (by
    rintro _ ⟨b, rfl⟩
    exact IntermediateField.subset_adjoin k _
      ⟨algebraMap B_tw Y b, by rw [← IsScalarTower.algebraMap_apply B_tw Y Ω]⟩)
  let _ : Algebra K_bot L_top := (Subalgebra.inclusion hKbot_le_Ltop).toAlgebra
  have hcomm_Kbot : ∀ σ τ : Gal(L_top/K_bot), σ * τ = τ * σ := fun σ τ ↦ by
    have _ : IsUnramifiedAbelianCover (ZMod p) B_tw Y := hcov_B
    apply e_ce.injective
    rw [map_mul, map_mul, hcov_B.comm]
  have hfin_Kbot : FiniteDimensional K_bot L_top := Module.finite_of_finrank_pos (by
    rw [hrank_ce]; have _ := hcov_B.finiteDimensional; exact Module.finrank_pos)
  let _ : Algebra W_k Y_k := (Subalgebra.inclusion hWk_le_Yk).toAlgebra
  obtain ⟨_, hgal_WY, hrank_WY, hcomm_WY, hunram_WY⟩ :=
    transfer_intermediateField_props hKbot_eq.symm rfl hWk_le_Yk hKbot_le_Ltop
      hfin_Kbot hgal_ce (Module.finrank B_tw Y) hrank_ce hcomm_Kbot hunram_ce
  exact ⟨hWk_le_Yk, hWk_le_Fk, hFk_eq, hrank_WY.trans hrank_B, hgal_WY, hcomm_WY, hunram_WY⟩

private theorem isUnramifiedAbelianCover_factor_of_finrank_eq
    {p : ℕ} [Fact p.Prime] {E : EllipticModelℤ} {C : HyperellipticCurveData}
    (hpC : C.HasGoodReductionAt p) {d₀ : ZMod p} (hd₀ : d₀ ≠ 0)
    [Fact (Irreducible (twistCurvePoly (ZMod p)
      (Polynomial.map (Int.castRingHom (ZMod p)) C.g) d₀))]
    {Ω : Type*} [Field Ω]
    [Algebra (HyperellipticField (ZMod p) (Polynomial.map (Int.castRingHom (ZMod p)) C.g) d₀) Ω]
    [Algebra (ZMod p) Ω]
    [IsScalarTower (ZMod p)
      (HyperellipticField (ZMod p) (Polynomial.map (Int.castRingHom (ZMod p)) C.g) d₀) Ω]
    [Algebra (AlgebraicClosure (ZMod p)) Ω]
    [IsScalarTower (ZMod p) (AlgebraicClosure (ZMod p)) Ω]
    (ϕ : OddMorphismData E C.g) (hpϕ : ϕ.HasGoodReductionAt p)
    (t : (E.twistCurve d₀).toAffine.FunctionField ≃ₐ[ZMod p]
      (E.twistCurve d₀).toAffine.FunctionField)
    (Y : Type*) [Field Y] [Algebra (ZMod p) Y]
    [Algebra (E.twistCurve d₀).toAffine.FunctionField Y]
    [IsScalarTower (ZMod p) (E.twistCurve d₀).toAffine.FunctionField Y]
    (hcov : IsUnramifiedAbelianCover (ZMod p) (E.twistCurve d₀).toAffine.FunctionField Y)
    (y_to_Ω : Y →ₐ[ZMod p] Ω)
    (hy_compat : ∀ w : (E.twistCurve d₀).toAffine.FunctionField,
      y_to_Ω (algebraMap (E.twistCurve d₀).toAffine.FunctionField Y w) =
        algebraMap (HyperellipticField (ZMod p) (Polynomial.map (Int.castRingHom (ZMod p)) C.g) d₀) Ω
          (ϕ.pullbackAlgHom (ZMod p) d₀ (hpϕ.xDenK_ne_zero_of_algebra (ZMod p))
            (hpϕ.rDenK_ne_zero_of_algebra (ZMod p))
            (ϕ.twistXRat_ne_C_of_xRat_ne_C hd₀ (hpϕ.xRat_ne_C_of_algebra (ZMod p))) (t w)))
    (hrank_Fk :
      let k := AlgebraicClosure (ZMod p)
      let F := HyperellipticField (ZMod p) (Polynomial.map (Int.castRingHom (ZMod p)) C.g) d₀
      let F_k : IntermediateField k Ω := IntermediateField.adjoin k (Set.range (algebraMap F Ω))
      let Y_k : IntermediateField k Ω := IntermediateField.adjoin k (Set.range y_to_Ω)
      let _ : Algebra F_k ↥(F_k ⊔ Y_k) := (Subalgebra.inclusion (le_sup_left : F_k ≤ F_k ⊔ Y_k)).toAlgebra
      Module.finrank F_k ↥(F_k ⊔ Y_k) =
        Module.finrank (E.twistCurve d₀).toAffine.FunctionField Y) :
    let F := HyperellipticField (ZMod p) (Polynomial.map (Int.castRingHom (ZMod p)) C.g) d₀
    let X : IntermediateField F Ω := IntermediateField.adjoin F (Set.range y_to_Ω)
    IsUnramifiedAbelianCover (ZMod p) F ↥X ∧
      Module.finrank F ↥X = Module.finrank (E.twistCurve d₀).toAffine.FunctionField Y := by
  intro F X
  let k := AlgebraicClosure (ZMod p)
  let W := (E.twistCurve d₀).toAffine
  let B_tw := TwistedBase W.FunctionField
  let e_B : B_tw ≃ₐ[ZMod p] W.FunctionField := twistedBaseEquiv (ZMod p) W.FunctionField
  let e_tw : B_tw ≃ₐ[ZMod p] W.FunctionField := e_B.trans t.symm
  let _ : Algebra B_tw Y := Algebra.compHom Y e_tw.toRingHom
  have _ : IsScalarTower (ZMod p) B_tw Y := isScalarTower_compHom_algEquiv e_tw
  obtain ⟨hcov_B, ⟨_⟩, hrank_B⟩ := isUnramifiedAbelianCover_equiv_gal_finrank e_tw hcov
  let b_to_F : B_tw →ₐ[ZMod p] F :=
    (ϕ.pullbackAlgHom (ZMod p) d₀ (hpϕ.xDenK_ne_zero_of_algebra (ZMod p))
      (hpϕ.rDenK_ne_zero_of_algebra (ZMod p))
      (ϕ.twistXRat_ne_C_of_xRat_ne_C hd₀ (hpϕ.xRat_ne_C_of_algebra (ZMod p)))).comp e_B.toAlgHom
  let _ : Algebra B_tw F := b_to_F.toRingHom.toAlgebra
  have _ : IsScalarTower (ZMod p) B_tw F := isScalarTower_of_algHom b_to_F
  let _ : Algebra B_tw Ω := RingHom.toAlgebra ((algebraMap F Ω).comp (algebraMap B_tw F))
  have _ : IsScalarTower B_tw F Ω := IsScalarTower.mk fun b f z ↦ by
    simp only [Algebra.smul_def, RingHom.algebraMap_toAlgebra, RingHom.comp_apply, map_mul, mul_assoc]
  let y_to_BΩ : Y →ₐ[B_tw] Ω :=
    { y_to_Ω with
      commutes' := fun b ↦ by
        change y_to_Ω (algebraMap W.FunctionField Y (t.symm (e_B b))) = algebraMap F Ω (b_to_F b)
        rw [hy_compat (t.symm (e_B b)), t.apply_symm_apply]; rfl }
  have _ : FiniteDimensional W.FunctionField Y := hcov.finiteDimensional
  have _ : FiniteDimensional B_tw Y := hcov_B.finiteDimensional
  obtain ⟨hX_fin, hX_le⟩ := finrank_adjoin_range_le (B := B_tw) (Y := Y) (F := F) (Ω := Ω) y_to_BΩ
  let F_k : IntermediateField k Ω := IntermediateField.adjoin k (Set.range (algebraMap F Ω))
  let Y_k : IntermediateField k Ω := IntermediateField.adjoin k (Set.range y_to_Ω)
  let _ : Algebra F F_k :=
    (AlgHom.codRestrict (IsScalarTower.toAlgHom (ZMod p) F Ω)
      (F_k.toSubalgebra.restrictScalars (ZMod p)) fun a ↦
        IntermediateField.subset_adjoin k _ ⟨a, rfl⟩).toAlgebra
  have _ : IsScalarTower F F_k Ω := IsScalarTower.mk fun a f z ↦ by
    simp only [Algebra.smul_def]
    change (algebraMap F Ω a * (f : Ω)) * z = algebraMap F Ω a * ((f : Ω) * z)
    rw [mul_assoc]
  let X_k : IntermediateField F_k Ω := IntermediateField.adjoin F_k (X : Set Ω)
  have hS_sub : Set.range y_to_Ω ⊆ (F_k ⊔ Y_k : IntermediateField k Ω) := fun _ hy ↦
    (le_sup_right : Y_k ≤ F_k ⊔ Y_k) (IntermediateField.subset_adjoin k _ hy)
  have hset_eq : (X_k : Set Ω) = ((F_k ⊔ Y_k : IntermediateField k Ω) : Set Ω) :=
    adjoin_baseChange_eq_sup (Set.range y_to_Ω) hS_sub
  let _ : Algebra F_k ↥(F_k ⊔ Y_k) := (Subalgebra.inclusion (le_sup_left : F_k ≤ F_k ⊔ Y_k)).toAlgebra
  have hrank_Xk_eq : Module.finrank F_k ↥X_k = Module.finrank W.FunctionField Y := by
    rw [finrank_sub_algEquiv_of_set_eq F_k (F_k ⊔ Y_k) le_sup_left X_k hset_eq]
    exact hrank_Fk
  have hXk_le_X : Module.finrank F_k ↥X_k ≤ Module.finrank F ↥X :=
    @finrank_adjoin_baseChange_le F F_k Ω _ _ _ _ _ _ ‹IsScalarTower F F_k Ω› X _
  have hX_le' : Module.finrank F ↥X ≤ Module.finrank W.FunctionField Y := by
    rw [← (IntermediateField.equivOfEq rfl :
      IntermediateField.adjoin F (Set.range y_to_BΩ) ≃ₐ[F] X).toLinearEquiv.finrank_eq, ← hrank_B]
    exact hX_le
  have hrank_X_eq : Module.finrank F ↥X = Module.finrank W.FunctionField Y := by omega
  have hdeg_pos : 0 < (C.polyK (ZMod p)).natDegree := by
    rw [hpC.natDegree_polyK_zmod]; rcases C.deg_range with h | h <;> omega
  have hF_ic : IsIntegrallyClosedIn (ZMod p) F :=
    HyperellipticField.isIntegrallyClosedIn hpC.two_ne_zero hpC.2.2.2 hdeg_pos hd₀
  have hX_ic : IsIntegrallyClosedIn (ZMod p) ↥X :=
    isIntegrallyClosedIn_of_baseChange_finrank hF_ic X (hrank_Xk_eq.trans hrank_X_eq.symm)
  let _ : Algebra B_tw ↥X := Algebra.compHom ↥X (algebraMap B_tw F)
  have _ : IsScalarTower (ZMod p) F ↥X := IsScalarTower.mk fun c f x ↦ Subtype.ext (by
    simp only [Algebra.smul_def, X.coe_mul]
    change algebraMap F Ω (algebraMap (ZMod p) F c * f) * (x : Ω) =
      algebraMap ↥X Ω (algebraMap (ZMod p) ↥X c) * (algebraMap F Ω f * (x : Ω))
    rw [map_mul, ← IsScalarTower.algebraMap_apply (ZMod p) F Ω,
      ← IsScalarTower.algebraMap_apply (ZMod p) ↥X Ω, mul_assoc])
  have hc_bw : ∀ c : ZMod p, algebraMap B_tw Ω (algebraMap (ZMod p) B_tw c) = algebraMap (ZMod p) Ω c :=
    fun c ↦ by
      change algebraMap F Ω (algebraMap B_tw F (algebraMap (ZMod p) B_tw c)) = algebraMap (ZMod p) Ω c
      rw [← IsScalarTower.algebraMap_apply (ZMod p) B_tw F, ← IsScalarTower.algebraMap_apply (ZMod p) F Ω]
  have _ : IsScalarTower (ZMod p) B_tw ↥X := IsScalarTower.mk fun c b x ↦ Subtype.ext (by
    simp only [Algebra.smul_def, X.coe_mul]
    change algebraMap B_tw Ω (algebraMap (ZMod p) B_tw c * b) * (x : Ω) =
      algebraMap (ZMod p) Ω c * (algebraMap B_tw Ω b * (x : Ω))
    rw [map_mul, hc_bw c, mul_assoc])
  have _ : IsScalarTower B_tw F ↥X := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  let y_to_X : Y →ₐ[B_tw] ↥X :=
    { toFun := fun y ↦ ⟨y_to_BΩ y, IntermediateField.subset_adjoin F _ ⟨y, rfl⟩⟩
      map_one' := Subtype.ext (map_one y_to_BΩ), map_mul' := fun a b ↦ Subtype.ext (map_mul y_to_BΩ a b)
      map_zero' := Subtype.ext (map_zero y_to_BΩ), map_add' := fun a b ↦ Subtype.ext (map_add y_to_BΩ a b)
      commutes' := fun b ↦ Subtype.ext (y_to_BΩ.commutes b) }
  let _ : Algebra Y ↥X := y_to_X.toRingHom.toAlgebra
  have _ : IsScalarTower (ZMod p) Y ↥X := IsScalarTower.mk fun c y x ↦ Subtype.ext (by
    simp only [Algebra.smul_def, X.coe_mul, RingHom.algebraMap_toAlgebra]
    change y_to_Ω (algebraMap (ZMod p) Y c * y) * (x : Ω) = algebraMap (ZMod p) Ω c * (y_to_Ω y * (x : Ω))
    rw [map_mul, y_to_Ω.commutes, mul_assoc])
  have _ : IsScalarTower B_tw Y ↥X := IsScalarTower.mk fun b y x ↦ Subtype.ext (by
    simp only [Algebra.smul_def, RingHom.algebraMap_toAlgebra, X.coe_mul]
    change y_to_Ω (algebraMap B_tw Y b * y) * (x : Ω) = algebraMap B_tw Ω b * (y_to_Ω y * (x : Ω))
    rw [map_mul]; change y_to_BΩ (algebraMap B_tw Y b) * y_to_Ω y * (x : Ω) = _
    rw [y_to_BΩ.commutes, mul_assoc])
  have _ : Algebra.IsAlgebraic F ↥X := Algebra.IsAlgebraic.of_finite F ↥X
  have hgen : Algebra.adjoin F (Set.range (algebraMap Y ↥X)) = ⊤ :=
    algebra_adjoin_range_eq_top_of_adjoin y_to_BΩ X rfl (fun _ ↦ rfl)
  exact ⟨pullbackCompositum_isUnramifiedAbelianCover hcov_B HyperellipticField.isFunctionField hF_ic
    hX_ic hgen, hrank_X_eq⟩

end PullbackCoverFactoring

section Lemma41EmbedHelpers

private theorem coprime_p_no_degree_p_subcover
    {p : ℕ} [Fact p.Prime] {A Ω : Type*} [Field A] [Field Ω] [Algebra A Ω]
    {K_k M_k : IntermediateField A Ω}
    [Algebra K_k M_k] [FiniteDimensional K_k M_k]
    (hcop : Nat.Coprime (Module.finrank K_k M_k) p) :
    ∀ N : IntermediateField K_k M_k, Module.finrank K_k N ≠ p := by
  intro N hrank
  have _ : Module.Free K_k N := Module.Free.of_divisionRing K_k N
  have _ : Module.Free N M_k := Module.Free.of_divisionRing N M_k
  have _ : FiniteDimensional K_k N := FiniteDimensional.left K_k N M_k
  have _ : FiniteDimensional N M_k := FiniteDimensional.right K_k N M_k
  have hdvd : Module.finrank K_k N ∣ Module.finrank K_k M_k := by
    rw [← Module.finrank_mul_finrank K_k N M_k]
    exact dvd_mul_right _ _
  rw [hrank] at hdvd
  exact (Fact.out : p.Prime).ne_one (Nat.dvd_one.mp (hcop ▸ Nat.dvd_gcd hdvd dvd_rfl))

private def intermediateFieldEquivOfEq
    {k Ω : Type*} [Field k] [Field Ω] [Algebra k Ω]
    {A B : IntermediateField k Ω} (h : A = B) :
    A ≃ₐ[k] B :=
  { toFun := fun ⟨x, hx⟩ ↦ ⟨x, h ▸ hx⟩
    invFun := fun ⟨x, hx⟩ ↦ ⟨x, h.symm ▸ hx⟩
    left_inv := fun ⟨_, _⟩ ↦ rfl
    right_inv := fun ⟨_, _⟩ ↦ rfl
    map_add' := fun _ _ ↦ rfl
    map_mul' := fun _ _ ↦ rfl
    commutes' := fun _ ↦ rfl }

private theorem finrank_sub_dvd_of_intermediate
    {p d : ℕ} {k Ω : Type*} [Field k] [Field Ω] [Algebra k Ω]
    (F_k Y_k K₀ : IntermediateField k Ω)
    (hFK₀ : F_k ≤ K₀) (hK₀L : K₀ ≤ F_k ⊔ Y_k)
    (hd_pos : 0 < d)
    (hstep1 : let _ : Algebra F_k ↥(F_k ⊔ Y_k) :=
        (Subalgebra.inclusion (le_sup_left : F_k ≤ F_k ⊔ Y_k)).toAlgebra
      Module.finrank F_k ↥(F_k ⊔ Y_k) = d)
    (hK₀_p : let _ : Algebra F_k K₀ := (Subalgebra.inclusion hFK₀).toAlgebra
      Module.finrank F_k K₀ = p) :
    p ∣ d := by
  let _ : Algebra F_k ↥(F_k ⊔ Y_k) :=
    (Subalgebra.inclusion (le_sup_left : F_k ≤ F_k ⊔ Y_k)).toAlgebra
  let _ : Algebra F_k K₀ := (Subalgebra.inclusion hFK₀).toAlgebra
  let _ : Algebra K₀ ↥(F_k ⊔ Y_k) := (Subalgebra.inclusion hK₀L).toAlgebra
  have _ : IsScalarTower F_k K₀ ↥(F_k ⊔ Y_k) := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have _ : Module.Free F_k ↥(F_k ⊔ Y_k) := Module.Free.of_divisionRing F_k ↥(F_k ⊔ Y_k)
  have _ : FiniteDimensional F_k ↥(F_k ⊔ Y_k) := Module.finite_of_finrank_pos (hstep1.symm ▸ hd_pos)
  have _ : Module.Free F_k K₀ := Module.Free.of_divisionRing F_k K₀
  have _ : Module.Free K₀ ↥(F_k ⊔ Y_k) := Module.Free.of_divisionRing K₀ ↥(F_k ⊔ Y_k)
  have _ : FiniteDimensional F_k K₀ := FiniteDimensional.left F_k K₀ ↥(F_k ⊔ Y_k)
  have _ : FiniteDimensional K₀ ↥(F_k ⊔ Y_k) := FiniteDimensional.right F_k K₀ ↥(F_k ⊔ Y_k)
  rw [← hstep1, ← Module.finrank_mul_finrank F_k K₀ ↥(F_k ⊔ Y_k), hK₀_p]
  exact dvd_mul_right _ _

private theorem coprime_p_no_degree_p_subcover_of_compat
    {p : ℕ} [Fact p.Prime] {k Ω : Type*} [Field k] [Field Ω] [Algebra k Ω]
    {W_k Y_k F_k : IntermediateField k Ω} {d : ℕ} (hd_pos : 0 < d) (hcop : Nat.Coprime d p)
    (hWY : W_k ≤ Y_k)
    (hrank : let _ := (Subalgebra.inclusion hWY).toAlgebra; Module.finrank W_k Y_k = d) :
    ∀ (_hWY' : W_k ≤ Y_k) [Algebra W_k Y_k],
      (∀ w : W_k, (algebraMap W_k Y_k w : Ω) = (w : Ω)) →
      ∀ K₀ : IntermediateField W_k Y_k,
        Module.finrank W_k K₀ = p → ¬ (∀ x : K₀, ((x : Y_k) : Ω) ∈ F_k) := by
  intro _ instWY hcompatWY K₀ hK₀ _
  have h_eq : instWY = (Subalgebra.inclusion hWY).toAlgebra :=
    Algebra.algebra_ext instWY _ fun w ↦ Subtype.ext (hcompatWY w)
  subst h_eq
  let _ : Algebra W_k Y_k := (Subalgebra.inclusion hWY).toAlgebra
  have _ : FiniteDimensional W_k Y_k := Module.finite_of_finrank_pos (hrank.symm ▸ hd_pos)
  exact coprime_p_no_degree_p_subcover (hrank ▸ hcop) K₀ hK₀

private theorem step1_finrank_of_eq
    (H : HypothesesH0ToH2) {p : ℕ} [Fact p.Prime] (_hp₀ : H.P₀ ≤ p)
    {d₀ : ZMod p} (_hd₀ : d₀ ≠ 0)
    {Ω : Type*} [Field Ω]
    [Algebra (HyperellipticField (ZMod p) (Polynomial.map (Int.castRingHom (ZMod p)) H.C.g) d₀) Ω]
    [Algebra (AlgebraicClosure (ZMod p)) Ω]
    (ϕ : OddMorphismData H.E H.C.g) (hpϕ : ϕ.HasGoodReductionAt p)
    (d : ℕ)
    (h_kill :
      let k := AlgebraicClosure (ZMod p)
      have _ : Fact (Irreducible (twistCurvePoly k
        (Polynomial.map (Int.castRingHom k) H.C.g) 1)) :=
        ⟨hyperelliptic_good_irreducible_one_k H.C hpϕ.curve_good⟩
      have _ : (H.E.twistCurve (1 : k)).IsElliptic := by
        have _ := isElliptic_of_goodReduction_algebra H.E hpϕ.elliptic_good k
        exact isElliptic_twist_of_isElliptic H.E one_ne_zero
      ∀ (ℓ : ℕ), Nat.Prime ℓ → ℓ ∣ d →
        ∀ f D T z, KummerTorsionWitness ϕ hpϕ ℓ f D T z → False)
    (lam : (AlgebraicClosure (ZMod p))ˣ)
    (hlam : (1 : AlgebraicClosure (ZMod p)) * (lam : AlgebraicClosure (ZMod p)) ^ 2 =
      algebraMap (ZMod p) (AlgebraicClosure (ZMod p)) d₀)
    (f₁_to_Ω :
      let k := AlgebraicClosure (ZMod p)
      let F := HyperellipticField (ZMod p) (Polynomial.map (Int.castRingHom (ZMod p)) H.C.g) d₀
      let F₁ := HyperellipticField k (Polynomial.map (Int.castRingHom k) H.C.g) 1
      let _ : Algebra F F₁ := (baseChangeToOneHom H.C lam hlam).toRingHom.toAlgebra
      F₁ →ₐ[F] Ω)
    (_hf₁_k : ∀ c : AlgebraicClosure (ZMod p),
      f₁_to_Ω (algebraMap (AlgebraicClosure (ZMod p)) _ c) =
        algebraMap (AlgebraicClosure (ZMod p)) Ω c)
    (W_k Y_k F_k : IntermediateField (AlgebraicClosure (ZMod p)) Ω)
    (W' Y' F' : IntermediateField (AlgebraicClosure (ZMod p)) Ω)
    (hW_eq : W_k = W') (hY_eq : Y_k = Y') (hF_eq : F_k = F')
    (hWY' : W' ≤ Y') (hWF' : W' ≤ F')
    (hfin' : let _ : Algebra W' Y' := (Subalgebra.inclusion hWY').toAlgebra; FiniteDimensional W' Y')
    (hgal' : let _ : Algebra W' Y' := (Subalgebra.inclusion hWY').toAlgebra; IsGalois W' Y')
    (hrank' : let _ : Algebra W' Y' := (Subalgebra.inclusion hWY').toAlgebra; Module.finrank W' Y' = d)
    (hcomm' : let _ : Algebra W' Y' := (Subalgebra.inclusion hWY').toAlgebra
      ∀ σ τ : Gal(Y'/W'), σ * τ = τ * σ)
    (hunram' : let _ : Algebra W' Y' := (Subalgebra.inclusion hWY').toAlgebra
      ∀ Q : Place (AlgebraicClosure (ZMod p)) Y', Place.ramificationIdx W' Q = 1)
    (eW' :
      let k := AlgebraicClosure (ZMod p)
      have _ : (H.E.twistCurve (1 : k)).IsElliptic := by
        have _ := isElliptic_of_goodReduction_algebra H.E hpϕ.elliptic_good k
        exact isElliptic_twist_of_isElliptic H.E one_ne_zero
      (H.E.twistCurve (1 : k)).toAffine.FunctionField ≃ₐ[k] W')
    (eF' :
      let k := AlgebraicClosure (ZMod p)
      HyperellipticField k (Polynomial.map (Int.castRingHom k) H.C.g) 1 ≃ₐ[k] F')
    (hcompat' :
      let k := AlgebraicClosure (ZMod p)
      have _ : Fact (Irreducible (twistCurvePoly k
        (Polynomial.map (Int.castRingHom k) H.C.g) 1)) :=
        ⟨hyperelliptic_good_irreducible_one_k H.C hpϕ.curve_good⟩
      have _ : (H.E.twistCurve (1 : k)).IsElliptic := by
        have _ := isElliptic_of_goodReduction_algebra H.E hpϕ.elliptic_good k
        exact isElliptic_twist_of_isElliptic H.E one_ne_zero
      ∀ w : (H.E.twistCurve (1 : k)).toAffine.FunctionField,
        (eW' w : Ω) = (eF' (pullbackOneAlgHom ϕ hpϕ w) : Ω))
    (hp_disj : ∀ (_hWY : W_k ≤ Y_k) [Algebra W_k Y_k],
      (∀ w : W_k, (algebraMap W_k Y_k w : Ω) = (w : Ω)) →
      ∀ K₀ : IntermediateField W_k Y_k,
        Module.finrank W_k K₀ = p → ¬ (∀ x : K₀, ((x : Y_k) : Ω) ∈ F_k)) :
    let _ : Algebra F' ↥(F' ⊔ Y') := (Subalgebra.inclusion (le_sup_left : F' ≤ F' ⊔ Y')).toAlgebra
    Module.finrank F' ↥(F' ⊔ Y') = d := by
  subst hW_eq hY_eq hF_eq
  let k := AlgebraicClosure (ZMod p)
  have _ : Fact (Irreducible (twistCurvePoly k (Polynomial.map (Int.castRingHom k) H.C.g) 1)) :=
    ⟨hyperelliptic_good_irreducible_one_k H.C hpϕ.curve_good⟩
  have _ : (H.E.twistCurve (1 : k)).IsElliptic := by
    have _ := isElliptic_of_goodReduction_algebra H.E hpϕ.elliptic_good k
    exact isElliptic_twist_of_isElliptic H.E one_ne_zero
  let _ : Algebra W_k Y_k := (Subalgebra.inclusion hWY').toAlgebra
  have _ : IsScalarTower k W_k Y_k := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have _ : FiniteDimensional W_k Y_k := hfin'
  let _ : Algebra F_k ↥(F_k ⊔ Y_k) := (Subalgebra.inclusion (le_sup_left : F_k ≤ F_k ⊔ Y_k)).toAlgebra
  have h1 := no_collapse_step1 ϕ hpϕ W_k Y_k F_k (fun _ ↦ rfl) hWF' hcomm' hunram'
    eW' eF' hcompat' (fun ℓ hℓ hdvd ↦ h_kill ℓ hℓ (hrank' ▸ hdvd))
    (hp_disj hWY' (fun _ ↦ rfl))
  exact h1.trans hrank'

private theorem transfer_sup_finrank
    {k Ω : Type*} [Field k] [Field Ω] [Algebra k Ω]
    {F Y F' Y' : IntermediateField k Ω}
    (hF : F = F') (hY : Y = Y') (d : ℕ)
    (h : let _ : Algebra F ↥(F ⊔ Y) := (Subalgebra.inclusion (le_sup_left : F ≤ F ⊔ Y)).toAlgebra
      Module.finrank F ↥(F ⊔ Y) = d) :
    let _ : Algebra F' ↥(F' ⊔ Y') := (Subalgebra.inclusion (le_sup_left : F' ≤ F' ⊔ Y')).toAlgebra
    Module.finrank F' ↥(F' ⊔ Y') = d := by
  subst hF hY
  exact h

private theorem transfer_pair_sup_finrank
    {k Ω : Type*} [Field k] [Field Ω] [Algebra k Ω]
    {F Y₁ Y₂ F' Y₁' Y₂' : IntermediateField k Ω}
    (hF : F = F') (hY₁ : Y₁ = Y₁') (hY₂ : Y₂ = Y₂') (d : ℕ)
    (h : let _ : Algebra F ↥((F ⊔ Y₁) ⊔ (F ⊔ Y₂)) :=
        (Subalgebra.inclusion (le_sup_left.trans le_sup_left : F ≤ (F ⊔ Y₁) ⊔ (F ⊔ Y₂))).toAlgebra
      Module.finrank F ↥((F ⊔ Y₁) ⊔ (F ⊔ Y₂)) = d) :
    let _ : Algebra F' ↥((F' ⊔ Y₁') ⊔ (F' ⊔ Y₂')) :=
        (Subalgebra.inclusion (le_sup_left.trans le_sup_left : F' ≤ (F' ⊔ Y₁') ⊔ (F' ⊔ Y₂'))).toAlgebra
    Module.finrank F' ↥((F' ⊔ Y₁') ⊔ (F' ⊔ Y₂')) = d := by
  subst hF hY₁ hY₂
  exact h

private theorem lemma_4_1_single_of_embed_p_disjoint
    (H : HypothesesH0ToH2) {p : ℕ} [Fact p.Prime] (_hp₀ : H.P₀ ≤ p)
    {d₀ : ZMod p} (hd₀ : d₀ ≠ 0)
    [Fact (Irreducible (twistCurvePoly (ZMod p)
      (Polynomial.map (Int.castRingHom (ZMod p)) H.C.g) d₀))]
    {Ω : Type*} [Field Ω]
    [Algebra (HyperellipticField (ZMod p) (Polynomial.map (Int.castRingHom (ZMod p)) H.C.g) d₀) Ω]
    [Algebra (ZMod p) Ω]
    [IsScalarTower (ZMod p)
      (HyperellipticField (ZMod p) (Polynomial.map (Int.castRingHom (ZMod p)) H.C.g) d₀) Ω]
    (ϕ : OddMorphismData H.E H.C.g) (hpϕ : ϕ.HasGoodReductionAt p)
    (t : (H.E.twistCurve d₀).toAffine.FunctionField ≃ₐ[ZMod p]
      (H.E.twistCurve d₀).toAffine.FunctionField)
    (Y : Type*) [Field Y] [Algebra (ZMod p) Y]
    [Algebra (H.E.twistCurve d₀).toAffine.FunctionField Y]
    [IsScalarTower (ZMod p) (H.E.twistCurve d₀).toAffine.FunctionField Y]
    (hcov : IsUnramifiedAbelianCover (ZMod p) (H.E.twistCurve d₀).toAffine.FunctionField Y)
    (h_kill :
      let k := AlgebraicClosure (ZMod p)
      have _ : Fact (Irreducible (twistCurvePoly k
        (Polynomial.map (Int.castRingHom k) H.C.g) 1)) :=
        ⟨hyperelliptic_good_irreducible_one_k H.C hpϕ.curve_good⟩
      have _ : (H.E.twistCurve (1 : k)).IsElliptic := by
        have _ := isElliptic_of_goodReduction_algebra H.E hpϕ.elliptic_good k
        exact isElliptic_twist_of_isElliptic H.E one_ne_zero
      ∀ (ℓ : ℕ), Nat.Prime ℓ → ℓ ∣ Module.finrank (H.E.twistCurve d₀).toAffine.FunctionField Y →
        ∀ f D T z, KummerTorsionWitness ϕ hpϕ ℓ f D T z → False)
    (y_to_Ω : Y →ₐ[ZMod p] Ω)
    (hy_compat : ∀ w : (H.E.twistCurve d₀).toAffine.FunctionField,
      y_to_Ω (algebraMap (H.E.twistCurve d₀).toAffine.FunctionField Y w) =
        algebraMap (HyperellipticField (ZMod p) (Polynomial.map (Int.castRingHom (ZMod p)) H.C.g) d₀) Ω
          (ϕ.pullbackAlgHom (ZMod p) d₀ (hpϕ.xDenK_ne_zero_of_algebra (ZMod p))
            (hpϕ.rDenK_ne_zero_of_algebra (ZMod p))
            (ϕ.twistXRat_ne_C_of_xRat_ne_C hd₀ (hpϕ.xRat_ne_C_of_algebra (ZMod p))) (t w)))
    (lam : (AlgebraicClosure (ZMod p))ˣ)
    (hlam : (1 : AlgebraicClosure (ZMod p)) * (lam : AlgebraicClosure (ZMod p)) ^ 2 =
      algebraMap (ZMod p) (AlgebraicClosure (ZMod p)) d₀)
    [Algebra (AlgebraicClosure (ZMod p)) Ω]
    [IsScalarTower (ZMod p) (AlgebraicClosure (ZMod p)) Ω]
    (f₁_to_Ω :
      let k := AlgebraicClosure (ZMod p)
      let F := HyperellipticField (ZMod p) (Polynomial.map (Int.castRingHom (ZMod p)) H.C.g) d₀
      let F₁ := HyperellipticField k (Polynomial.map (Int.castRingHom k) H.C.g) 1
      let _ : Algebra F F₁ := (baseChangeToOneHom H.C lam hlam).toRingHom.toAlgebra
      F₁ →ₐ[F] Ω)
    (hf₁_k : ∀ c : AlgebraicClosure (ZMod p),
      f₁_to_Ω (algebraMap (AlgebraicClosure (ZMod p)) _ c) =
        algebraMap (AlgebraicClosure (ZMod p)) Ω c)
    (W_k Y_k F_k : IntermediateField (AlgebraicClosure (ZMod p)) Ω)
    (hWk_eq : W_k =
      (let k := AlgebraicClosure (ZMod p)
       have _ : Fact (Irreducible (twistCurvePoly k (Polynomial.map (Int.castRingHom k) H.C.g) 1)) :=
         ⟨hyperelliptic_good_irreducible_one_k H.C hpϕ.curve_good⟩
       let F := HyperellipticField (ZMod p) (Polynomial.map (Int.castRingHom (ZMod p)) H.C.g) d₀
       let F₁ := HyperellipticField k (Polynomial.map (Int.castRingHom k) H.C.g) 1
       let _ : Algebra F F₁ := (baseChangeToOneHom H.C lam hlam).toRingHom.toAlgebra
       let f₁_k_hom : F₁ →ₐ[k] Ω := { f₁_to_Ω with commutes' := hf₁_k }
       (f₁_k_hom.comp (pullbackOneAlgHom ϕ hpϕ)).fieldRange))
    (hYk_eq : Y_k = IntermediateField.adjoin (AlgebraicClosure (ZMod p)) (Set.range y_to_Ω))
    (hFk_eq : F_k = IntermediateField.adjoin (AlgebraicClosure (ZMod p))
      (Set.range (algebraMap (HyperellipticField (ZMod p)
        (Polynomial.map (Int.castRingHom (ZMod p)) H.C.g) d₀) Ω)))
    (hp_disj : ∀ (_hWY : W_k ≤ Y_k) [Algebra W_k Y_k],
      (∀ w : W_k, (algebraMap W_k Y_k w : Ω) = (w : Ω)) →
      ∀ K₀ : IntermediateField W_k Y_k,
        Module.finrank W_k K₀ = p → ¬ (∀ x : K₀, ((x : Y_k) : Ω) ∈ F_k)) :
    let F := HyperellipticField (ZMod p) (Polynomial.map (Int.castRingHom (ZMod p)) H.C.g) d₀
    let X : IntermediateField F Ω := IntermediateField.adjoin F (Set.range y_to_Ω)
    IsUnramifiedAbelianCover (ZMod p) F ↥X ∧
      Module.finrank F ↥X = Module.finrank (H.E.twistCurve d₀).toAffine.FunctionField Y := by
  intro F X
  let k := AlgebraicClosure (ZMod p)
  have _ : Fact (Irreducible (twistCurvePoly k (Polynomial.map (Int.castRingHom k) H.C.g) 1)) :=
    ⟨hyperelliptic_good_irreducible_one_k H.C hpϕ.curve_good⟩
  have _ : (H.E.twistCurve (1 : k)).IsElliptic := by
    have _ := isElliptic_of_goodReduction_algebra H.E hpϕ.elliptic_good k
    exact isElliptic_twist_of_isElliptic H.E one_ne_zero
  let F₁ := HyperellipticField k (Polynomial.map (Int.castRingHom k) H.C.g) 1
  let _ : Algebra F F₁ := (baseChangeToOneHom H.C lam hlam).toRingHom.toAlgebra
  let f₁_k_hom : F₁ →ₐ[k] Ω := { f₁_to_Ω with commutes' := hf₁_k }
  let W₁ := (H.E.twistCurve (1 : k)).toAffine
  let w_to_Ω : W₁.FunctionField →ₐ[k] Ω :=
    f₁_k_hom.comp (ϕ.pullbackAlgHom k 1 (hpϕ.xDenK_ne_zero_of_algebra k)
      (hpϕ.rDenK_ne_zero_of_algebra k)
      (ϕ.twistXRat_ne_C_of_xRat_ne_C one_ne_zero (hpϕ.xRat_ne_C_of_algebra k)))
  obtain ⟨hWY', hWk_le_Fk', hFk_fr, hrank_WY', hgal_WY', hcomm_WY', hunram_WY'⟩ :=
    constant_extension_pullback_unramified hd₀ lam hlam f₁_to_Ω hf₁_k ϕ hpϕ t Y hcov y_to_Ω hy_compat
  have hWY : W_k ≤ Y_k := by rw [hWk_eq, hYk_eq]; exact hWY'
  let _ : Algebra W_k Y_k := (Subalgebra.inclusion hWY).toAlgebra
  have _ : IsScalarTower k W_k Y_k := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have hfin_WY' : let _ : Algebra w_to_Ω.fieldRange (IntermediateField.adjoin k (Set.range y_to_Ω)) :=
        (Subalgebra.inclusion hWY').toAlgebra
      FiniteDimensional w_to_Ω.fieldRange (IntermediateField.adjoin k (Set.range y_to_Ω)) := by
    let _ : Algebra w_to_Ω.fieldRange (IntermediateField.adjoin k (Set.range y_to_Ω)) :=
      (Subalgebra.inclusion hWY').toAlgebra
    exact Module.finite_of_finrank_pos (by
      rw [hrank_WY']; have _ := hcov.finiteDimensional; exact Module.finrank_pos)
  obtain ⟨hfin_WY, _, hrank_WY, hcomm_WY, hunram_WY⟩ :=
    transfer_intermediateField_props hWk_eq hYk_eq hWY hWY' hfin_WY' hgal_WY'
      (Module.finrank (H.E.twistCurve d₀).toAffine.FunctionField Y) hrank_WY' hcomm_WY' hunram_WY'
  have _ : FiniteDimensional W_k Y_k := hfin_WY
  have hWk_le_Fk : W_k ≤ F_k := by
    rw [hWk_eq, hFk_eq, ← hFk_fr]; exact hWk_le_Fk'
  let eW : W₁.FunctionField ≃ₐ[k] W_k :=
    w_to_Ω.equivFieldRange.trans (intermediateFieldEquivOfEq hWk_eq.symm)
  let eF : F₁ ≃ₐ[k] F_k :=
    f₁_k_hom.equivFieldRange.trans (intermediateFieldEquivOfEq (hFk_fr.trans hFk_eq.symm))
  have hcompat : ∀ w : W₁.FunctionField, (eW w : Ω) =
      (eF (ϕ.pullbackAlgHom k 1 (hpϕ.xDenK_ne_zero_of_algebra k)
        (hpϕ.rDenK_ne_zero_of_algebra k)
        (ϕ.twistXRat_ne_C_of_xRat_ne_C one_ne_zero (hpϕ.xRat_ne_C_of_algebra k)) w) : Ω) :=
    fun _ ↦ rfl
  let _ : Algebra F_k ↥(F_k ⊔ Y_k) := (Subalgebra.inclusion (le_sup_left : F_k ≤ F_k ⊔ Y_k)).toAlgebra
  have hrank_step1 : Module.finrank F_k ↥(F_k ⊔ Y_k) = Module.finrank W_k Y_k :=
    no_collapse_step1 ϕ hpϕ W_k Y_k F_k (fun _ ↦ rfl) hWk_le_Fk hcomm_WY hunram_WY
      eW eF hcompat (fun ℓ hℓ hdvd ↦ h_kill ℓ hℓ (hrank_WY ▸ hdvd))
      (hp_disj hWY (fun _ ↦ rfl))
  let F_k' := IntermediateField.adjoin k (Set.range (algebraMap F Ω))
  let Y_k' := IntermediateField.adjoin k (Set.range y_to_Ω)
  let _ : Algebra F_k' ↥(F_k' ⊔ Y_k') := (Subalgebra.inclusion (le_sup_left : F_k' ≤ F_k' ⊔ Y_k')).toAlgebra
  have hrank_Fk' : Module.finrank F_k' ↥(F_k' ⊔ Y_k') =
      Module.finrank (H.E.twistCurve d₀).toAffine.FunctionField Y :=
    transfer_sup_finrank hFk_eq hYk_eq _ (hrank_step1.trans hrank_WY)
  exact isUnramifiedAbelianCover_factor_of_finrank_eq hpϕ.curve_good hd₀ ϕ hpϕ t Y hcov
    y_to_Ω hy_compat hrank_Fk'

private theorem compositum_of_baseChange_finrank
    {p d₁ d₂ : ℕ} [Fact p.Prime] {C : HyperellipticCurveData}
    {d₀ : ZMod p}
    [Fact (Irreducible (twistCurvePoly (ZMod p)
      (Polynomial.map (Int.castRingHom (ZMod p)) C.g) d₀))]
    {Ω : Type*} [Field Ω]
    [Algebra (HyperellipticField (ZMod p) (Polynomial.map (Int.castRingHom (ZMod p)) C.g) d₀) Ω]
    [Algebra (ZMod p) Ω]
    [IsScalarTower (ZMod p)
      (HyperellipticField (ZMod p) (Polynomial.map (Int.castRingHom (ZMod p)) C.g) d₀) Ω]
    [Algebra (AlgebraicClosure (ZMod p)) Ω]
    [IsScalarTower (ZMod p) (AlgebraicClosure (ZMod p)) Ω]
    {Y₁ Y₂ : Type*} [Field Y₁] [Field Y₂] [Algebra (ZMod p) Y₁] [Algebra (ZMod p) Y₂]
    (y₁_to_Ω : Y₁ →ₐ[ZMod p] Ω) (y₂_to_Ω : Y₂ →ₐ[ZMod p] Ω)
    (hcovX₁ : IsUnramifiedAbelianCover (ZMod p)
      (HyperellipticField (ZMod p) (Polynomial.map (Int.castRingHom (ZMod p)) C.g) d₀)
      ↥(IntermediateField.adjoin
        (HyperellipticField (ZMod p) (Polynomial.map (Int.castRingHom (ZMod p)) C.g) d₀)
        (Set.range y₁_to_Ω)))
    (hcovX₂ : IsUnramifiedAbelianCover (ZMod p)
      (HyperellipticField (ZMod p) (Polynomial.map (Int.castRingHom (ZMod p)) C.g) d₀)
      ↥(IntermediateField.adjoin
        (HyperellipticField (ZMod p) (Polynomial.map (Int.castRingHom (ZMod p)) C.g) d₀)
        (Set.range y₂_to_Ω)))
    (hrankX₁ :
      Module.finrank
        (HyperellipticField (ZMod p) (Polynomial.map (Int.castRingHom (ZMod p)) C.g) d₀)
        ↥(IntermediateField.adjoin
          (HyperellipticField (ZMod p) (Polynomial.map (Int.castRingHom (ZMod p)) C.g) d₀)
          (Set.range y₁_to_Ω)) = d₁)
    (hrankX₂ :
      Module.finrank
        (HyperellipticField (ZMod p) (Polynomial.map (Int.castRingHom (ZMod p)) C.g) d₀)
        ↥(IntermediateField.adjoin
          (HyperellipticField (ZMod p) (Polynomial.map (Int.castRingHom (ZMod p)) C.g) d₀)
          (Set.range y₂_to_Ω)) = d₂)
    (hrank_k :
      let k := AlgebraicClosure (ZMod p)
      let F := HyperellipticField (ZMod p) (Polynomial.map (Int.castRingHom (ZMod p)) C.g) d₀
      let F_k := IntermediateField.adjoin k (Set.range (algebraMap F Ω))
      let Y₁_k := IntermediateField.adjoin k (Set.range y₁_to_Ω)
      let Y₂_k := IntermediateField.adjoin k (Set.range y₂_to_Ω)
      let _ : Algebra F_k ↥((F_k ⊔ Y₁_k) ⊔ (F_k ⊔ Y₂_k)) :=
        (Subalgebra.inclusion (le_sup_left.trans le_sup_left :
          F_k ≤ (F_k ⊔ Y₁_k) ⊔ (F_k ⊔ Y₂_k))).toAlgebra
      Module.finrank F_k ↥((F_k ⊔ Y₁_k) ⊔ (F_k ⊔ Y₂_k)) = d₁ * d₂) :
    let F := HyperellipticField (ZMod p) (Polynomial.map (Int.castRingHom (ZMod p)) C.g) d₀
    let X₁ : IntermediateField F Ω := IntermediateField.adjoin F (Set.range y₁_to_Ω)
    let X₂ : IntermediateField F Ω := IntermediateField.adjoin F (Set.range y₂_to_Ω)
    IsUnramifiedAbelianCover (ZMod p) F ↥(X₁ ⊔ X₂) ∧
      X₁.LinearDisjoint ↥X₂ ∧
      Module.finrank F ↥(X₁ ⊔ X₂) = d₁ * d₂ := by
  intro F X₁ X₂
  let k := AlgebraicClosure (ZMod p)
  have _ : FiniteDimensional F ↥X₁ := hcovX₁.finiteDimensional
  have _ : FiniteDimensional F ↥X₂ := hcovX₂.finiteDimensional
  have _ : IsGalois F ↥X₁ := hcovX₁.isGalois
  have _ : IsGalois F ↥X₂ := hcovX₂.isGalois
  obtain ⟨hX_fin, hX_le_mul_pre⟩ := finrank_sup_le_mul X₁ X₂
  have hX_le_mul : Module.finrank F ↥(X₁ ⊔ X₂) ≤ d₁ * d₂ := by
    rw [← hrankX₁, ← hrankX₂]
    exact hX_le_mul_pre
  let F_k' : IntermediateField k Ω := IntermediateField.adjoin k (Set.range (algebraMap F Ω))
  let Y₁_k' : IntermediateField k Ω := IntermediateField.adjoin k (Set.range y₁_to_Ω)
  let Y₂_k' : IntermediateField k Ω := IntermediateField.adjoin k (Set.range y₂_to_Ω)
  let _ : Algebra F F_k' :=
    (AlgHom.codRestrict (IsScalarTower.toAlgHom (ZMod p) F Ω)
      (F_k'.toSubalgebra.restrictScalars (ZMod p)) fun a ↦
        IntermediateField.subset_adjoin k _ ⟨a, rfl⟩).toAlgebra
  have _ : IsScalarTower F F_k' Ω := IsScalarTower.mk fun a f z ↦ by
    simp only [Algebra.smul_def]
    change (algebraMap F Ω a * (f : Ω)) * z = algebraMap F Ω a * ((f : Ω) * z)
    rw [mul_assoc]
  let X_k' := IntermediateField.adjoin F_k' ((X₁ ⊔ X₂ : IntermediateField F Ω) : Set Ω)
  have h_sup_adjoin : (X₁ ⊔ X₂ : IntermediateField F Ω) =
      IntermediateField.adjoin F (Set.range y₁_to_Ω ∪ Set.range y₂_to_Ω) :=
    (IntermediateField.adjoin_union (F := F) (S := Set.range y₁_to_Ω) (T := Set.range y₂_to_Ω)).symm
  have hS_sub_pair : (Set.range y₁_to_Ω ∪ Set.range y₂_to_Ω) ⊆
      ((F_k' ⊔ IntermediateField.adjoin k (Set.range y₁_to_Ω ∪ Set.range y₂_to_Ω) :
        IntermediateField k Ω) : Set Ω) := fun _ hx ↦
    (le_sup_right : IntermediateField.adjoin k _ ≤ _) (IntermediateField.subset_adjoin k _ hx)
  have hset_pair : (X_k' : Set Ω) =
      (((F_k' ⊔ Y₁_k') ⊔ (F_k' ⊔ Y₂_k') : IntermediateField k Ω) : Set Ω) := by
    have h1 : (X_k' : Set Ω) = ((F_k' ⊔ IntermediateField.adjoin k (Set.range y₁_to_Ω ∪ Set.range y₂_to_Ω) :
        IntermediateField k Ω) : Set Ω) := by
      dsimp only [X_k']
      rw [h_sup_adjoin]
      exact adjoin_baseChange_eq_sup _ hS_sub_pair
    rw [h1, IntermediateField.adjoin_union (F := k) (S := Set.range y₁_to_Ω) (T := Set.range y₂_to_Ω),
      show F_k' ⊔ (Y₁_k' ⊔ Y₂_k') = (F_k' ⊔ Y₁_k') ⊔ (F_k' ⊔ Y₂_k') from calc
        F_k' ⊔ (Y₁_k' ⊔ Y₂_k') = (F_k' ⊔ F_k') ⊔ (Y₁_k' ⊔ Y₂_k') := by rw [sup_idem]
        _ = F_k' ⊔ (F_k' ⊔ (Y₁_k' ⊔ Y₂_k')) := sup_assoc _ _ _
        _ = F_k' ⊔ (Y₁_k' ⊔ (F_k' ⊔ Y₂_k')) := by rw [sup_left_comm F_k' Y₁_k']
        _ = (F_k' ⊔ Y₁_k') ⊔ (F_k' ⊔ Y₂_k') := (sup_assoc _ _ _).symm]
  let _ : Algebra F_k' ↥((F_k' ⊔ Y₁_k') ⊔ (F_k' ⊔ Y₂_k')) :=
    (Subalgebra.inclusion (le_sup_left.trans le_sup_left :
      F_k' ≤ (F_k' ⊔ Y₁_k') ⊔ (F_k' ⊔ Y₂_k'))).toAlgebra
  have hrank_Xk'_eq : Module.finrank F_k' ↥X_k' = d₁ * d₂ := by
    have h_fk_sub : F_k' ≤ (F_k' ⊔ Y₁_k') ⊔ (F_k' ⊔ Y₂_k') := le_sup_left.trans le_sup_left
    rw [finrank_sub_algEquiv_of_set_eq F_k' _ h_fk_sub X_k' hset_pair]
    exact hrank_k
  have hXk'_le_X : Module.finrank F_k' ↥X_k' ≤ Module.finrank F ↥(X₁ ⊔ X₂) :=
    finrank_adjoin_baseChange_le (X₁ ⊔ X₂)
  have hrank_pair_eq : Module.finrank F ↥(X₁ ⊔ X₂) = d₁ * d₂ := by
    omega
  have hrank_base_pair : Module.finrank F_k' ↥X_k' = Module.finrank F ↥(X₁ ⊔ X₂) := by
    rw [hrank_Xk'_eq, hrank_pair_eq]
  have hX_ic : IsIntegrallyClosedIn (ZMod p) ↥(X₁ ⊔ X₂) :=
    isIntegrallyClosedIn_of_baseChange_finrank hcovX₁.isIntegrallyClosed_base (X₁ ⊔ X₂) hrank_base_pair
  have hcov_pair : IsUnramifiedAbelianCover (ZMod p) F ↥(X₁ ⊔ X₂) :=
    compositum_isUnramifiedAbelianCover hcovX₁ hcovX₂ hX_ic
  have hld : X₁.LinearDisjoint ↥X₂ :=
    linearDisjoint_of_finrank_mul X₁ X₂ (by rw [hrank_pair_eq, hrankX₁, hrankX₂])
  exact ⟨hcov_pair, hld, hrank_pair_eq⟩

private theorem lemma_4_1_subcover_of_embed_p_disjoint
    (H : HypothesesH0ToH2) {p : ℕ} [Fact p.Prime] (hp₀ : H.P₀ ≤ p)
    {d₀ : ZMod p} (hd₀ : d₀ ≠ 0)
    [Fact (Irreducible (twistCurvePoly (ZMod p)
      (Polynomial.map (Int.castRingHom (ZMod p)) H.C.g) d₀))]
    {Ω : Type*} [Field Ω]
    [Algebra (HyperellipticField (ZMod p) (Polynomial.map (Int.castRingHom (ZMod p)) H.C.g) d₀) Ω]
    [Algebra (ZMod p) Ω]
    [IsScalarTower (ZMod p)
      (HyperellipticField (ZMod p) (Polynomial.map (Int.castRingHom (ZMod p)) H.C.g) d₀) Ω]
    (t₁ t₂ : (H.E.twistCurve d₀).toAffine.FunctionField ≃ₐ[ZMod p]
      (H.E.twistCurve d₀).toAffine.FunctionField)
    (Y₁ Y₂ : Type*) [Field Y₁] [Field Y₂] [Algebra (ZMod p) Y₁] [Algebra (ZMod p) Y₂]
    [Algebra (H.E.twistCurve d₀).toAffine.FunctionField Y₁]
    [Algebra (H.E.twistCurve d₀).toAffine.FunctionField Y₂]
    [IsScalarTower (ZMod p) (H.E.twistCurve d₀).toAffine.FunctionField Y₁]
    [IsScalarTower (ZMod p) (H.E.twistCurve d₀).toAffine.FunctionField Y₂]
    (hcov₁ : IsUnramifiedAbelianCover (ZMod p) (H.E.twistCurve d₀).toAffine.FunctionField Y₁)
    (hcov₂ : IsUnramifiedAbelianCover (ZMod p) (H.E.twistCurve d₀).toAffine.FunctionField Y₂)
    (hcop₁ : Nat.Coprime (Module.finrank (H.E.twistCurve d₀).toAffine.FunctionField Y₁) H.c_ker)
    (hcop₂ : Nat.Coprime (Module.finrank (H.E.twistCurve d₀).toAffine.FunctionField Y₂) H.c_ker)
    (y₁_to_Ω : Y₁ →ₐ[ZMod p] Ω) (y₂_to_Ω : Y₂ →ₐ[ZMod p] Ω)
    (hy₁_compat : ∀ w : (H.E.twistCurve d₀).toAffine.FunctionField,
      y₁_to_Ω (algebraMap (H.E.twistCurve d₀).toAffine.FunctionField Y₁ w) =
        algebraMap (HyperellipticField (ZMod p) (Polynomial.map (Int.castRingHom (ZMod p)) H.C.g) d₀) Ω
          (H.ϕ₁.pullbackAlgHom (ZMod p) d₀ ((H.good₁ p hp₀ Fact.out).xDenK_ne_zero_of_algebra (ZMod p))
            ((H.good₁ p hp₀ Fact.out).rDenK_ne_zero_of_algebra (ZMod p))
            (H.ϕ₁.twistXRat_ne_C_of_xRat_ne_C hd₀ ((H.good₁ p hp₀ Fact.out).xRat_ne_C_of_algebra (ZMod p))) (t₁ w)))
    (hy₂_compat : ∀ w : (H.E.twistCurve d₀).toAffine.FunctionField,
      y₂_to_Ω (algebraMap (H.E.twistCurve d₀).toAffine.FunctionField Y₂ w) =
        algebraMap (HyperellipticField (ZMod p) (Polynomial.map (Int.castRingHom (ZMod p)) H.C.g) d₀) Ω
          (H.ϕ₂.pullbackAlgHom (ZMod p) d₀ ((H.good₂ p hp₀ Fact.out).xDenK_ne_zero_of_algebra (ZMod p))
            ((H.good₂ p hp₀ Fact.out).rDenK_ne_zero_of_algebra (ZMod p))
            (H.ϕ₂.twistXRat_ne_C_of_xRat_ne_C hd₀ ((H.good₂ p hp₀ Fact.out).xRat_ne_C_of_algebra (ZMod p))) (t₂ w)))
    (lam : (AlgebraicClosure (ZMod p))ˣ)
    (hlam : (1 : AlgebraicClosure (ZMod p)) * (lam : AlgebraicClosure (ZMod p)) ^ 2 =
      algebraMap (ZMod p) (AlgebraicClosure (ZMod p)) d₀)
    [Algebra (AlgebraicClosure (ZMod p)) Ω]
    [IsScalarTower (ZMod p) (AlgebraicClosure (ZMod p)) Ω]
    (f₁_to_Ω :
      let k := AlgebraicClosure (ZMod p)
      let F := HyperellipticField (ZMod p) (Polynomial.map (Int.castRingHom (ZMod p)) H.C.g) d₀
      let F₁ := HyperellipticField k (Polynomial.map (Int.castRingHom k) H.C.g) 1
      let _ : Algebra F F₁ := (baseChangeToOneHom H.C lam hlam).toRingHom.toAlgebra
      F₁ →ₐ[F] Ω)
    (hf₁_k : ∀ c : AlgebraicClosure (ZMod p),
      f₁_to_Ω (algebraMap (AlgebraicClosure (ZMod p)) _ c) =
        algebraMap (AlgebraicClosure (ZMod p)) Ω c)
    (W₁_k Y₁_k W₂_k Y₂_k F_k : IntermediateField (AlgebraicClosure (ZMod p)) Ω)
    (hW₁_eq : W₁_k =
      (let k := AlgebraicClosure (ZMod p)
       let hp₁ := H.good₁ p hp₀ Fact.out
       have _ : Fact (Irreducible (twistCurvePoly k (Polynomial.map (Int.castRingHom k) H.C.g) 1)) :=
         ⟨hyperelliptic_good_irreducible_one_k H.C hp₁.curve_good⟩
       let F := HyperellipticField (ZMod p) (Polynomial.map (Int.castRingHom (ZMod p)) H.C.g) d₀
       let F₁ := HyperellipticField k (Polynomial.map (Int.castRingHom k) H.C.g) 1
       let _ : Algebra F F₁ := (baseChangeToOneHom H.C lam hlam).toRingHom.toAlgebra
       let f₁_k_hom : F₁ →ₐ[k] Ω := { f₁_to_Ω with commutes' := hf₁_k }
       (f₁_k_hom.comp (pullbackOneAlgHom H.ϕ₁ hp₁)).fieldRange))
    (hW₂_eq : W₂_k =
      (let k := AlgebraicClosure (ZMod p)
       let hp₂ := H.good₂ p hp₀ Fact.out
       have _ : Fact (Irreducible (twistCurvePoly k (Polynomial.map (Int.castRingHom k) H.C.g) 1)) :=
         ⟨hyperelliptic_good_irreducible_one_k H.C hp₂.curve_good⟩
       let F := HyperellipticField (ZMod p) (Polynomial.map (Int.castRingHom (ZMod p)) H.C.g) d₀
       let F₁ := HyperellipticField k (Polynomial.map (Int.castRingHom k) H.C.g) 1
       let _ : Algebra F F₁ := (baseChangeToOneHom H.C lam hlam).toRingHom.toAlgebra
       let f₁_k_hom : F₁ →ₐ[k] Ω := { f₁_to_Ω with commutes' := hf₁_k }
       (f₁_k_hom.comp (pullbackOneAlgHom H.ϕ₂ hp₂)).fieldRange))
    (hY₁_eq : Y₁_k = IntermediateField.adjoin (AlgebraicClosure (ZMod p)) (Set.range y₁_to_Ω))
    (hY₂_eq : Y₂_k = IntermediateField.adjoin (AlgebraicClosure (ZMod p)) (Set.range y₂_to_Ω))
    (hF_eq : F_k = IntermediateField.adjoin (AlgebraicClosure (ZMod p))
      (Set.range (algebraMap (HyperellipticField (ZMod p)
        (Polynomial.map (Int.castRingHom (ZMod p)) H.C.g) d₀) Ω)))
    (hp_disj₁ : ∀ (_hWY : W₁_k ≤ Y₁_k) [Algebra W₁_k Y₁_k],
      (∀ w : W₁_k, (algebraMap W₁_k Y₁_k w : Ω) = (w : Ω)) →
      ∀ K₀ : IntermediateField W₁_k Y₁_k,
        Module.finrank W₁_k K₀ = p → ¬ (∀ x : K₀, ((x : Y₁_k) : Ω) ∈ F_k))
    (hp_disj₂ : ∀ (_hWY : W₂_k ≤ Y₂_k) [Algebra W₂_k Y₂_k],
      (∀ w : W₂_k, (algebraMap W₂_k Y₂_k w : Ω) = (w : Ω)) →
      ∀ K₀ : IntermediateField W₂_k Y₂_k,
        Module.finrank W₂_k K₀ = p → ¬ (∀ x : K₀, ((x : Y₂_k) : Ω) ∈ F_k))
    (hp_disj_pair : ∀ (K₀ : IntermediateField (AlgebraicClosure (ZMod p)) Ω) (_hFK₀ : F_k ≤ K₀)
      [Algebra F_k K₀], (∀ f : F_k, (algebraMap F_k K₀ f : Ω) = (f : Ω)) →
      K₀ ≤ F_k ⊔ Y₁_k → K₀ ≤ F_k ⊔ Y₂_k → Module.finrank F_k K₀ ≠ p) :
    let F := HyperellipticField (ZMod p) (Polynomial.map (Int.castRingHom (ZMod p)) H.C.g) d₀
    let X₁ : IntermediateField F Ω := IntermediateField.adjoin F (Set.range y₁_to_Ω)
    let X₂ : IntermediateField F Ω := IntermediateField.adjoin F (Set.range y₂_to_Ω)
    IsUnramifiedAbelianCover (ZMod p) F ↥X₁ ∧
      IsUnramifiedAbelianCover (ZMod p) F ↥X₂ ∧
      IsUnramifiedAbelianCover (ZMod p) F ↥(X₁ ⊔ X₂) ∧
      X₁.LinearDisjoint ↥X₂ ∧
      Module.finrank F ↥X₁ = Module.finrank (H.E.twistCurve d₀).toAffine.FunctionField Y₁ ∧
      Module.finrank F ↥X₂ = Module.finrank (H.E.twistCurve d₀).toAffine.FunctionField Y₂ ∧
      Module.finrank F ↥(X₁ ⊔ X₂) =
        Module.finrank (H.E.twistCurve d₀).toAffine.FunctionField Y₁ *
          Module.finrank (H.E.twistCurve d₀).toAffine.FunctionField Y₂ := by
  intro F X₁ X₂
  let k := AlgebraicClosure (ZMod p)
  have hp₁ := H.good₁ p hp₀ Fact.out
  have hp₂ := H.good₂ p hp₀ Fact.out
  have _ : Fact (Irreducible (twistCurvePoly k (Polynomial.map (Int.castRingHom k) H.C.g) 1)) :=
    ⟨hyperelliptic_good_irreducible_one_k H.C hp₁.curve_good⟩
  have _ : (H.E.twistCurve (1 : k)).IsElliptic := by
    have _ := isElliptic_of_goodReduction_algebra H.E hp₁.elliptic_good k
    exact isElliptic_twist_of_isElliptic H.E one_ne_zero
  obtain ⟨hcovX₁, hrankX₁⟩ :=
    lemma_4_1_single_of_embed_p_disjoint H hp₀ hd₀ H.ϕ₁ hp₁ t₁ Y₁ hcov₁
      (kill_of_coprime_c_ker_left H hp₀ hcop₁) y₁_to_Ω hy₁_compat lam hlam f₁_to_Ω hf₁_k
      W₁_k Y₁_k F_k hW₁_eq hY₁_eq hF_eq hp_disj₁
  obtain ⟨hcovX₂, hrankX₂⟩ :=
    lemma_4_1_single_of_embed_p_disjoint H hp₀ hd₀ H.ϕ₂ hp₂ t₂ Y₂ hcov₂
      (kill_of_coprime_c_ker_right H hp₀ hcop₂) y₂_to_Ω hy₂_compat lam hlam f₁_to_Ω hf₁_k
      W₂_k Y₂_k F_k hW₂_eq hY₂_eq hF_eq hp_disj₂
  let F₁ := HyperellipticField k (Polynomial.map (Int.castRingHom k) H.C.g) 1
  let _ : Algebra F F₁ := (baseChangeToOneHom H.C lam hlam).toRingHom.toAlgebra
  let f₁_k_hom : F₁ →ₐ[k] Ω := { f₁_to_Ω with commutes' := hf₁_k }
  let W₁ := (H.E.twistCurve (1 : k)).toAffine
  let w₁_to_Ω : W₁.FunctionField →ₐ[k] Ω :=
    f₁_k_hom.comp (H.ϕ₁.pullbackAlgHom k 1 (hp₁.xDenK_ne_zero_of_algebra k)
      (hp₁.rDenK_ne_zero_of_algebra k)
      (H.ϕ₁.twistXRat_ne_C_of_xRat_ne_C one_ne_zero (hp₁.xRat_ne_C_of_algebra k)))
  let w₂_to_Ω : W₁.FunctionField →ₐ[k] Ω :=
    f₁_k_hom.comp (H.ϕ₂.pullbackAlgHom k 1 (hp₂.xDenK_ne_zero_of_algebra k)
      (hp₂.rDenK_ne_zero_of_algebra k)
      (H.ϕ₂.twistXRat_ne_C_of_xRat_ne_C one_ne_zero (hp₂.xRat_ne_C_of_algebra k)))
  obtain ⟨hWY₁', hW₁_le_Fk', hFk_fr₁, hrank_WY₁', hgal_WY₁', hcomm_WY₁', hunram_WY₁'⟩ :=
    constant_extension_pullback_unramified hd₀ lam hlam f₁_to_Ω hf₁_k H.ϕ₁ hp₁ t₁ Y₁ hcov₁ y₁_to_Ω hy₁_compat
  obtain ⟨hWY₂', hW₂_le_Fk', _, hrank_WY₂', hgal_WY₂', hcomm_WY₂', hunram_WY₂'⟩ :=
    constant_extension_pullback_unramified hd₀ lam hlam f₁_to_Ω hf₁_k H.ϕ₂ hp₂ t₂ Y₂ hcov₂ y₂_to_Ω hy₂_compat
  have hWY₁ : W₁_k ≤ Y₁_k := by rw [hW₁_eq, hY₁_eq]; exact hWY₁'
  have hWY₂ : W₂_k ≤ Y₂_k := by rw [hW₂_eq, hY₂_eq]; exact hWY₂'
  let _ : Algebra W₁_k Y₁_k := (Subalgebra.inclusion hWY₁).toAlgebra
  have _ : IsScalarTower k W₁_k Y₁_k := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  let _ : Algebra W₂_k Y₂_k := (Subalgebra.inclusion hWY₂).toAlgebra
  have _ : IsScalarTower k W₂_k Y₂_k := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have hfin_WY₁' : let _ : Algebra w₁_to_Ω.fieldRange (IntermediateField.adjoin k (Set.range y₁_to_Ω)) :=
        (Subalgebra.inclusion hWY₁').toAlgebra
      FiniteDimensional w₁_to_Ω.fieldRange (IntermediateField.adjoin k (Set.range y₁_to_Ω)) := by
    let _ : Algebra w₁_to_Ω.fieldRange (IntermediateField.adjoin k (Set.range y₁_to_Ω)) :=
      (Subalgebra.inclusion hWY₁').toAlgebra
    exact Module.finite_of_finrank_pos (by
      rw [hrank_WY₁']; have _ := hcov₁.finiteDimensional; exact Module.finrank_pos)
  have hfin_WY₂' : let _ : Algebra w₂_to_Ω.fieldRange (IntermediateField.adjoin k (Set.range y₂_to_Ω)) :=
        (Subalgebra.inclusion hWY₂').toAlgebra
      FiniteDimensional w₂_to_Ω.fieldRange (IntermediateField.adjoin k (Set.range y₂_to_Ω)) := by
    let _ : Algebra w₂_to_Ω.fieldRange (IntermediateField.adjoin k (Set.range y₂_to_Ω)) :=
      (Subalgebra.inclusion hWY₂').toAlgebra
    exact Module.finite_of_finrank_pos (by
      rw [hrank_WY₂']; have _ := hcov₂.finiteDimensional; exact Module.finrank_pos)
  obtain ⟨hfin_WY₁, _, hrank_WY₁, hcomm_WY₁, hunram_WY₁⟩ :=
    transfer_intermediateField_props hW₁_eq hY₁_eq hWY₁ hWY₁' hfin_WY₁' hgal_WY₁'
      (Module.finrank (H.E.twistCurve d₀).toAffine.FunctionField Y₁) hrank_WY₁' hcomm_WY₁' hunram_WY₁'
  obtain ⟨hfin_WY₂, _, hrank_WY₂, hcomm_WY₂, hunram_WY₂⟩ :=
    transfer_intermediateField_props hW₂_eq hY₂_eq hWY₂ hWY₂' hfin_WY₂' hgal_WY₂'
      (Module.finrank (H.E.twistCurve d₀).toAffine.FunctionField Y₂) hrank_WY₂' hcomm_WY₂' hunram_WY₂'
  have _ : FiniteDimensional W₁_k Y₁_k := hfin_WY₁
  have _ : FiniteDimensional W₂_k Y₂_k := hfin_WY₂
  have hW₁_le_Fk : W₁_k ≤ F_k := by rw [hW₁_eq, hF_eq, ← hFk_fr₁]; exact hW₁_le_Fk'
  have hW₂_le_Fk : W₂_k ≤ F_k := by rw [hW₂_eq, hF_eq, ← hFk_fr₁]; exact hW₂_le_Fk'
  let eW₁ : W₁.FunctionField ≃ₐ[k] W₁_k :=
    w₁_to_Ω.equivFieldRange.trans (intermediateFieldEquivOfEq hW₁_eq.symm)
  let eW₂ : W₁.FunctionField ≃ₐ[k] W₂_k :=
    w₂_to_Ω.equivFieldRange.trans (intermediateFieldEquivOfEq hW₂_eq.symm)
  let eF : F₁ ≃ₐ[k] F_k :=
    f₁_k_hom.equivFieldRange.trans (intermediateFieldEquivOfEq (hFk_fr₁.trans hF_eq.symm))
  have hcop₁_k : Nat.Coprime (Module.finrank W₁_k Y₁_k) H.c_ker := hrank_WY₁ ▸ hcop₁
  have hcop₂_k : Nat.Coprime (Module.finrank W₂_k Y₂_k) H.c_ker := hrank_WY₂ ▸ hcop₂
  have hstep2 := no_collapse_step2 H hp₀ W₁_k Y₁_k W₂_k Y₂_k F_k
    (fun _ ↦ rfl) hW₁_le_Fk hcomm_WY₁ hunram_WY₁ (fun _ ↦ rfl) hW₂_le_Fk
    hcomm_WY₂ hunram_WY₂ eW₁ eW₂ eF hp₁ hp₂
    (fun _ ↦ rfl) (fun _ ↦ rfl) hcop₁_k hcop₂_k
    (hp_disj₁ hWY₁ (fun _ ↦ rfl)) (hp_disj₂ hWY₂ (fun _ ↦ rfl))
    (fun K₀ hFK₀ h₁ h₂ ↦ by
      let _ : Algebra F_k K₀ := (Subalgebra.inclusion hFK₀).toAlgebra
      exact hp_disj_pair K₀ hFK₀ (fun _ ↦ rfl) h₁ h₂)
  let F_k' := IntermediateField.adjoin k (Set.range (algebraMap F Ω))
  let Y₁_k' := IntermediateField.adjoin k (Set.range y₁_to_Ω)
  let Y₂_k' := IntermediateField.adjoin k (Set.range y₂_to_Ω)
  let _ : Algebra F_k' ↥((F_k' ⊔ Y₁_k') ⊔ (F_k' ⊔ Y₂_k')) :=
    (Subalgebra.inclusion (le_sup_left.trans le_sup_left :
      F_k' ≤ (F_k' ⊔ Y₁_k') ⊔ (F_k' ⊔ Y₂_k'))).toAlgebra
  have hrank_k' : Module.finrank F_k' ↥((F_k' ⊔ Y₁_k') ⊔ (F_k' ⊔ Y₂_k')) =
      Module.finrank (H.E.twistCurve d₀).toAffine.FunctionField Y₁ *
        Module.finrank (H.E.twistCurve d₀).toAffine.FunctionField Y₂ :=
    transfer_pair_sup_finrank hF_eq hY₁_eq hY₂_eq _
      (by rw [← hrank_WY₁, ← hrank_WY₂]; exact hstep2)
  obtain ⟨hcov_pair, hld, hrank_pair_eq⟩ :=
    compositum_of_baseChange_finrank y₁_to_Ω y₂_to_Ω hcovX₁ hcovX₂ hrankX₁ hrankX₂ hrank_k'
  exact ⟨hcovX₁, hcovX₂, hcov_pair, hld, hrankX₁, hrankX₂, hrank_pair_eq⟩

private theorem lemma_4_1_subcover_of_embed
    (H : HypothesesH0ToH2) {p : ℕ} [Fact p.Prime] (hp₀ : H.P₀ ≤ p)
    {d₀ : ZMod p} (hd₀ : d₀ ≠ 0)
    [Fact (Irreducible (twistCurvePoly (ZMod p)
      (Polynomial.map (Int.castRingHom (ZMod p)) H.C.g) d₀))]
    {Ω : Type*} [Field Ω]
    [Algebra (HyperellipticField (ZMod p) (Polynomial.map (Int.castRingHom (ZMod p)) H.C.g) d₀) Ω]
    [Algebra (ZMod p) Ω]
    [IsScalarTower (ZMod p)
      (HyperellipticField (ZMod p) (Polynomial.map (Int.castRingHom (ZMod p)) H.C.g) d₀) Ω]
    (t₁ t₂ : (H.E.twistCurve d₀).toAffine.FunctionField ≃ₐ[ZMod p]
      (H.E.twistCurve d₀).toAffine.FunctionField)
    (Y₁ Y₂ : Type*) [Field Y₁] [Field Y₂] [Algebra (ZMod p) Y₁] [Algebra (ZMod p) Y₂]
    [Algebra (H.E.twistCurve d₀).toAffine.FunctionField Y₁]
    [Algebra (H.E.twistCurve d₀).toAffine.FunctionField Y₂]
    [IsScalarTower (ZMod p) (H.E.twistCurve d₀).toAffine.FunctionField Y₁]
    [IsScalarTower (ZMod p) (H.E.twistCurve d₀).toAffine.FunctionField Y₂]
    (hcov₁ : IsUnramifiedAbelianCover (ZMod p) (H.E.twistCurve d₀).toAffine.FunctionField Y₁)
    (hcov₂ : IsUnramifiedAbelianCover (ZMod p) (H.E.twistCurve d₀).toAffine.FunctionField Y₂)
    (hcop₁ : Nat.Coprime (Module.finrank (H.E.twistCurve d₀).toAffine.FunctionField Y₁) (p * H.c_ker))
    (hcop₂ : Nat.Coprime (Module.finrank (H.E.twistCurve d₀).toAffine.FunctionField Y₂) (p * H.c_ker))
    (y₁_to_Ω : Y₁ →ₐ[ZMod p] Ω) (y₂_to_Ω : Y₂ →ₐ[ZMod p] Ω)
    (hy₁_compat : ∀ w : (H.E.twistCurve d₀).toAffine.FunctionField,
      y₁_to_Ω (algebraMap (H.E.twistCurve d₀).toAffine.FunctionField Y₁ w) =
        algebraMap (HyperellipticField (ZMod p) (Polynomial.map (Int.castRingHom (ZMod p)) H.C.g) d₀) Ω
          (H.ϕ₁.pullbackAlgHom (ZMod p) d₀ ((H.good₁ p hp₀ Fact.out).xDenK_ne_zero_of_algebra (ZMod p))
            ((H.good₁ p hp₀ Fact.out).rDenK_ne_zero_of_algebra (ZMod p))
            (H.ϕ₁.twistXRat_ne_C_of_xRat_ne_C hd₀ ((H.good₁ p hp₀ Fact.out).xRat_ne_C_of_algebra (ZMod p))) (t₁ w)))
    (hy₂_compat : ∀ w : (H.E.twistCurve d₀).toAffine.FunctionField,
      y₂_to_Ω (algebraMap (H.E.twistCurve d₀).toAffine.FunctionField Y₂ w) =
        algebraMap (HyperellipticField (ZMod p) (Polynomial.map (Int.castRingHom (ZMod p)) H.C.g) d₀) Ω
          (H.ϕ₂.pullbackAlgHom (ZMod p) d₀ ((H.good₂ p hp₀ Fact.out).xDenK_ne_zero_of_algebra (ZMod p))
            ((H.good₂ p hp₀ Fact.out).rDenK_ne_zero_of_algebra (ZMod p))
            (H.ϕ₂.twistXRat_ne_C_of_xRat_ne_C hd₀ ((H.good₂ p hp₀ Fact.out).xRat_ne_C_of_algebra (ZMod p))) (t₂ w)))
    (lam : (AlgebraicClosure (ZMod p))ˣ)
    (hlam : (1 : AlgebraicClosure (ZMod p)) * (lam : AlgebraicClosure (ZMod p)) ^ 2 =
      algebraMap (ZMod p) (AlgebraicClosure (ZMod p)) d₀)
    [Algebra (AlgebraicClosure (ZMod p)) Ω]
    [IsScalarTower (ZMod p) (AlgebraicClosure (ZMod p)) Ω]
    (f₁_to_Ω :
      let k := AlgebraicClosure (ZMod p)
      let F := HyperellipticField (ZMod p) (Polynomial.map (Int.castRingHom (ZMod p)) H.C.g) d₀
      let F₁ := HyperellipticField k (Polynomial.map (Int.castRingHom k) H.C.g) 1
      let _ : Algebra F F₁ := (baseChangeToOneHom H.C lam hlam).toRingHom.toAlgebra
      F₁ →ₐ[F] Ω)
    (hf₁_k : ∀ c : AlgebraicClosure (ZMod p),
      f₁_to_Ω (algebraMap (AlgebraicClosure (ZMod p)) _ c) =
        algebraMap (AlgebraicClosure (ZMod p)) Ω c) :
    let F := HyperellipticField (ZMod p) (Polynomial.map (Int.castRingHom (ZMod p)) H.C.g) d₀
    let X₁ : IntermediateField F Ω := IntermediateField.adjoin F (Set.range y₁_to_Ω)
    let X₂ : IntermediateField F Ω := IntermediateField.adjoin F (Set.range y₂_to_Ω)
    IsUnramifiedAbelianCover (ZMod p) F ↥X₁ ∧
      IsUnramifiedAbelianCover (ZMod p) F ↥X₂ ∧
      IsUnramifiedAbelianCover (ZMod p) F ↥(X₁ ⊔ X₂) ∧
      X₁.LinearDisjoint ↥X₂ ∧
      Module.finrank F ↥X₁ = Module.finrank (H.E.twistCurve d₀).toAffine.FunctionField Y₁ ∧
      Module.finrank F ↥X₂ = Module.finrank (H.E.twistCurve d₀).toAffine.FunctionField Y₂ ∧
      Module.finrank F ↥(X₁ ⊔ X₂) =
        Module.finrank (H.E.twistCurve d₀).toAffine.FunctionField Y₁ *
          Module.finrank (H.E.twistCurve d₀).toAffine.FunctionField Y₂ := by
  have hp₁ := H.good₁ p hp₀ Fact.out
  have hp₂ := H.good₂ p hp₀ Fact.out
  let k := AlgebraicClosure (ZMod p)
  have _ : Fact (Irreducible (twistCurvePoly k (Polynomial.map (Int.castRingHom k) H.C.g) 1)) :=
    ⟨hyperelliptic_good_irreducible_one_k H.C hp₁.curve_good⟩
  let F := HyperellipticField (ZMod p) (Polynomial.map (Int.castRingHom (ZMod p)) H.C.g) d₀
  let F₁ := HyperellipticField k (Polynomial.map (Int.castRingHom k) H.C.g) 1
  let _ : Algebra F F₁ := (baseChangeToOneHom H.C lam hlam).toRingHom.toAlgebra
  let f₁_k_hom : F₁ →ₐ[k] Ω := { f₁_to_Ω with commutes' := hf₁_k }
  let W₁ := (H.E.twistCurve (1 : k)).toAffine
  let w₁_to_Ω : W₁.FunctionField →ₐ[k] Ω :=
    f₁_k_hom.comp (H.ϕ₁.pullbackAlgHom k 1 (hp₁.xDenK_ne_zero_of_algebra k)
      (hp₁.rDenK_ne_zero_of_algebra k)
      (H.ϕ₁.twistXRat_ne_C_of_xRat_ne_C one_ne_zero (hp₁.xRat_ne_C_of_algebra k)))
  let w₂_to_Ω : W₁.FunctionField →ₐ[k] Ω :=
    f₁_k_hom.comp (H.ϕ₂.pullbackAlgHom k 1 (hp₂.xDenK_ne_zero_of_algebra k)
      (hp₂.rDenK_ne_zero_of_algebra k)
      (H.ϕ₂.twistXRat_ne_C_of_xRat_ne_C one_ne_zero (hp₂.xRat_ne_C_of_algebra k)))
  let W₁_k := w₁_to_Ω.fieldRange
  let W₂_k := w₂_to_Ω.fieldRange
  let Y₁_k := IntermediateField.adjoin k (Set.range y₁_to_Ω)
  let Y₂_k := IntermediateField.adjoin k (Set.range y₂_to_Ω)
  let F_k := IntermediateField.adjoin k (Set.range (algebraMap F Ω))
  obtain ⟨hWY₁, hW₁_le_Fk, hFk_eq₁, hrank_WY₁, _, hcomm_WY₁, hunram_WY₁⟩ :=
    constant_extension_pullback_unramified hd₀ lam hlam f₁_to_Ω hf₁_k H.ϕ₁ hp₁ t₁ Y₁ hcov₁ y₁_to_Ω hy₁_compat
  obtain ⟨hWY₂, _, _, hrank_WY₂, _, _, _⟩ :=
    constant_extension_pullback_unramified hd₀ lam hlam f₁_to_Ω hf₁_k H.ϕ₂ hp₂ t₂ Y₂ hcov₂ y₂_to_Ω hy₂_compat
  have hcop₁_p : Nat.Coprime (Module.finrank (H.E.twistCurve d₀).toAffine.FunctionField Y₁) p :=
    hcop₁.coprime_dvd_right (dvd_mul_right p H.c_ker)
  have hcop₂_p : Nat.Coprime (Module.finrank (H.E.twistCurve d₀).toAffine.FunctionField Y₂) p :=
    hcop₂.coprime_dvd_right (dvd_mul_right p H.c_ker)
  have hcop₁_c : Nat.Coprime (Module.finrank (H.E.twistCurve d₀).toAffine.FunctionField Y₁) H.c_ker :=
    hcop₁.coprime_dvd_right (dvd_mul_left H.c_ker p)
  have hcop₂_c : Nat.Coprime (Module.finrank (H.E.twistCurve d₀).toAffine.FunctionField Y₂) H.c_ker :=
    hcop₂.coprime_dvd_right (dvd_mul_left H.c_ker p)
  refine lemma_4_1_subcover_of_embed_p_disjoint H hp₀ hd₀ t₁ t₂ Y₁ Y₂ hcov₁ hcov₂ hcop₁_c hcop₂_c
    y₁_to_Ω y₂_to_Ω hy₁_compat hy₂_compat lam hlam f₁_to_Ω hf₁_k W₁_k Y₁_k W₂_k Y₂_k F_k
    rfl rfl rfl rfl rfl
    (coprime_p_no_degree_p_subcover_of_compat hcov₁.finrank_pos hcop₁_p hWY₁ hrank_WY₁)
    (coprime_p_no_degree_p_subcover_of_compat hcov₂.finrank_pos hcop₂_p hWY₂ hrank_WY₂)
    ?_
  · intro K₀ hFK₀ instFK₀ hcompatK₀ hK₀_le₁ _
    have _ : (H.E.twistCurve (1 : k)).IsElliptic := by
      have _ := isElliptic_of_goodReduction_algebra H.E hp₁.elliptic_good k
      exact isElliptic_twist_of_isElliptic H.E one_ne_zero
    let _ : Algebra W₁_k Y₁_k := (Subalgebra.inclusion hWY₁).toAlgebra
    have _ : FiniteDimensional W₁_k Y₁_k := Module.finite_of_finrank_pos (by
      rw [hrank_WY₁]; exact hcov₁.finrank_pos)
    have hcop₁_k : Nat.Coprime (Module.finrank W₁_k Y₁_k) H.c_ker := by rw [hrank_WY₁]; exact hcop₁_c
    let _ : Algebra f₁_k_hom.fieldRange ↥(f₁_k_hom.fieldRange ⊔ Y₁_k) :=
      (Subalgebra.inclusion (le_sup_left : f₁_k_hom.fieldRange ≤ f₁_k_hom.fieldRange ⊔ Y₁_k)).toAlgebra
    let _ : Algebra F_k ↥(F_k ⊔ Y₁_k) := (Subalgebra.inclusion (le_sup_left : F_k ≤ F_k ⊔ Y₁_k)).toAlgebra
    have hstep1 : Module.finrank F_k ↥(F_k ⊔ Y₁_k) = Module.finrank W₁_k Y₁_k :=
      transfer_sup_finrank hFk_eq₁ rfl _
        (step1_finrank_of_eq H hp₀ hd₀ H.ϕ₁ hp₁ (Module.finrank W₁_k Y₁_k)
          (kill_of_coprime_c_ker_left H hp₀ hcop₁_k)
          lam hlam f₁_to_Ω hf₁_k W₁_k Y₁_k F_k W₁_k Y₁_k f₁_k_hom.fieldRange rfl rfl hFk_eq₁.symm
          hWY₁ hW₁_le_Fk inferInstance inferInstance rfl hcomm_WY₁ hunram_WY₁
          w₁_to_Ω.equivFieldRange f₁_k_hom.equivFieldRange (fun _ ↦ rfl)
          (coprime_p_no_degree_p_subcover_of_compat hcov₁.finrank_pos hcop₁_p hWY₁ hrank_WY₁))
    have h_eqK₀ : instFK₀ = (Subalgebra.inclusion hFK₀).toAlgebra :=
      Algebra.algebra_ext instFK₀ (Subalgebra.inclusion hFK₀).toAlgebra fun f ↦
        Subtype.ext (hcompatK₀ f)
    subst h_eqK₀
    intro hK₀_p
    have hdvd : p ∣ Module.finrank (H.E.twistCurve d₀).toAffine.FunctionField Y₁ := by
      rw [← hrank_WY₁]
      exact finrank_sub_dvd_of_intermediate F_k Y₁_k K₀ hFK₀ hK₀_le₁
        (by rw [hrank_WY₁]; exact hcov₁.finrank_pos) hstep1 hK₀_p
    exact (Fact.out : p.Prime).ne_one (Nat.dvd_one.mp (hcop₁_p ▸ Nat.dvd_gcd hdvd dvd_rfl))

end Lemma41EmbedHelpers

section LiftAndFactorGal

/-- Lift an unramified abelian subcover `Y / W.FunctionField` over `F = 𝔽_p(C_{d₀})` along `ϕ ∘ t`
into `Ω = AlgebraicClosure F`. -/
private noncomputable def liftSubcoverToAlgClosure
    {p : ℕ} [Fact p.Prime] {E : EllipticModelℤ} {C : HyperellipticCurveData}
    {d₀ : ZMod p} (hd₀ : d₀ ≠ 0)
    [Fact (Irreducible (twistCurvePoly (ZMod p)
      (Polynomial.map (Int.castRingHom (ZMod p)) C.g) d₀))]
    (ϕ : OddMorphismData E C.g) (hpϕ : ϕ.HasGoodReductionAt p)
    (t : (E.twistCurve d₀).toAffine.FunctionField ≃ₐ[ZMod p]
      (E.twistCurve d₀).toAffine.FunctionField)
    (Y : Type*) [Field Y] [Algebra (ZMod p) Y]
    [Algebra (E.twistCurve d₀).toAffine.FunctionField Y]
    [IsScalarTower (ZMod p) (E.twistCurve d₀).toAffine.FunctionField Y]
    (hcov : IsUnramifiedAbelianCover (ZMod p) (E.twistCurve d₀).toAffine.FunctionField Y) :
    let F := HyperellipticField (ZMod p) (Polynomial.map (Int.castRingHom (ZMod p)) C.g) d₀
    let Ω := AlgebraicClosure F
    { y_to_Ω : Y →ₐ[ZMod p] Ω //
      ∀ w : (E.twistCurve d₀).toAffine.FunctionField,
        y_to_Ω (algebraMap (E.twistCurve d₀).toAffine.FunctionField Y w) =
          algebraMap F Ω (ϕ.pullbackAlgHom (ZMod p) d₀ (hpϕ.xDenK_ne_zero_of_algebra (ZMod p))
            (hpϕ.rDenK_ne_zero_of_algebra (ZMod p))
            (ϕ.twistXRat_ne_C_of_xRat_ne_C hd₀ (hpϕ.xRat_ne_C_of_algebra (ZMod p))) (t w)) } := by
  intro F Ω
  let W := (E.twistCurve d₀).toAffine
  let _ : Algebra W.FunctionField F :=
    ((ϕ.pullbackAlgHom (ZMod p) d₀ (hpϕ.xDenK_ne_zero_of_algebra (ZMod p))
      (hpϕ.rDenK_ne_zero_of_algebra (ZMod p))
      (ϕ.twistXRat_ne_C_of_xRat_ne_C hd₀ (hpϕ.xRat_ne_C_of_algebra (ZMod p)))).comp
        t.toAlgHom).toRingHom.toAlgebra
  have _ : IsScalarTower (ZMod p) W.FunctionField F :=
    IsScalarTower.mk fun c w f ↦ by
      simp only [Algebra.smul_def, RingHom.algebraMap_toAlgebra, AlgHom.toRingHom_eq_coe,
        RingHom.coe_coe, AlgHom.comp_apply, AlgEquiv.coe_toAlgHom]
      rw [map_mul, t.commutes, map_mul, AlgHom.commutes, mul_assoc]
  have _ : FiniteDimensional W.FunctionField Y := hcov.finiteDimensional
  have _ : Algebra.IsAlgebraic W.FunctionField Y := Algebra.IsAlgebraic.of_finite W.FunctionField Y
  let y_to_WΩ : Y →ₐ[W.FunctionField] Ω := IsAlgClosed.lift
  have hcomp : ((y_to_WΩ.toRingHom).comp (algebraMap (ZMod p) Y)) = algebraMap (ZMod p) Ω := by
    ext c
    rw [RingHom.comp_apply, IsScalarTower.algebraMap_apply (ZMod p) W.FunctionField Y,
      AlgHom.toRingHom_eq_coe, RingHom.coe_coe, y_to_WΩ.commutes,
      IsScalarTower.algebraMap_apply W.FunctionField F Ω,
      ← IsScalarTower.algebraMap_apply (ZMod p) W.FunctionField F,
      ← IsScalarTower.algebraMap_apply (ZMod p) F Ω]
  let y_to_Ω : Y →ₐ[ZMod p] Ω :=
    { y_to_WΩ.toRingHom with commutes' := fun c ↦ RingHom.congr_fun hcomp c }
  exact ⟨y_to_Ω, fun w ↦ y_to_WΩ.commutes w⟩

private noncomputable def factorGaloisEquiv
    {p : ℕ} [Fact p.Prime] {E : EllipticModelℤ} {C : HyperellipticCurveData}
    {d₀ : ZMod p} (hd₀ : d₀ ≠ 0)
    [Fact (Irreducible (twistCurvePoly (ZMod p)
      (Polynomial.map (Int.castRingHom (ZMod p)) C.g) d₀))]
    (ϕ : OddMorphismData E C.g) (hpϕ : ϕ.HasGoodReductionAt p)
    (t : (E.twistCurve d₀).toAffine.FunctionField ≃ₐ[ZMod p]
      (E.twistCurve d₀).toAffine.FunctionField)
    (Y : Type*) [Field Y] [Algebra (ZMod p) Y]
    [Algebra (E.twistCurve d₀).toAffine.FunctionField Y]
    [IsScalarTower (ZMod p) (E.twistCurve d₀).toAffine.FunctionField Y]
    (hcov : IsUnramifiedAbelianCover (ZMod p) (E.twistCurve d₀).toAffine.FunctionField Y)
    {Ω : Type*} [Field Ω]
    [Algebra (HyperellipticField (ZMod p) (Polynomial.map (Int.castRingHom (ZMod p)) C.g) d₀) Ω]
    [Algebra (ZMod p) Ω]
    (y_to_Ω : Y →ₐ[ZMod p] Ω)
    (hy_compat : ∀ w : (E.twistCurve d₀).toAffine.FunctionField,
      y_to_Ω (algebraMap (E.twistCurve d₀).toAffine.FunctionField Y w) =
        algebraMap (HyperellipticField (ZMod p) (Polynomial.map (Int.castRingHom (ZMod p)) C.g) d₀) Ω
          (ϕ.pullbackAlgHom (ZMod p) d₀ (hpϕ.xDenK_ne_zero_of_algebra (ZMod p))
            (hpϕ.rDenK_ne_zero_of_algebra (ZMod p))
            (ϕ.twistXRat_ne_C_of_xRat_ne_C hd₀ (hpϕ.xRat_ne_C_of_algebra (ZMod p))) (t w)))
    (hrank :
      Module.finrank (HyperellipticField (ZMod p) (Polynomial.map (Int.castRingHom (ZMod p)) C.g) d₀)
        ↥(IntermediateField.adjoin
          (HyperellipticField (ZMod p) (Polynomial.map (Int.castRingHom (ZMod p)) C.g) d₀)
          (Set.range y_to_Ω)) =
        Module.finrank (E.twistCurve d₀).toAffine.FunctionField Y) :
    Gal(↥(IntermediateField.adjoin
      (HyperellipticField (ZMod p) (Polynomial.map (Int.castRingHom (ZMod p)) C.g) d₀)
      (Set.range y_to_Ω)) /
        HyperellipticField (ZMod p) (Polynomial.map (Int.castRingHom (ZMod p)) C.g) d₀) ≃*
      Gal(Y/(E.twistCurve d₀).toAffine.FunctionField) := by
  let F := HyperellipticField (ZMod p) (Polynomial.map (Int.castRingHom (ZMod p)) C.g) d₀
  let W := (E.twistCurve d₀).toAffine
  let X : IntermediateField F Ω := IntermediateField.adjoin F (Set.range y_to_Ω)
  let B_tw := TwistedBase W.FunctionField
  let e_B : B_tw ≃ₐ[ZMod p] W.FunctionField := twistedBaseEquiv (ZMod p) W.FunctionField
  let e_tw : B_tw ≃ₐ[ZMod p] W.FunctionField := e_B.trans t.symm
  let _ : Algebra B_tw Y := Algebra.compHom Y e_tw.toRingHom
  have _ : IsScalarTower (ZMod p) B_tw Y := isScalarTower_compHom_algEquiv e_tw
  obtain ⟨hcovB, h_eBY, hrankB⟩ := isUnramifiedAbelianCover_equiv_gal_finrank e_tw hcov
  let eBY := Classical.choice h_eBY
  let _ : Algebra B_tw F :=
    ((ϕ.pullbackAlgHom (ZMod p) d₀ (hpϕ.xDenK_ne_zero_of_algebra (ZMod p))
      (hpϕ.rDenK_ne_zero_of_algebra (ZMod p))
      (ϕ.twistXRat_ne_C_of_xRat_ne_C hd₀ (hpϕ.xRat_ne_C_of_algebra (ZMod p)))).comp
        e_B.toAlgHom).toRingHom.toAlgebra
  let _ : Algebra B_tw ↥X := Algebra.compHom ↥X (algebraMap B_tw F)
  have _ : IsScalarTower B_tw F ↥X := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  let y_to_X : Y →ₐ[B_tw] ↥X :=
    { toFun := fun y ↦ ⟨y_to_Ω y, IntermediateField.subset_adjoin F _ ⟨y, rfl⟩⟩
      map_one' := Subtype.ext (map_one y_to_Ω)
      map_mul' := fun a b ↦ Subtype.ext (map_mul y_to_Ω a b)
      map_zero' := Subtype.ext (map_zero y_to_Ω)
      map_add' := fun a b ↦ Subtype.ext (map_add y_to_Ω a b)
      commutes' := fun b ↦ Subtype.ext (by
        change y_to_Ω (algebraMap W.FunctionField Y (t.symm (e_B b))) =
          algebraMap F Ω (ϕ.pullbackAlgHom (ZMod p) d₀ (hpϕ.xDenK_ne_zero_of_algebra (ZMod p))
            (hpϕ.rDenK_ne_zero_of_algebra (ZMod p))
            (ϕ.twistXRat_ne_C_of_xRat_ne_C hd₀ (hpϕ.xRat_ne_C_of_algebra (ZMod p))) (e_B b))
        rw [hy_compat (t.symm (e_B b)), t.apply_symm_apply] ) }
  let _ : Algebra Y ↥X := y_to_X.toRingHom.toAlgebra
  have _ : IsScalarTower B_tw Y ↥X := IsScalarTower.mk fun b y x ↦ Subtype.ext (by
    simp only [Algebra.smul_def, RingHom.algebraMap_toAlgebra, X.coe_mul]
    have hb : (algebraMap B_tw ↥X b : Ω) = y_to_Ω (algebraMap B_tw Y b) :=
      (congrArg Subtype.val (y_to_X.commutes b)).symm
    change y_to_Ω (algebraMap B_tw Y b * y) * (x : Ω) =
      (algebraMap B_tw ↥X b : Ω) * (y_to_Ω y * (x : Ω))
    rw [map_mul, hb, mul_assoc])
  have _ : FiniteDimensional B_tw Y := hcovB.finiteDimensional
  have _ : IsGalois B_tw Y := hcovB.isGalois
  have _ : FiniteDimensional F ↥X := Module.finite_of_finrank_pos (by
    rw [hrank]; have _ := hcov.finiteDimensional; exact Module.finrank_pos)
  have _ : Algebra.IsAlgebraic F ↥X := Algebra.IsAlgebraic.of_finite F ↥X
  have hgen : Algebra.adjoin F (Set.range (algebraMap Y ↥X)) = ⊤ :=
    algebra_adjoin_range_eq_top_of_adjoin y_to_Ω X rfl (fun _ ↦ rfl)
  exact (pullbackCompositumGaloisEquiv hgen (hrank.trans hrankB.symm)).trans eBY

private structure AlgClosureLiftSetup (C : HyperellipticCurveData) (p : ℕ) [Fact p.Prime]
    (d₀ : ZMod p)
    [Fact (Irreducible (twistCurvePoly (ZMod p) (Polynomial.map (Int.castRingHom (ZMod p)) C.g) d₀))]
    [Fact (Irreducible (twistCurvePoly (AlgebraicClosure (ZMod p))
      (Polynomial.map (Int.castRingHom (AlgebraicClosure (ZMod p))) C.g) 1))] where
  lam : (AlgebraicClosure (ZMod p))ˣ
  hlam : (1 : AlgebraicClosure (ZMod p)) * (lam : AlgebraicClosure (ZMod p)) ^ 2 =
    algebraMap (ZMod p) (AlgebraicClosure (ZMod p)) d₀
  f₁_to_Ω :
    let _ := (baseChangeToOneHom C lam hlam).toRingHom.toAlgebra
    HyperellipticField (AlgebraicClosure (ZMod p))
      (Polynomial.map (Int.castRingHom (AlgebraicClosure (ZMod p))) C.g) 1 →ₐ[
        HyperellipticField (ZMod p) (Polynomial.map (Int.castRingHom (ZMod p)) C.g) d₀]
      AlgebraicClosure (HyperellipticField (ZMod p)
        (Polynomial.map (Int.castRingHom (ZMod p)) C.g) d₀)
  k_to_Ω : AlgebraicClosure (ZMod p) →ₐ[ZMod p]
    AlgebraicClosure (HyperellipticField (ZMod p) (Polynomial.map (Int.castRingHom (ZMod p)) C.g) d₀)
  hf₁_k : ∀ c : AlgebraicClosure (ZMod p), f₁_to_Ω (algebraMap _ _ c) = k_to_Ω c

private noncomputable def mkAlgClosureLiftSetup (C : HyperellipticCurveData) (p : ℕ) [Fact p.Prime]
    {d₀ : ZMod p} (hd₀ : d₀ ≠ 0)
    [Fact (Irreducible (twistCurvePoly (ZMod p) (Polynomial.map (Int.castRingHom (ZMod p)) C.g) d₀))]
    [Fact (Irreducible (twistCurvePoly (AlgebraicClosure (ZMod p))
      (Polynomial.map (Int.castRingHom (AlgebraicClosure (ZMod p))) C.g) 1))] :
    AlgClosureLiftSetup C p d₀ :=
  have hlam_ex := exists_twistScaleParam p hd₀
  let lam := Classical.choose hlam_ex
  have hlam := Classical.choose_spec hlam_ex
  let _ := (baseChangeToOneHom C lam hlam).toRingHom.toAlgebra
  have _ : Algebra.IsAlgebraic _ _ := hyperellipticField_isAlgebraic_baseChange C lam hlam
  let f₁_to_Ω : _ →ₐ[_] _ := IsAlgClosed.lift
  let k_to_Ω := (f₁_to_Ω.restrictScalars (ZMod p)).comp (IsScalarTower.toAlgHom (ZMod p) _ _)
  ⟨lam, hlam, f₁_to_Ω, k_to_Ω, fun _ ↦ rfl⟩

end LiftAndFactorGal

/-! ## Section 4.1: Geometric Connectedness and Pullback Covers (Lemma 4.1) -/

section Section41Main

section Section41Standard

/-- Lemma 4.1 (subcover, single-factor existential form over `F = 𝔽_p(C_{d₀})`):
Pullback compositum of a single unramified abelian subcover `Y / E_{d₀}` of degree coprime to
`p * H.c_ker` along `ϕ₁ ∘ t` is an unramified abelian cover `X / F` with `Gal(X/F) ≃* Gal(Y/E_{d₀})`. -/
theorem lemma_4_1_single
    (H : HypothesesH0ToH2) {p : ℕ} [Fact p.Prime] (hp₀ : H.P₀ ≤ p)
    {d₀ : ZMod p} (hd₀ : d₀ ≠ 0)
    [Fact (Irreducible (twistCurvePoly (ZMod p)
      (Polynomial.map (Int.castRingHom (ZMod p)) H.C.g) d₀))]
    (t : (H.E.twistCurve d₀).toAffine.FunctionField ≃ₐ[ZMod p]
      (H.E.twistCurve d₀).toAffine.FunctionField)
    (Y : Type*) [Field Y] [Algebra (ZMod p) Y]
    [Algebra (H.E.twistCurve d₀).toAffine.FunctionField Y]
    [IsScalarTower (ZMod p) (H.E.twistCurve d₀).toAffine.FunctionField Y]
    (hcov : IsUnramifiedAbelianCover (ZMod p) (H.E.twistCurve d₀).toAffine.FunctionField Y)
    (hcop : Nat.Coprime (Module.finrank (H.E.twistCurve d₀).toAffine.FunctionField Y) (p * H.c_ker)) :
    let F := HyperellipticField (ZMod p) (Polynomial.map (Int.castRingHom (ZMod p)) H.C.g) d₀
    ∃ (X : Type) (_ : Field X) (_ : Algebra (ZMod p) X) (_ : Algebra F X)
      (_ : IsScalarTower (ZMod p) F X),
      IsUnramifiedAbelianCover (ZMod p) F X ∧
      Nonempty (Gal(X/F) ≃* Gal(Y/(H.E.twistCurve d₀).toAffine.FunctionField)) := by
  intro F
  have hp₁ := H.good₁ p hp₀ Fact.out
  let k := AlgebraicClosure (ZMod p)
  have _ : Fact (Irreducible (twistCurvePoly k (Polynomial.map (Int.castRingHom k) H.C.g) 1)) :=
    ⟨hyperelliptic_good_irreducible_one_k H.C hp₁.curve_good⟩
  let Ω := AlgebraicClosure F
  obtain ⟨lam, hlam, f₁_to_Ω, k_to_Ω, hf₁_k⟩ := mkAlgClosureLiftSetup H.C p hd₀
  let F₁ := HyperellipticField k (Polynomial.map (Int.castRingHom k) H.C.g) 1
  let _ : Algebra F F₁ := (baseChangeToOneHom H.C lam hlam).toRingHom.toAlgebra
  let _ : Algebra k Ω := k_to_Ω.toRingHom.toAlgebra
  have _ : IsScalarTower (ZMod p) k Ω := isScalarTower_of_algHom k_to_Ω
  obtain ⟨y_to_Ω, hy_compat⟩ := liftSubcoverToAlgClosure hd₀ H.ϕ₁ hp₁ t Y hcov
  have hcop_c : Nat.Coprime (Module.finrank (H.E.twistCurve d₀).toAffine.FunctionField Y) H.c_ker :=
    hcop.coprime_dvd_right (dvd_mul_left H.c_ker p)
  have hcop_p : Nat.Coprime (Module.finrank (H.E.twistCurve d₀).toAffine.FunctionField Y) p :=
    hcop.coprime_dvd_right (dvd_mul_right p H.c_ker)
  let f₁_k_hom : F₁ →ₐ[k] Ω := { f₁_to_Ω with commutes' := hf₁_k }
  let W₁ := (H.E.twistCurve (1 : k)).toAffine
  let w_to_Ω : W₁.FunctionField →ₐ[k] Ω := f₁_k_hom.comp (pullbackOneAlgHom H.ϕ₁ hp₁)
  let W_k := w_to_Ω.fieldRange
  let Y_k := IntermediateField.adjoin k (Set.range y_to_Ω)
  let F_k := IntermediateField.adjoin k (Set.range (algebraMap F Ω))
  obtain ⟨hWY, _, _, hrank_WY, _, _, _⟩ :=
    constant_extension_pullback_unramified hd₀ lam hlam f₁_to_Ω hf₁_k H.ϕ₁ hp₁ t Y hcov
      y_to_Ω hy_compat
  have _ : (H.E.twistCurve (1 : k)).IsElliptic := by
    have _ := isElliptic_of_goodReduction_algebra H.E hp₁.elliptic_good k
    exact isElliptic_twist_of_isElliptic H.E one_ne_zero
  obtain ⟨hcovX, hrankX⟩ := lemma_4_1_single_of_embed_p_disjoint H hp₀ hd₀ H.ϕ₁ hp₁
    t Y hcov (kill_of_coprime_c_ker_left H hp₀ hcop_c)
    y_to_Ω hy_compat lam hlam f₁_to_Ω hf₁_k W_k Y_k F_k rfl rfl rfl
    (coprime_p_no_degree_p_subcover_of_compat hcov.finrank_pos hcop_p hWY hrank_WY)
  let X : IntermediateField F Ω := IntermediateField.adjoin F (Set.range y_to_Ω)
  exact ⟨↥X, inferInstance, inferInstance, inferInstance, inferInstance, hcovX,
    ⟨factorGaloisEquiv hd₀ H.ϕ₁ hp₁ t Y hcov y_to_Ω hy_compat hrankX⟩⟩

/-- Explicit `p`-primary disjointness condition over an algebraically closed extension `Ω` of
`k = 𝔽̄_p`, used when cover degrees are divisible by `p`. -/
def PDisjointAt {k Ω : Type*} [Field k] [Field Ω] [Algebra k Ω]
    (W₁_k Y₁_k W₂_k Y₂_k F_k : IntermediateField k Ω) (p : ℕ) : Prop :=
  (∀ (_hWY₁ : W₁_k ≤ Y₁_k) [Algebra W₁_k Y₁_k],
    (∀ w : W₁_k, (algebraMap W₁_k Y₁_k w : Ω) = (w : Ω)) →
    ∀ K₀ : IntermediateField W₁_k Y₁_k,
      Module.finrank W₁_k K₀ = p → ¬ (∀ x : K₀, ((x : Y₁_k) : Ω) ∈ F_k)) ∧
  (∀ (_hWY₂ : W₂_k ≤ Y₂_k) [Algebra W₂_k Y₂_k],
    (∀ w : W₂_k, (algebraMap W₂_k Y₂_k w : Ω) = (w : Ω)) →
    ∀ K₀ : IntermediateField W₂_k Y₂_k,
      Module.finrank W₂_k K₀ = p → ¬ (∀ x : K₀, ((x : Y₂_k) : Ω) ∈ F_k)) ∧
  (∀ (K₀ : IntermediateField k Ω) (_hFK₀ : F_k ≤ K₀) [Algebra F_k K₀],
    (∀ f : F_k, (algebraMap F_k K₀ f : Ω) = (f : Ω)) →
    K₀ ≤ F_k ⊔ Y₁_k → K₀ ≤ F_k ⊔ Y₂_k → Module.finrank F_k K₀ ≠ p)

/-- Lemma 4.1 (subcover, existential form with explicit `p`-disjointness):
Covers the `p ∣ deg` case when `p`-disjointness over `𝔽̄_p` is given explicitly. -/
theorem lemma_4_1_subcover_of_p_disjoint
    (H : HypothesesH0ToH2) {p : ℕ} [Fact p.Prime] (hp₀ : H.P₀ ≤ p)
    {d₀ : ZMod p} (hd₀ : d₀ ≠ 0)
    [Fact (Irreducible (twistCurvePoly (ZMod p)
      (Polynomial.map (Int.castRingHom (ZMod p)) H.C.g) d₀))]
    (t₁ t₂ : (H.E.twistCurve d₀).toAffine.FunctionField ≃ₐ[ZMod p]
      (H.E.twistCurve d₀).toAffine.FunctionField)
    (Y₁ Y₂ : Type*) [Field Y₁] [Field Y₂] [Algebra (ZMod p) Y₁] [Algebra (ZMod p) Y₂]
    [Algebra (H.E.twistCurve d₀).toAffine.FunctionField Y₁]
    [Algebra (H.E.twistCurve d₀).toAffine.FunctionField Y₂]
    [IsScalarTower (ZMod p) (H.E.twistCurve d₀).toAffine.FunctionField Y₁]
    [IsScalarTower (ZMod p) (H.E.twistCurve d₀).toAffine.FunctionField Y₂]
    (hcov₁ : IsUnramifiedAbelianCover (ZMod p) (H.E.twistCurve d₀).toAffine.FunctionField Y₁)
    (hcov₂ : IsUnramifiedAbelianCover (ZMod p) (H.E.twistCurve d₀).toAffine.FunctionField Y₂)
    (hcop₁ : Nat.Coprime (Module.finrank (H.E.twistCurve d₀).toAffine.FunctionField Y₁) H.c_ker)
    (hcop₂ : Nat.Coprime (Module.finrank (H.E.twistCurve d₀).toAffine.FunctionField Y₂) H.c_ker)
    (hp_disj :
      let F := HyperellipticField (ZMod p) (Polynomial.map (Int.castRingHom (ZMod p)) H.C.g) d₀
      let Ω := AlgebraicClosure F
      let k := AlgebraicClosure (ZMod p)
      let W := (H.E.twistCurve d₀).toAffine
      let hp₁ := H.good₁ p hp₀ Fact.out
      let hp₂ := H.good₂ p hp₀ Fact.out
      ∀ (i_k : k →ₐ[ZMod p] Ω),
        let _ : Algebra k Ω := i_k.toRingHom.toAlgebra
        ∀ (y₁_to_Ω : Y₁ →ₐ[ZMod p] Ω) (y₂_to_Ω : Y₂ →ₐ[ZMod p] Ω),
          (∀ w : W.FunctionField, y₁_to_Ω (algebraMap W.FunctionField Y₁ w) =
            algebraMap F Ω (H.ϕ₁.pullbackAlgHom (ZMod p) d₀ (hp₁.xDenK_ne_zero_of_algebra (ZMod p))
              (hp₁.rDenK_ne_zero_of_algebra (ZMod p))
              (H.ϕ₁.twistXRat_ne_C_of_xRat_ne_C hd₀ (hp₁.xRat_ne_C_of_algebra (ZMod p))) (t₁ w))) →
          (∀ w : W.FunctionField, y₂_to_Ω (algebraMap W.FunctionField Y₂ w) =
            algebraMap F Ω (H.ϕ₂.pullbackAlgHom (ZMod p) d₀ (hp₂.xDenK_ne_zero_of_algebra (ZMod p))
              (hp₂.rDenK_ne_zero_of_algebra (ZMod p))
              (H.ϕ₂.twistXRat_ne_C_of_xRat_ne_C hd₀ (hp₂.xRat_ne_C_of_algebra (ZMod p))) (t₂ w))) →
          ∀ (W₁_k Y₁_k W₂_k Y₂_k F_k : IntermediateField k Ω),
            F_k = IntermediateField.adjoin k (Set.range (algebraMap F Ω)) →
            W₁_k = IntermediateField.adjoin k (Set.range fun w : W.FunctionField ↦
              y₁_to_Ω (algebraMap W.FunctionField Y₁ (t₁.symm w))) →
            W₂_k = IntermediateField.adjoin k (Set.range fun w : W.FunctionField ↦
              y₂_to_Ω (algebraMap W.FunctionField Y₂ (t₂.symm w))) →
            Y₁_k = IntermediateField.adjoin k (Set.range y₁_to_Ω) →
            Y₂_k = IntermediateField.adjoin k (Set.range y₂_to_Ω) →
            PDisjointAt W₁_k Y₁_k W₂_k Y₂_k F_k p) :
    let F := HyperellipticField (ZMod p) (Polynomial.map (Int.castRingHom (ZMod p)) H.C.g) d₀
    ∃ (X : Type) (_ : Field X) (_ : Algebra (ZMod p) X) (_ : Algebra F X)
      (_ : IsScalarTower (ZMod p) F X),
      IsUnramifiedAbelianCover (ZMod p) F X ∧
      Nonempty (Gal(X/F) ≃*
        Gal(Y₁/(H.E.twistCurve d₀).toAffine.FunctionField) ×
          Gal(Y₂/(H.E.twistCurve d₀).toAffine.FunctionField)) := by
  intro F
  have hp₁ := H.good₁ p hp₀ Fact.out
  have hp₂ := H.good₂ p hp₀ Fact.out
  let k := AlgebraicClosure (ZMod p)
  have _ : Fact (Irreducible (twistCurvePoly k (Polynomial.map (Int.castRingHom k) H.C.g) 1)) :=
    ⟨hyperelliptic_good_irreducible_one_k H.C hp₁.curve_good⟩
  let Ω := AlgebraicClosure F
  obtain ⟨lam, hlam, f₁_to_Ω, k_to_Ω, hf₁_k⟩ := mkAlgClosureLiftSetup H.C p hd₀
  let F₁ := HyperellipticField k (Polynomial.map (Int.castRingHom k) H.C.g) 1
  let _ : Algebra F F₁ := (baseChangeToOneHom H.C lam hlam).toRingHom.toAlgebra
  let _ : Algebra k Ω := k_to_Ω.toRingHom.toAlgebra
  have _ : IsScalarTower (ZMod p) k Ω := isScalarTower_of_algHom k_to_Ω
  obtain ⟨y₁_to_Ω, hy₁_compat⟩ := liftSubcoverToAlgClosure hd₀ H.ϕ₁ hp₁ t₁ Y₁ hcov₁
  obtain ⟨y₂_to_Ω, hy₂_compat⟩ := liftSubcoverToAlgClosure hd₀ H.ϕ₂ hp₂ t₂ Y₂ hcov₂
  let W := (H.E.twistCurve d₀).toAffine
  let f₁_k_hom : F₁ →ₐ[k] Ω := { f₁_to_Ω with commutes' := hf₁_k }
  let W₁ := (H.E.twistCurve (1 : k)).toAffine
  let w₁_to_Ω : W₁.FunctionField →ₐ[k] Ω := f₁_k_hom.comp (pullbackOneAlgHom H.ϕ₁ hp₁)
  let w₂_to_Ω : W₁.FunctionField →ₐ[k] Ω := f₁_k_hom.comp (pullbackOneAlgHom H.ϕ₂ hp₂)
  let W₁_k := w₁_to_Ω.fieldRange
  let W₂_k := w₂_to_Ω.fieldRange
  let Y₁_k := IntermediateField.adjoin k (Set.range y₁_to_Ω)
  let Y₂_k := IntermediateField.adjoin k (Set.range y₂_to_Ω)
  let F_k := IntermediateField.adjoin k (Set.range (algebraMap F Ω))
  have hW₁_adj : W₁_k = IntermediateField.adjoin k (Set.range fun w : W.FunctionField ↦
      y₁_to_Ω (algebraMap W.FunctionField Y₁ (t₁.symm w))) :=
    fieldRange_eq_adjoin_of_adjoin_top (ellipticBaseChangeToOneHom H.E lam hlam) w₁_to_Ω _
      (adjoin_ellipticBaseChangeToOneHom_eq_top H.E lam hlam) fun w ↦ by
        rw [hy₁_compat (t₁.symm w), t₁.apply_symm_apply]
        change f₁_to_Ω (pullbackOneAlgHom H.ϕ₁ hp₁ (ellipticBaseChangeToOneHom H.E lam hlam w)) = _
        rw [← baseChangeToOneHom_comp_pullbackAlgHom H.ϕ₁ hp₁ hd₀ lam hlam w]
        exact f₁_to_Ω.commutes _
  have hW₂_adj : W₂_k = IntermediateField.adjoin k (Set.range fun w : W.FunctionField ↦
      y₂_to_Ω (algebraMap W.FunctionField Y₂ (t₂.symm w))) :=
    fieldRange_eq_adjoin_of_adjoin_top (ellipticBaseChangeToOneHom H.E lam hlam) w₂_to_Ω _
      (adjoin_ellipticBaseChangeToOneHom_eq_top H.E lam hlam) fun w ↦ by
        rw [hy₂_compat (t₂.symm w), t₂.apply_symm_apply]
        change f₁_to_Ω (pullbackOneAlgHom H.ϕ₂ hp₂ (ellipticBaseChangeToOneHom H.E lam hlam w)) = _
        rw [← baseChangeToOneHom_comp_pullbackAlgHom H.ϕ₂ hp₂ hd₀ lam hlam w]
        exact f₁_to_Ω.commutes _
  obtain ⟨hd₁, hd₂, hd_pair⟩ := hp_disj k_to_Ω y₁_to_Ω y₂_to_Ω hy₁_compat hy₂_compat
    W₁_k Y₁_k W₂_k Y₂_k F_k rfl hW₁_adj hW₂_adj rfl rfl
  obtain ⟨hcovX₁, hcovX₂, hcov_pair, hld, hrankX₁, hrankX₂, _⟩ :=
    lemma_4_1_subcover_of_embed_p_disjoint H hp₀ hd₀ t₁ t₂ Y₁ Y₂ hcov₁ hcov₂ hcop₁ hcop₂
      y₁_to_Ω y₂_to_Ω hy₁_compat hy₂_compat lam hlam f₁_to_Ω hf₁_k
      W₁_k Y₁_k W₂_k Y₂_k F_k rfl rfl rfl rfl rfl hd₁ hd₂ hd_pair
  let X₁ : IntermediateField F Ω := IntermediateField.adjoin F (Set.range y₁_to_Ω)
  let X₂ : IntermediateField F Ω := IntermediateField.adjoin F (Set.range y₂_to_Ω)
  have _ : FiniteDimensional F ↥X₁ := hcovX₁.finiteDimensional
  have _ : FiniteDimensional F ↥X₂ := hcovX₂.finiteDimensional
  have _ : IsGalois F ↥X₁ := hcovX₁.isGalois
  have _ : IsGalois F ↥X₂ := hcovX₂.isGalois
  let e_prod : Gal(↥(X₁ ⊔ X₂)/F) ≃* Gal(↥X₁/F) × Gal(↥X₂/F) :=
    compositumGaloisEquivProd X₁ X₂ hld
  let e_gal₁ := factorGaloisEquiv hd₀ H.ϕ₁ hp₁ t₁ Y₁ hcov₁ y₁_to_Ω hy₁_compat hrankX₁
  let e_gal₂ := factorGaloisEquiv hd₀ H.ϕ₂ hp₂ t₂ Y₂ hcov₂ y₂_to_Ω hy₂_compat hrankX₂
  exact ⟨↥(X₁ ⊔ X₂), inferInstance, inferInstance, inferInstance, inferInstance,
    hcov_pair, ⟨e_prod.trans (MulEquiv.prodCongr e_gal₁ e_gal₂)⟩⟩

/-- Lemma 4.1 (subcover, existential form over `F = 𝔽_p(C_{d₀})`):
Pullback compositum of two unramified abelian subcovers `Y₁, Y₂ / E_{d₀}` of degrees coprime to
`p * H.c_ker` along `(ϕ₁ ∘ t₁, ϕ₂ ∘ t₂)` is an unramified abelian cover `X / F` with Galois
group isomorphic to `Gal(Y₁ / E_{d₀}) × Gal(Y₂ / E_{d₀})`. -/
theorem lemma_4_1_subcover
    (H : HypothesesH0ToH2) {p : ℕ} [Fact p.Prime] (hp₀ : H.P₀ ≤ p)
    {d₀ : ZMod p} (hd₀ : d₀ ≠ 0)
    [Fact (Irreducible (twistCurvePoly (ZMod p)
      (Polynomial.map (Int.castRingHom (ZMod p)) H.C.g) d₀))]
    (t₁ t₂ : (H.E.twistCurve d₀).toAffine.FunctionField ≃ₐ[ZMod p]
      (H.E.twistCurve d₀).toAffine.FunctionField)
    (Y₁ Y₂ : Type*) [Field Y₁] [Field Y₂] [Algebra (ZMod p) Y₁] [Algebra (ZMod p) Y₂]
    [Algebra (H.E.twistCurve d₀).toAffine.FunctionField Y₁]
    [Algebra (H.E.twistCurve d₀).toAffine.FunctionField Y₂]
    [IsScalarTower (ZMod p) (H.E.twistCurve d₀).toAffine.FunctionField Y₁]
    [IsScalarTower (ZMod p) (H.E.twistCurve d₀).toAffine.FunctionField Y₂]
    (hcov₁ : IsUnramifiedAbelianCover (ZMod p) (H.E.twistCurve d₀).toAffine.FunctionField Y₁)
    (hcov₂ : IsUnramifiedAbelianCover (ZMod p) (H.E.twistCurve d₀).toAffine.FunctionField Y₂)
    (hcop₁ : Nat.Coprime (Module.finrank (H.E.twistCurve d₀).toAffine.FunctionField Y₁) (p * H.c_ker))
    (hcop₂ : Nat.Coprime (Module.finrank (H.E.twistCurve d₀).toAffine.FunctionField Y₂) (p * H.c_ker)) :
    let F := HyperellipticField (ZMod p) (Polynomial.map (Int.castRingHom (ZMod p)) H.C.g) d₀
    ∃ (X : Type) (_ : Field X) (_ : Algebra (ZMod p) X) (_ : Algebra F X)
      (_ : IsScalarTower (ZMod p) F X),
      IsUnramifiedAbelianCover (ZMod p) F X ∧
      Nonempty (Gal(X/F) ≃*
        Gal(Y₁/(H.E.twistCurve d₀).toAffine.FunctionField) ×
          Gal(Y₂/(H.E.twistCurve d₀).toAffine.FunctionField)) := by
  intro F
  have hp₁ := H.good₁ p hp₀ Fact.out
  have hp₂ := H.good₂ p hp₀ Fact.out
  let k := AlgebraicClosure (ZMod p)
  have _ : Fact (Irreducible (twistCurvePoly k (Polynomial.map (Int.castRingHom k) H.C.g) 1)) :=
    ⟨hyperelliptic_good_irreducible_one_k H.C hp₁.curve_good⟩
  let Ω := AlgebraicClosure F
  obtain ⟨lam, hlam, f₁_to_Ω, k_to_Ω, hf₁_k⟩ := mkAlgClosureLiftSetup H.C p hd₀
  let _ : Algebra k Ω := k_to_Ω.toRingHom.toAlgebra
  have _ : IsScalarTower (ZMod p) k Ω := isScalarTower_of_algHom k_to_Ω
  obtain ⟨y₁_to_Ω, hy₁_compat⟩ := liftSubcoverToAlgClosure hd₀ H.ϕ₁ hp₁ t₁ Y₁ hcov₁
  obtain ⟨y₂_to_Ω, hy₂_compat⟩ := liftSubcoverToAlgClosure hd₀ H.ϕ₂ hp₂ t₂ Y₂ hcov₂
  obtain ⟨hcovX₁, hcovX₂, hcov_pair, hld, hrankX₁, hrankX₂, _⟩ :=
    lemma_4_1_subcover_of_embed H hp₀ hd₀ t₁ t₂ Y₁ Y₂ hcov₁ hcov₂ hcop₁ hcop₂
      y₁_to_Ω y₂_to_Ω hy₁_compat hy₂_compat lam hlam f₁_to_Ω hf₁_k
  let X₁ : IntermediateField F Ω := IntermediateField.adjoin F (Set.range y₁_to_Ω)
  let X₂ : IntermediateField F Ω := IntermediateField.adjoin F (Set.range y₂_to_Ω)
  have _ : FiniteDimensional F ↥X₁ := hcovX₁.finiteDimensional
  have _ : FiniteDimensional F ↥X₂ := hcovX₂.finiteDimensional
  have _ : IsGalois F ↥X₁ := hcovX₁.isGalois
  have _ : IsGalois F ↥X₂ := hcovX₂.isGalois
  let e_prod : Gal(↥(X₁ ⊔ X₂)/F) ≃* Gal(↥X₁/F) × Gal(↥X₂/F) :=
    compositumGaloisEquivProd X₁ X₂ hld
  let e_gal₁ := factorGaloisEquiv hd₀ H.ϕ₁ hp₁ t₁ Y₁ hcov₁ y₁_to_Ω hy₁_compat hrankX₁
  let e_gal₂ := factorGaloisEquiv hd₀ H.ϕ₂ hp₂ t₂ Y₂ hcov₂ y₂_to_Ω hy₂_compat hrankX₂
  exact ⟨↥(X₁ ⊔ X₂), inferInstance, inferInstance, inferInstance, inferInstance,
    hcov_pair, ⟨e_prod.trans (MulEquiv.prodCongr e_gal₁ e_gal₂)⟩⟩

/-- Lemma 4.1 (isogeny form):
Given two separable isogenies `φ₁ : B₁ → E_{d₀}` and `φ₂ : B₂ → E_{d₀}` of degrees coprime to
`p * H.c_ker` (shifted by automorphisms `t₁, t₂`), their pullback compositum over `F = 𝔽_p(C_{d₀})`
is an unramified abelian cover with Galois group `Multiplicative φ₁.ker × Multiplicative φ₂.ker`. -/
theorem lemma_4_1
    (H : HypothesesH0ToH2) {p : ℕ} [Fact p.Prime] (hp₀ : H.P₀ ≤ p)
    {d₀ : ZMod p} (hd₀ : d₀ ≠ 0)
    [Fact (Irreducible (twistCurvePoly (ZMod p)
      (Polynomial.map (Int.castRingHom (ZMod p)) H.C.g) d₀))]
    {B₁ B₂ : WeierstrassCurve.Affine (ZMod p)} [B₁.IsElliptic] [B₂.IsElliptic]
    (φ₁ : TauCeti.Isogeny B₁ (H.E.twistCurve d₀).toAffine)
    (φ₂ : TauCeti.Isogeny B₂ (H.E.twistCurve d₀).toAffine)
    (hker₁ : Nat.card ↥φ₁.ker = φ₁.degree)
    (hker₂ : Nat.card ↥φ₂.ker = φ₂.degree)
    (hcop₁ : Nat.Coprime φ₁.degree (p * H.c_ker))
    (hcop₂ : Nat.Coprime φ₂.degree (p * H.c_ker))
    (t₁ t₂ : (H.E.twistCurve d₀).toAffine.FunctionField ≃ₐ[ZMod p]
      (H.E.twistCurve d₀).toAffine.FunctionField := AlgEquiv.refl) :
    let F := HyperellipticField (ZMod p) (Polynomial.map (Int.castRingHom (ZMod p)) H.C.g) d₀
    ∃ (X : Type) (_ : Field X) (_ : Algebra (ZMod p) X) (_ : Algebra F X)
      (_ : IsScalarTower (ZMod p) F X),
      IsUnramifiedAbelianCover (ZMod p) F X ∧
      Nonempty (Gal(X/F) ≃* Multiplicative ↥φ₁.ker × Multiplicative ↥φ₂.ker) := by
  intro F
  have hp₁ := H.good₁ p hp₀ Fact.out
  have _ : (H.E.twistCurve d₀).IsElliptic := isElliptic_twist_zmod_of_ne_zero hp₁.elliptic_good hd₀
  let W := (H.E.twistCurve d₀).toAffine
  let _ : Algebra W.FunctionField B₁.FunctionField :=
    Algebra.compHom B₁.FunctionField φ₁.fieldPullback.equivFieldRange.toRingHom
  have _ : IsScalarTower (ZMod p) W.FunctionField B₁.FunctionField :=
    isScalarTower_compHom_algEquiv φ₁.fieldPullback.equivFieldRange
  let _ : Algebra W.FunctionField B₂.FunctionField :=
    Algebra.compHom B₂.FunctionField φ₂.fieldPullback.equivFieldRange.toRingHom
  have _ : IsScalarTower (ZMod p) W.FunctionField B₂.FunctionField :=
    isScalarTower_compHom_algEquiv φ₂.fieldPullback.equivFieldRange
  obtain ⟨hcov₁, ⟨e_gal₁⟩, _⟩ := isUnramifiedAbelianCover_equiv_gal_finrank
    φ₁.fieldPullback.equivFieldRange (isUnramifiedAbelianCover_of_isogeny_fieldRange φ₁ hker₁)
  obtain ⟨hcov₂, ⟨e_gal₂⟩, _⟩ := isUnramifiedAbelianCover_equiv_gal_finrank
    φ₂.fieldPullback.equivFieldRange (isUnramifiedAbelianCover_of_isogeny_fieldRange φ₂ hker₂)
  have e₁ : Gal(B₁.FunctionField/W.FunctionField) ≃* Multiplicative ↥φ₁.ker :=
    e_gal₁.trans (isogenyGaloisEquivKerFieldRange φ₁ hker₁).symm
  have e₂ : Gal(B₂.FunctionField/W.FunctionField) ≃* Multiplicative ↥φ₂.ker :=
    e_gal₂.trans (isogenyGaloisEquivKerFieldRange φ₂ hker₂).symm
  have hdeg₁ : Module.finrank W.FunctionField B₁.FunctionField = φ₁.degree := by
    have _ : FiniteDimensional W.FunctionField B₁.FunctionField := hcov₁.finiteDimensional
    have _ : IsGalois W.FunctionField B₁.FunctionField := hcov₁.isGalois
    rw [← IsGalois.card_aut_eq_finrank W.FunctionField B₁.FunctionField,
      Nat.card_congr e₁.toEquiv, Nat.card_congr Multiplicative.toAdd, hker₁]
  have hdeg₂ : Module.finrank W.FunctionField B₂.FunctionField = φ₂.degree := by
    have _ : FiniteDimensional W.FunctionField B₂.FunctionField := hcov₂.finiteDimensional
    have _ : IsGalois W.FunctionField B₂.FunctionField := hcov₂.isGalois
    rw [← IsGalois.card_aut_eq_finrank W.FunctionField B₂.FunctionField,
      Nat.card_congr e₂.toEquiv, Nat.card_congr Multiplicative.toAdd, hker₂]
  obtain ⟨X, hX_field, hX_zmod, hX_F, hX_tower, hcovX, ⟨eX⟩⟩ :=
    lemma_4_1_subcover H hp₀ hd₀ t₁ t₂ B₁.FunctionField B₂.FunctionField hcov₁ hcov₂
      (hdeg₁ ▸ hcop₁) (hdeg₂ ▸ hcop₂)
  exact ⟨X, hX_field, hX_zmod, hX_F, hX_tower, hcovX,
    ⟨eX.trans (MulEquiv.prodCongr e₁ e₂)⟩⟩

end Section41Standard

section Section41H3

/-- Lemma 4.1 (subcover, under `(H3)`): requires only `Nat.Coprime deg p`. -/
theorem lemma_4_1_subcover_h3
    (H : HypothesesH0ToH2) (h3 : HypothesisH3 H) {p : ℕ} [Fact p.Prime] (hp₀ : H.P₀ ≤ p)
    {d₀ : ZMod p} (hd₀ : d₀ ≠ 0)
    [Fact (Irreducible (twistCurvePoly (ZMod p)
      (Polynomial.map (Int.castRingHom (ZMod p)) H.C.g) d₀))]
    (t₁ t₂ : (H.E.twistCurve d₀).toAffine.FunctionField ≃ₐ[ZMod p]
      (H.E.twistCurve d₀).toAffine.FunctionField)
    (Y₁ Y₂ : Type*) [Field Y₁] [Field Y₂] [Algebra (ZMod p) Y₁] [Algebra (ZMod p) Y₂]
    [Algebra (H.E.twistCurve d₀).toAffine.FunctionField Y₁]
    [Algebra (H.E.twistCurve d₀).toAffine.FunctionField Y₂]
    [IsScalarTower (ZMod p) (H.E.twistCurve d₀).toAffine.FunctionField Y₁]
    [IsScalarTower (ZMod p) (H.E.twistCurve d₀).toAffine.FunctionField Y₂]
    (hcov₁ : IsUnramifiedAbelianCover (ZMod p) (H.E.twistCurve d₀).toAffine.FunctionField Y₁)
    (hcov₂ : IsUnramifiedAbelianCover (ZMod p) (H.E.twistCurve d₀).toAffine.FunctionField Y₂)
    (hcop₁ : Nat.Coprime (Module.finrank (H.E.twistCurve d₀).toAffine.FunctionField Y₁) p)
    (hcop₂ : Nat.Coprime (Module.finrank (H.E.twistCurve d₀).toAffine.FunctionField Y₂) p) :
    let F := HyperellipticField (ZMod p) (Polynomial.map (Int.castRingHom (ZMod p)) H.C.g) d₀
    ∃ (X : Type) (_ : Field X) (_ : Algebra (ZMod p) X) (_ : Algebra F X)
      (_ : IsScalarTower (ZMod p) F X),
      IsUnramifiedAbelianCover (ZMod p) F X ∧
      Nonempty (Gal(X/F) ≃*
        Gal(Y₁/(H.E.twistCurve d₀).toAffine.FunctionField) ×
          Gal(Y₂/(H.E.twistCurve d₀).toAffine.FunctionField)) := by
  have h1 : Nat.Coprime (Module.finrank (H.E.twistCurve d₀).toAffine.FunctionField Y₁) (p * H.c_ker) := by
    rw [h3, mul_one]; exact hcop₁
  have h2 : Nat.Coprime (Module.finrank (H.E.twistCurve d₀).toAffine.FunctionField Y₂) (p * H.c_ker) := by
    rw [h3, mul_one]; exact hcop₂
  exact lemma_4_1_subcover H hp₀ hd₀ t₁ t₂ Y₁ Y₂ hcov₁ hcov₂ h1 h2

/-- Lemma 4.1 (isogeny form, under `(H3)`): requires only `Nat.Coprime φᵢ.degree p`. -/
theorem lemma_4_1_h3
    (H : HypothesesH0ToH2) (h3 : HypothesisH3 H) {p : ℕ} [Fact p.Prime] (hp₀ : H.P₀ ≤ p)
    {d₀ : ZMod p} (hd₀ : d₀ ≠ 0)
    [Fact (Irreducible (twistCurvePoly (ZMod p)
      (Polynomial.map (Int.castRingHom (ZMod p)) H.C.g) d₀))]
    {B₁ B₂ : WeierstrassCurve.Affine (ZMod p)} [B₁.IsElliptic] [B₂.IsElliptic]
    (φ₁ : TauCeti.Isogeny B₁ (H.E.twistCurve d₀).toAffine)
    (φ₂ : TauCeti.Isogeny B₂ (H.E.twistCurve d₀).toAffine)
    (hker₁ : Nat.card ↥φ₁.ker = φ₁.degree)
    (hker₂ : Nat.card ↥φ₂.ker = φ₂.degree)
    (hcop₁ : Nat.Coprime φ₁.degree p)
    (hcop₂ : Nat.Coprime φ₂.degree p)
    (t₁ t₂ : (H.E.twistCurve d₀).toAffine.FunctionField ≃ₐ[ZMod p]
      (H.E.twistCurve d₀).toAffine.FunctionField := AlgEquiv.refl) :
    let F := HyperellipticField (ZMod p) (Polynomial.map (Int.castRingHom (ZMod p)) H.C.g) d₀
    ∃ (X : Type) (_ : Field X) (_ : Algebra (ZMod p) X) (_ : Algebra F X)
      (_ : IsScalarTower (ZMod p) F X),
      IsUnramifiedAbelianCover (ZMod p) F X ∧
      Nonempty (Gal(X/F) ≃* Multiplicative ↥φ₁.ker × Multiplicative ↥φ₂.ker) := by
  have h1 : Nat.Coprime φ₁.degree (p * H.c_ker) := by rw [h3, mul_one]; exact hcop₁
  have h2 : Nat.Coprime φ₂.degree (p * H.c_ker) := by rw [h3, mul_one]; exact hcop₂
  exact lemma_4_1 H hp₀ hd₀ φ₁ φ₂ hker₁ hker₂ h1 h2 t₁ t₂

end Section41H3

end Section41Main

/-!
## Section 4.2: Abelian covers for quotient subgroups and Frobenius elements
-/

section Section4243

open WeierstrassCurve WeierstrassCurve.Affine TauCeti

section LangIsogeny

/-- The Lang endomorphism `π - 1 : W → W` on an elliptic curve over a finite field `Fq`,
defined as `(-1) ∘ (1 - π)`. -/
noncomputable def langFrobeniusSubOneIsogeny {Fq : Type*} [Field Fq] [Finite Fq]
    (W : WeierstrassCurve.Affine Fq) [W.IsElliptic] :
    TauCeti.Isogeny W W :=
  (TauCeti.Isogeny.negIsogeny W).comp (TauCeti.Isogeny.oneSubFrobeniusIsogeny W)

/-- The kernel of `π - 1 : W → W` is all of `(W ⁄ Fq).Point`. -/
theorem ker_langFrobeniusSubOneIsogeny {Fq : Type*} [Field Fq] [Finite Fq] [DecidableEq Fq]
    (W : WeierstrassCurve.Affine Fq) [W.IsElliptic] :
    (langFrobeniusSubOneIsogeny W).ker = ⊤ :=
  top_unique (by
    rw [← TauCeti.Isogeny.ker_oneSubFrobeniusIsogeny W]
    exact TauCeti.Isogeny.ker_le_ker_comp _ _)

/-- The Lang isogeny `π - 1` is separable (`#ker(π - 1) = deg(π - 1)`). -/
theorem card_ker_langFrobeniusSubOneIsogeny_eq_degree {Fq : Type*} [Field Fq] [Finite Fq]
    [DecidableEq Fq] (W : WeierstrassCurve.Affine Fq) [W.IsElliptic] :
    Nat.card ↥(langFrobeniusSubOneIsogeny W).ker = (langFrobeniusSubOneIsogeny W).degree := by
  rw [ker_langFrobeniusSubOneIsogeny, langFrobeniusSubOneIsogeny, TauCeti.Isogeny.degree_comp,
    TauCeti.Isogeny.degree_negIsogeny, one_mul,
    ← TauCeti.Isogeny.card_ker_oneSubFrobeniusIsogeny_eq_degree W,
    TauCeti.Isogeny.ker_oneSubFrobeniusIsogeny]

/-- On the generic point, `(π - 1)^*` pulls back to `π(genericPoint) - genericPoint`. -/
theorem tautologicalPoint_langFrobeniusSubOneIsogeny {Fq : Type*} [Field Fq] [Finite Fq]
    (W : WeierstrassCurve.Affine Fq) [W.IsElliptic] :
    (langFrobeniusSubOneIsogeny W).pullback.tautologicalPoint =
      (TauCeti.Isogeny.frobeniusIsogeny W).pullback.tautologicalPoint - W.genericPoint := by
  rw [langFrobeniusSubOneIsogeny, TauCeti.Isogeny.tautologicalPoint_eq_map_genericPoint,
    TauCeti.Isogeny.comp_fieldPullback]
  change Point.map ((TauCeti.Isogeny.oneSubFrobeniusIsogeny W).fieldPullback.comp
    (TauCeti.Isogeny.negIsogeny W).fieldPullback) W.genericPoint = _
  rw [← Point.map_map, ← TauCeti.Isogeny.tautologicalPoint_eq_map_genericPoint,
    TauCeti.Isogeny.negIsogeny_pullback, TauCeti.Isogeny.tautologicalPoint_negPullback,
    map_neg, ← TauCeti.Isogeny.tautologicalPoint_eq_map_genericPoint,
    TauCeti.Isogeny.tautologicalPoint_oneSubFrobeniusIsogeny]
  abel

/-- Any isogeny preserves the place at infinity under restriction to `φ.fieldPullback.fieldRange`. -/
theorem restrict_infinity_isogeny_fieldRange {Fq : Type*} [Field Fq]
    {W₁ W₂ : WeierstrassCurve.Affine Fq}
    (φ : TauCeti.Isogeny W₁ W₂) :
    let _ := φ.finiteDimensional
    have : Algebra.IsIntegral ↥φ.fieldPullback.fieldRange W₁.FunctionField :=
      Algebra.IsIntegral.of_finite _ _
    (TauCeti.Place.infinity W₁).restrict Fq ↥φ.fieldPullback.fieldRange =
      (TauCeti.Place.infinity W₂).map φ.fieldPullback.equivFieldRange := by
  intro _ _
  have hp_eq : φ.pullback =
      φ.fieldPullback.comp (IsScalarTower.toAlgHom Fq W₂.CoordinateRing W₂.FunctionField) :=
    AlgHom.ext fun x ↦ (φ.fieldPullback_algebraMap x).symm
  have hmi : (Valuation.comap φ.fieldPullback.toRingHom W₁.infinityPlace).IsEquiv W₂.infinityPlace :=
    (TauCeti.CoordinatePullback.mapsInfinity_iff_isEquiv_comap_infinityPlace φ.fieldPullback).mp
      (hp_eq ▸ φ.mapsInfinity)
  rw [TauCeti.Place.restrict_eq_iff_isEquiv_comap]
  intro x y
  let e := φ.fieldPullback.equivFieldRange
  have hcoe : ∀ z : ↥φ.fieldPullback.fieldRange,
      algebraMap (↥φ.fieldPullback.fieldRange) W₁.FunctionField z = φ.fieldPullback (e.symm z) :=
    fun z ↦ by
      have he : ((e (e.symm z) : ↥φ.fieldPullback.fieldRange) : W₁.FunctionField) = (z : W₁.FunctionField) :=
        congrArg Subtype.val (e.apply_symm_apply z)
      rw [AlgHom.equivFieldRange_apply_coe] at he
      exact he.symm
  simp only [Valuation.comap_apply, TauCeti.Place.valuation_map, TauCeti.Place.valuation_infinity]
  rw [hcoe x, hcoe y]
  exact hmi (e.symm x) (e.symm y)

end LangIsogeny

section ResidueReduction

private theorem equation_residue_of_generic {Fq : Type*} [Field Fq]
    (W : WeierstrassCurve.Affine Fq)
    (Q : TauCeti.Place Fq W.FunctionField)
    (hX : W.genericX ∈ Q.integers) (hY : W.genericY ∈ Q.integers) :
    (W.map (algebraMap Fq Q.ResidueField)).Equation
      (IsLocalRing.residue Q.integers ⟨W.genericX, hX⟩)
      (IsLocalRing.residue Q.integers ⟨W.genericY, hY⟩) := by
  have heq := W.equation_genericX_genericY
  rw [WeierstrassCurve.Affine.equation_iff] at heq
  have heq_int : (⟨W.genericY, hY⟩ : Q.integers) ^ 2 +
      algebraMap Fq Q.integers W.a₁ * ⟨W.genericX, hX⟩ * ⟨W.genericY, hY⟩ +
      algebraMap Fq Q.integers W.a₃ * ⟨W.genericY, hY⟩ =
      ⟨W.genericX, hX⟩ ^ 3 +
      algebraMap Fq Q.integers W.a₂ * ⟨W.genericX, hX⟩ ^ 2 +
      algebraMap Fq Q.integers W.a₄ * ⟨W.genericX, hX⟩ +
      algebraMap Fq Q.integers W.a₆ := Subtype.ext <| by
    simpa [TauCeti.Place.coe_algebraMap_constants, WeierstrassCurve.baseChange] using heq
  have hres_eq := congrArg (IsLocalRing.residue Q.integers) heq_int
  have hc (c : Fq) : IsLocalRing.residue Q.integers (algebraMap Fq Q.integers c) =
      algebraMap Fq Q.ResidueField c := by
    rw [← TauCeti.Place.algebraMap_residueField (P := Q) c]
  simp only [map_add, map_mul, map_pow, hc] at hres_eq
  rw [WeierstrassCurve.Affine.equation_iff]
  simpa using hres_eq

private noncomputable def residueAgreementSubalgebra {Fq K₀ F₁ F₂ : Type*}
    [Field Fq] [Field K₀] [Field F₁] [Field F₂]
    [Algebra Fq F₁] (O₁ : ValuationSubring F₁)
    (v₂ : Valuation F₂ (WithZero (Multiplicative ℤ)))
    (map_f : F₁ →+* F₂) (res : O₁ →+* K₀) (alg : K₀ →+* F₂)
    (hO₁ : ∀ c : Fq, algebraMap Fq F₁ c ∈ O₁)
    (hc : ∀ c : Fq, map_f (algebraMap Fq F₁ c) = alg (res ⟨algebraMap Fq F₁ c, hO₁ c⟩))
    (halg_le : ∀ x : K₀, v₂ (alg x) ≤ 1) :
    Subalgebra Fq F₁ where
  carrier := {a | ∃ ha : a ∈ O₁, v₂ (map_f a - alg (res ⟨a, ha⟩)) < 1}
  mul_mem' := fun {a₁ a₂} ⟨ha₁, h₁⟩ ⟨ha₂, h₂⟩ ↦ ⟨mul_mem ha₁ ha₂, by
    have hmul_sub : map_f (a₁ * a₂) - alg (res ⟨a₁ * a₂, mul_mem ha₁ ha₂⟩) =
        map_f a₁ * (map_f a₂ - alg (res ⟨a₂, ha₂⟩)) +
        (map_f a₁ - alg (res ⟨a₁, ha₁⟩)) * alg (res ⟨a₂, ha₂⟩) := by
      rw [map_mul, show res ⟨a₁ * a₂, mul_mem ha₁ ha₂⟩ = res ⟨a₁, ha₁⟩ * res ⟨a₂, ha₂⟩ from
        map_mul res ⟨a₁, ha₁⟩ ⟨a₂, ha₂⟩, map_mul]; ring
    have h1_le : v₂ (map_f a₁) ≤ 1 := by
      rw [show map_f a₁ = (map_f a₁ - alg (res ⟨a₁, ha₁⟩)) + alg (res ⟨a₁, ha₁⟩) by ring]
      exact le_trans (v₂.map_add _ _) (max_le h₁.le (halg_le _))
    rw [hmul_sub]
    refine v₂.map_add_lt (by rw [map_mul, mul_comm (v₂ (map_f a₁))]; exact mul_lt_one_of_lt_of_le h₂ h1_le)
      (by rw [map_mul]; exact mul_lt_one_of_lt_of_le h₁ (halg_le _))⟩
  one_mem' := ⟨one_mem _, by
    rw [map_one, show res ⟨1, one_mem _⟩ = 1 from map_one res, map_one, sub_self, map_zero]
    exact zero_lt_one⟩
  add_mem' := fun {a₁ a₂} ⟨ha₁, h₁⟩ ⟨ha₂, h₂⟩ ↦ ⟨add_mem ha₁ ha₂, by
    have hadd_sub : map_f (a₁ + a₂) - alg (res ⟨a₁ + a₂, add_mem ha₁ ha₂⟩) =
        (map_f a₁ - alg (res ⟨a₁, ha₁⟩)) + (map_f a₂ - alg (res ⟨a₂, ha₂⟩)) := by
      rw [map_add, show res ⟨a₁ + a₂, add_mem ha₁ ha₂⟩ = res ⟨a₁, ha₁⟩ + res ⟨a₂, ha₂⟩ from
        map_add res ⟨a₁, ha₁⟩ ⟨a₂, ha₂⟩, map_add]; ring
    rw [hadd_sub]; exact v₂.map_add_lt h₁ h₂⟩
  zero_mem' := ⟨zero_mem _, by
    rw [map_zero, show res ⟨0, zero_mem _⟩ = 0 from map_zero res, map_zero, sub_self, map_zero]
    exact zero_lt_one⟩
  algebraMap_mem' := fun c ↦ ⟨hO₁ c, by rw [hc c, sub_self, map_zero]; exact zero_lt_one⟩

private theorem coord_map_sub_residue_lt_one {Fq K₀ : Type*} [Field Fq] [Field K₀]
    (W : WeierstrassCurve.Affine Fq)
    (f : Fq →+* K₀) [(W.map f).IsElliptic] [IsDedekindDomain (W.map f).CoordinateRing]
    (Q : TauCeti.Place Fq W.FunctionField)
    (hCoord : ∀ r : W.CoordinateRing,
      algebraMap W.CoordinateRing W.FunctionField r ∈ Q.integers)
    (hX : W.genericX ∈ Q.integers) (hY : W.genericY ∈ Q.integers)
    (e_res : Q.ResidueField ≃+* K₀)
    (he_compat : ∀ c : Fq, e_res (algebraMap Fq Q.ResidueField c) = f c)
    (hEqQ : (W.map f).Equation
      (e_res (IsLocalRing.residue Q.integers ⟨W.genericX, hX⟩))
      (e_res (IsLocalRing.residue Q.integers ⟨W.genericY, hY⟩)))
    (r : W.CoordinateRing) :
    (TauCeti.Place.ofPrime K₀ (W.map f).FunctionField
      (CoordinateRing.pointPlace hEqQ)).valuation
      (FunctionField.map W f (algebraMap W.CoordinateRing W.FunctionField r) -
        algebraMap K₀ (W.map f).FunctionField
          (e_res (IsLocalRing.residue Q.integers
            ⟨algebraMap W.CoordinateRing W.FunctionField r, hCoord r⟩))) < 1 := by
  let w : TauCeti.Place K₀ (W.map f).FunctionField :=
    TauCeti.Place.ofPrime K₀ (W.map f).FunctionField (CoordinateRing.pointPlace hEqQ)
  let res : Q.integers →+* K₀ := e_res.toRingHom.comp (IsLocalRing.residue Q.integers)
  let S_sub := residueAgreementSubalgebra Q.integers w.valuation (FunctionField.map W f)
    res (algebraMap K₀ (W.map f).FunctionField) Q.algebraMap_mem_integers
    (fun c ↦ by
      have h1 : (⟨algebraMap Fq W.FunctionField c, Q.algebraMap_mem_integers c⟩ : Q.integers) =
          algebraMap Fq Q.integers c := Subtype.ext (TauCeti.Place.coe_algebraMap_constants Q c).symm
      have hres_c : res ⟨algebraMap Fq W.FunctionField c, Q.algebraMap_mem_integers c⟩ = f c := by
        dsimp only [res]
        rw [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe, h1,
          ← TauCeti.Place.algebraMap_residueField (P := Q) c, he_compat]
      rw [hres_c, FunctionField.map_algebraMap])
    (fun x ↦ Valuation.IsTrivialOn.valuation_algebraMap_le_one w.valuation x)
  have hX_S : W.genericX ∈ S_sub := ⟨hX, by
    dsimp only [w, res]
    change w.valuation (FunctionField.map W f W.genericX - _) < 1
    rw [FunctionField.map_genericX]
    exact valuation_pointPlace_genericX_sub_lt_one (W.map f) hEqQ⟩
  have hY_S : W.genericY ∈ S_sub := ⟨hY, by
    dsimp only [w, res]
    change w.valuation (FunctionField.map W f W.genericY - _) < 1
    rw [FunctionField.map_genericY]
    exact valuation_pointPlace_genericY_sub_lt_one (W.map f) hEqQ⟩
  exact (Algebra.adjoin_le (R := Fq) (A := W.FunctionField) (Set.pair_subset hX_S hY_S)
    (W.algebraMap_mem_adjoin_genericX_genericY r)).2

private theorem valuation_comap_isEquiv_of_ofPrime {Fq K₀ : Type*} [Field Fq] [Field K₀]
    (W : WeierstrassCurve.Affine Fq) [IsDedekindDomain W.CoordinateRing]
    (f : Fq →+* K₀) [(W.map f).IsElliptic] [IsDedekindDomain (W.map f).CoordinateRing]
    (Q : TauCeti.Place Fq W.FunctionField)
    (𝔭 : IsDedekindDomain.HeightOneSpectrum W.CoordinateRing)
    (hQ𝔭 : TauCeti.Place.ofPrime Fq W.FunctionField 𝔭 = Q)
    (hCoord : ∀ r : W.CoordinateRing,
      algebraMap W.CoordinateRing W.FunctionField r ∈ Q.integers)
    (hX : W.genericX ∈ Q.integers) (hY : W.genericY ∈ Q.integers)
    (e_res : Q.ResidueField ≃+* K₀)
    (he_compat : ∀ c : Fq, e_res (algebraMap Fq Q.ResidueField c) = f c)
    (hEqQ : (W.map f).Equation
      (e_res (IsLocalRing.residue Q.integers ⟨W.genericX, hX⟩))
      (e_res (IsLocalRing.residue Q.integers ⟨W.genericY, hY⟩))) :
    Q.valuation.IsEquiv
      ((TauCeti.Place.ofPrime K₀ (W.map f).FunctionField
        (CoordinateRing.pointPlace hEqQ)).valuation.comap (FunctionField.map W f)) := by
  let w : TauCeti.Place K₀ (W.map f).FunctionField :=
    TauCeti.Place.ofPrime K₀ (W.map f).FunctionField (CoordinateRing.pointPlace hEqQ)
  let res : Q.integers →+* K₀ := e_res.toRingHom.comp (IsLocalRing.residue Q.integers)
  let v' : Valuation W.FunctionField (WithZero (Multiplicative ℤ)) :=
    w.valuation.comap (FunctionField.map W f)
  have hCoord_lt := coord_map_sub_residue_lt_one W f Q hCoord hX hY e_res he_compat hEqQ
  have hR_le : ∀ r : W.CoordinateRing, v' (algebraMap W.CoordinateRing W.FunctionField r) ≤ 1 := fun r ↦ by
    have heq : FunctionField.map W f (algebraMap W.CoordinateRing W.FunctionField r) =
        (FunctionField.map W f (algebraMap W.CoordinateRing W.FunctionField r) -
          algebraMap K₀ (W.map f).FunctionField (res ⟨_, hCoord r⟩)) +
          algebraMap K₀ (W.map f).FunctionField (res ⟨_, hCoord r⟩) := by ring
    dsimp only [v', Valuation.comap_apply]; rw [heq]
    exact le_trans (w.valuation.map_add _ _) (max_le (hCoord_lt r).le
      (Valuation.IsTrivialOn.valuation_algebraMap_le_one w.valuation _))
  have h𝔭_lt : ∀ r ∈ 𝔭.asIdeal, v' (algebraMap W.CoordinateRing W.FunctionField r) < 1 := fun r hr ↦ by
    have hlt := hCoord_lt r
    have hQlt : Q.valuation (algebraMap W.CoordinateRing W.FunctionField r) < 1 := by
      rw [← hQ𝔭, TauCeti.Place.valuation_ofPrime]
      exact (IsDedekindDomain.HeightOneSpectrum.valuation_lt_one_iff_mem 𝔭 r).mpr hr
    have h0 := (TauCeti.Place.residue_eq_zero_iff_valuation_lt_one Q
      (f := ⟨algebraMap W.CoordinateRing W.FunctionField r, hCoord r⟩)).mpr hQlt
    dsimp only [v', Valuation.comap_apply]
    rwa [show e_res (IsLocalRing.residue Q.integers
      ⟨algebraMap W.CoordinateRing W.FunctionField r, hCoord r⟩) = 0 by simp [h0],
      map_zero, sub_zero] at hlt
  have hv'_nt : v'.IsNontrivial := by
    obtain ⟨r, hr𝔭, hr0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot 𝔭.ne_bot
    exact ⟨algebraMap W.CoordinateRing W.FunctionField r,
      (Valuation.ne_zero_iff v').mpr
        (IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors (mem_nonZeroDivisors_of_ne_zero hr0)),
      (h𝔭_lt r hr𝔭).ne⟩
  obtain ⟨𝔭', h𝔭'_equiv, h𝔭'_mem⟩ :=
    Valuation.exists_heightOneSpectrum_isEquiv_of_le_one W.CoordinateRing v' hR_le
  have h𝔭_eq : 𝔭 = 𝔭' := IsDedekindDomain.HeightOneSpectrum.ext
    (𝔭.isMaximal.eq_of_le 𝔭'.isPrime.ne_top fun r hr ↦ (h𝔭'_mem r).mpr (h𝔭_lt r hr))
  rw [show Q.valuation = IsDedekindDomain.HeightOneSpectrum.valuation W.FunctionField 𝔭 by
    rw [← hQ𝔭, TauCeti.Place.valuation_ofPrime], h𝔭_eq]
  exact h𝔭'_equiv

private theorem exists_coord_residue_eq {Fq : Type*} [Field Fq]
    (W : WeierstrassCurve.Affine Fq) [IsDedekindDomain W.CoordinateRing]
    (Q : TauCeti.Place Fq W.FunctionField)
    (hCoord : ∀ r : W.CoordinateRing,
      algebraMap W.CoordinateRing W.FunctionField r ∈ Q.integers)
    (y : Q.ResidueField) :
    ∃ r : W.CoordinateRing,
      IsLocalRing.residue Q.integers ⟨algebraMap W.CoordinateRing W.FunctionField r, hCoord r⟩ = y := by
  obtain ⟨r, hr⟩ := TauCeti.Place.residueRingHom_surjective Q hCoord y
  exact ⟨r, (TauCeti.Place.residueRingHom_apply Q hCoord r).symm.trans hr⟩

private theorem valuation_map_sub_residue_lt_one_aux {Fq K₀ : Type*} [Field Fq] [Field K₀]
    (W : WeierstrassCurve.Affine Fq) [IsDedekindDomain W.CoordinateRing]
    (f : Fq →+* K₀)
    (Q : TauCeti.Place Fq W.FunctionField)
    (hCoord : ∀ r : W.CoordinateRing,
      algebraMap W.CoordinateRing W.FunctionField r ∈ Q.integers)
    (e_res : Q.ResidueField ≃+* K₀)
    (w : TauCeti.Place K₀ (W.map f).FunctionField)
    (hCoord_lt : ∀ r : W.CoordinateRing,
      w.valuation (FunctionField.map W f (algebraMap W.CoordinateRing W.FunctionField r) -
        algebraMap K₀ (W.map f).FunctionField
          (e_res (IsLocalRing.residue Q.integers
            ⟨algebraMap W.CoordinateRing W.FunctionField r, hCoord r⟩))) < 1)
    (hv'_equiv : Q.valuation.IsEquiv (w.valuation.comap (FunctionField.map W f)))
    (z : Q.integers) :
    w.valuation (FunctionField.map W f z.1 -
      algebraMap K₀ (W.map f).FunctionField (e_res (IsLocalRing.residue Q.integers z))) < 1 := by
  obtain ⟨r, hr⟩ := exists_coord_residue_eq W Q hCoord (IsLocalRing.residue Q.integers z)
  have hres_diff : IsLocalRing.residue Q.integers
      (z - ⟨algebraMap W.CoordinateRing W.FunctionField r, hCoord r⟩) = 0 := by
    rw [map_sub, sub_eq_zero]; exact hr.symm
  have hQ_lt : Q.valuation (z.1 - algebraMap W.CoordinateRing W.FunctionField r) < 1 := by
    have h0 := (TauCeti.Place.residue_eq_zero_iff_valuation_lt_one Q).mp hres_diff
    rwa [AddSubgroupClass.coe_sub] at h0
  have hv_lt : w.valuation (FunctionField.map W f z.1 -
      FunctionField.map W f (algebraMap W.CoordinateRing W.FunctionField r)) < 1 := by
    rw [← map_sub]
    have h0 := (Valuation.IsEquiv.lt_one_iff_lt_one hv'_equiv).mp hQ_lt
    rwa [Valuation.comap_apply] at h0
  have hsr' : w.valuation (FunctionField.map W f (algebraMap W.CoordinateRing W.FunctionField r) -
      algebraMap K₀ (W.map f).FunctionField (e_res (IsLocalRing.residue Q.integers z))) < 1 := by
    rw [← hr]; exact hCoord_lt r
  rw [(sub_add_sub_cancel _ _ _).symm]
  exact w.valuation.map_add_lt hv_lt hsr'

private theorem valuation_isogeny_lt_one_iff {Fq : Type*} [Field Fq]
    {W₁ W₂ : WeierstrassCurve.Affine Fq}
    (φ : TauCeti.Isogeny W₁ W₂)
    (Q : TauCeti.Place Fq W₁.FunctionField)
    (P₂ : TauCeti.Place Fq W₂.FunctionField)
    (hQP : let _ := φ.finiteDimensional
      have : Algebra.IsIntegral ↥φ.fieldPullback.fieldRange W₁.FunctionField :=
        Algebra.IsIntegral.of_finite _ _
      Q.restrict Fq ↥φ.fieldPullback.fieldRange = P₂.map φ.fieldPullback.equivFieldRange)
    (z : W₂.FunctionField) :
    Q.valuation (φ.fieldPullback z) < 1 ↔ P₂.valuation z < 1 := by
  have _ := φ.finiteDimensional
  have : Algebra.IsIntegral ↥φ.fieldPullback.fieldRange W₁.FunctionField :=
    Algebra.IsIntegral.of_finite _ _
  rw [TauCeti.Place.restrict_eq_iff_isEquiv_comap] at hQP
  have hlt := Valuation.IsEquiv.lt_one_iff_lt_one hQP.symm (x := φ.fieldPullback.equivFieldRange z)
  have heq1 : algebraMap (↥φ.fieldPullback.fieldRange) W₁.FunctionField
      (φ.fieldPullback.equivFieldRange z) = φ.fieldPullback z :=
    AlgHom.equivFieldRange_apply_coe φ.fieldPullback z
  have heq2 : (P₂.map φ.fieldPullback.equivFieldRange).valuation
      (φ.fieldPullback.equivFieldRange z) = P₂.valuation z := by
    rw [TauCeti.Place.valuation_map, φ.fieldPullback.equivFieldRange.symm_apply_apply]
  simpa [Valuation.comap_apply, heq1, heq2] using hlt.symm

private theorem reduction_eq_point_some_of_lt_one
    {K₀ : Type*} [Field K₀] [DecidableEq K₀]
    (W' : Affine K₀) [W'.IsElliptic]
    {w : TauCeti.Place K₀ W'.FunctionField} (hw : w.degree = 1)
    {x y : W'.FunctionField} (hns : (W'.baseChange W'.FunctionField).toAffine.Nonsingular x y)
    {a b : K₀} (hab : W'.Nonsingular a b)
    (hx : w.valuation (x - algebraMap K₀ W'.FunctionField a) < 1)
    (hy : w.valuation (y - algebraMap K₀ W'.FunctionField b) < 1) :
    W'.reductionOfDegreeEqOne hw (Point.some x y hns) =
      Point.equivBaseChangeSelf W' (Point.some a b hab) :=
  (reductionOfDegreeEqOne_some W' hw hns hx hy).trans (Point.equivBaseChangeSelf_some W' hab).symm

private lemma point_map_some_baseChange {Fq K₀ : Type*} [Field Fq] [Field K₀] [Algebra Fq K₀]
    [DecidableEq K₀] (W : Affine Fq) (σ : K₀ →ₐ[Fq] K₀) {x y : K₀}
    (h : (W.map (algebraMap Fq K₀)).Nonsingular x y) :
    ∃ h' : (W.map (algebraMap Fq K₀)).Nonsingular (σ x) (σ y),
      Point.map (W' := W) σ (Point.some x y h) = Point.some (σ x) (σ y) h' :=
  ⟨_, Point.map_some (W' := W) σ (h := h)⟩

private lemma addEquiv_cast_point_some_aux {K : Type*} [Field K] [DecidableEq K] {W₁ W₂ : Affine K}
    (h : W₁ = W₂) {x y : K} (h₁ : W₁.Nonsingular x y) :
    ∃ h₂ : W₂.Nonsingular x y, AddEquiv.cast (M := fun V : Affine K ↦ V.Point) h
      (Point.some x y h₁) = Point.some x y h₂ := by
  subst h; exact ⟨h₁, rfl⟩

end ResidueReduction

section LangFrob

private theorem baseChange_tautologicalPoint_langFrob {Fq K₀ : Type*} [Field Fq] [Finite Fq]
    [Field K₀] [Algebra Fq K₀]
    (W : WeierstrassCurve.Affine Fq) [W.IsElliptic] :
    let W' := (W.baseChange K₀).toAffine
    let map_f := FunctionField.map W (algebraMap Fq K₀)
    let φ := langFrobeniusSubOneIsogeny W
    ∃ hns : (W'.baseChange W'.FunctionField).toAffine.Nonsingular
        (map_f (φ.fieldPullback W.genericX)) (map_f (φ.fieldPullback W.genericY)),
      (TauCeti.Isogeny.baseChangeFrobenius K₀ W).pullback.tautologicalPoint - W'.genericPoint =
        Point.some (map_f (φ.fieldPullback W.genericX)) (map_f (φ.fieldPullback W.genericY)) hns := by
  intro W' map_f φ
  let _ : Fintype Fq := Fintype.ofFinite Fq
  let mapAlg : W.FunctionField →ₐ[Fq] W'.FunctionField :=
    { map_f with
      commutes' := fun c ↦ by
        change FunctionField.map W (algebraMap Fq K₀) (algebraMap Fq W.FunctionField c) =
          algebraMap Fq (W.map (algebraMap Fq K₀)).FunctionField c
        rw [FunctionField.map_algebraMap,
          ← IsScalarTower.algebraMap_apply Fq K₀ (W.map (algebraMap Fq K₀)).FunctionField] }
  have hW'_eq : (W.baseChange W'.FunctionField).toAffine =
      (W'.baseChange W'.FunctionField).toAffine := by
    ext <;> simp [W', WeierstrassCurve.baseChange, WeierstrassCurve.map_map,
      IsScalarTower.algebraMap_eq Fq K₀ W'.FunctionField]
  let cast_pt : (W.baseChange W'.FunctionField).toAffine.Point ≃+
      (W'.baseChange W'.FunctionField).toAffine.Point :=
    AddEquiv.cast (M := fun V : Affine W'.FunctionField ↦ V.Point) hW'_eq
  have hgp_W : cast_pt (Point.map mapAlg W.genericPoint) = W'.genericPoint := by
    rw [genericPoint_eq_some, genericPoint_eq_some, Point.map_some]
    obtain ⟨hns, hcast⟩ := addEquiv_cast_point_some_aux hW'_eq _
    rw [hcast]
    congr 1 <;> [exact FunctionField.map_genericX W _; exact FunctionField.map_genericY W _]
  have hfrob_W : cast_pt (Point.map mapAlg (TauCeti.Isogeny.frobeniusIsogeny W).pullback.tautologicalPoint) =
      (TauCeti.Isogeny.baseChangeFrobenius K₀ W).pullback.tautologicalPoint := by
    rw [TauCeti.Isogeny.tautologicalPoint_eq_map_genericPoint,
      TauCeti.Isogeny.tautologicalPoint_eq_map_genericPoint,
      genericPoint_eq_some, genericPoint_eq_some, Point.map_some, Point.map_some, Point.map_some]
    obtain ⟨hns, hcast⟩ := addEquiv_cast_point_some_aux hW'_eq _
    rw [hcast]
    have hf (z : W.FunctionField) : FunctionField.map W (algebraMap Fq K₀)
        ((TauCeti.Isogeny.frobeniusIsogeny W).fieldPullback z) =
        (TauCeti.Isogeny.baseChangeFrobenius K₀ W).fieldPullback
          (FunctionField.map W (algebraMap Fq K₀) z) := by
      rw [TauCeti.Isogeny.fieldPullback_frobeniusIsogeny, FiniteField.coe_frobeniusAlgHom,
        map_pow, ← Nat.card_eq_fintype_card, TauCeti.Isogeny.fieldPullback_baseChangeFrobenius_map]
    congr 1
    · exact (hf W.genericX).trans (congrArg (TauCeti.Isogeny.baseChangeFrobenius K₀ W).fieldPullback
        (FunctionField.map_genericX W (algebraMap Fq K₀)))
    · exact (hf W.genericY).trans (congrArg (TauCeti.Isogeny.baseChangeFrobenius K₀ W).fieldPullback
        (FunctionField.map_genericY W (algebraMap Fq K₀)))
  have hsub_pt : (TauCeti.Isogeny.baseChangeFrobenius K₀ W).pullback.tautologicalPoint - W'.genericPoint =
      cast_pt (Point.map mapAlg (Point.map φ.fieldPullback W.genericPoint)) := by
    rw [← hfrob_W, ← hgp_W, ← map_sub, ← map_sub, ← tautologicalPoint_langFrobeniusSubOneIsogeny,
      TauCeti.Isogeny.tautologicalPoint_eq_map_genericPoint]
  have hphi_some : ∃ hns, cast_pt (Point.map mapAlg (Point.map φ.fieldPullback W.genericPoint)) =
      Point.some (map_f (φ.fieldPullback W.genericX)) (map_f (φ.fieldPullback W.genericY)) hns := by
    rw [genericPoint_eq_some, Point.map_some, Point.map_some]
    exact addEquiv_cast_point_some_aux hW'_eq _
  obtain ⟨hns, hphi⟩ := hphi_some
  exact ⟨hns, hsub_pt.trans hphi⟩

private lemma stepB_langFrob_aux
    {Fq K₀ : Type*} [Field Fq] [Finite Fq] [Fintype Fq]
    [Field K₀] [DecidableEq K₀] [Algebra Fq K₀]
    (W : WeierstrassCurve.Affine Fq) [W.IsElliptic]
    {x₀ y₀ : K₀} (hNsQ : (W.baseChange K₀).toAffine.Nonsingular x₀ y₀)
    {a b : Fq} (hTns : W.Nonsingular a b)
    {x_φ y_φ : (W.baseChange K₀).toAffine.FunctionField}
    (hns_diff : ((W.baseChange K₀).toAffine.baseChange
      (W.baseChange K₀).toAffine.FunctionField).toAffine.Nonsingular x_φ y_φ)
    (hdiff_eq : (TauCeti.Isogeny.baseChangeFrobenius K₀ W).pullback.tautologicalPoint -
      (W.baseChange K₀).toAffine.genericPoint = Point.some x_φ y_φ hns_diff)
    (hx_φ : let W'' := (W.baseChange K₀).toAffine
      let w := (W''.pointEquivDegreeOnePlace (Point.some x₀ y₀ hNsQ)).1
      w.valuation (x_φ - algebraMap K₀ W''.FunctionField (algebraMap Fq K₀ a)) < 1)
    (hy_φ : let W'' := (W.baseChange K₀).toAffine
      let w := (W''.pointEquivDegreeOnePlace (Point.some x₀ y₀ hNsQ)).1
      w.valuation (y_φ - algebraMap K₀ W''.FunctionField (algebraMap Fq K₀ b)) < 1) :
    Point.map (W' := W) (FiniteField.frobeniusAlgHom Fq K₀) (Point.some x₀ y₀ hNsQ) -
      Point.some x₀ y₀ hNsQ =
      Point.some (algebraMap Fq K₀ a) (algebraMap Fq K₀ b)
        ((W.map_nonsingular (algebraMap Fq K₀).injective a b).mpr hTns) := by
  let W'' : Affine K₀ := (W.baseChange K₀).toAffine
  let Q_pt : W''.Point := Point.some x₀ y₀ hNsQ
  let w : TauCeti.Place K₀ W''.FunctionField := (W''.pointEquivDegreeOnePlace Q_pt).1
  have hw_deg : w.degree = 1 := (W''.pointEquivDegreeOnePlace Q_pt).2
  have hred_diff₁ : W''.reductionOfDegreeEqOne hw_deg
      ((TauCeti.Isogeny.baseChangeFrobenius K₀ W).pullback.tautologicalPoint - W''.genericPoint) =
      Point.equivBaseChangeSelf W''
        (Point.map (FiniteField.frobeniusAlgHom Fq K₀) Q_pt - Q_pt) := by
    rw [map_sub, TauCeti.Isogeny.reductionOfDegreeEqOne_tautologicalPoint_baseChangeFrobenius W Q_pt,
      reductionOfDegreeEqOne_genericPoint, map_sub]
  have hred_diff₂ : W''.reductionOfDegreeEqOne hw_deg
      ((TauCeti.Isogeny.baseChangeFrobenius K₀ W).pullback.tautologicalPoint - W''.genericPoint) =
      Point.equivBaseChangeSelf W'' (Point.some (algebraMap Fq K₀ a) (algebraMap Fq K₀ b)
        ((W.map_nonsingular (algebraMap Fq K₀).injective a b).mpr hTns)) := by
    rw [hdiff_eq]; exact reduction_eq_point_some_of_lt_one W'' hw_deg hns_diff _ hx_φ hy_φ
  exact (Point.equivBaseChangeSelf W'').injective (hred_diff₁.symm.trans hred_diff₂)

private theorem langFrobeniusSubOneIsogeny_finiteField_eq
    {Fq K₀ : Type*} [Field Fq] [Finite Fq] [Fintype Fq] [DecidableEq Fq]
    [Field K₀] [DecidableEq K₀] [Algebra Fq K₀]
    (W : WeierstrassCurve.Affine Fq) [W.IsElliptic]
    {R : W.Point} {a b : Fq} (hTns : W.Nonsingular a b)
    {x₀ y₀ : K₀} (hNsQ : (W.map (algebraMap Fq K₀)).Nonsingular x₀ y₀)
    (hx_σ : let W' := W.map (algebraMap Fq K₀)
      let w := (W'.pointEquivDegreeOnePlace (Point.some x₀ y₀ hNsQ)).1
      w.valuation (FunctionField.map W (algebraMap Fq K₀)
        (W.translation (Point.equivBaseChangeSelf W R) W.genericX) -
        algebraMap K₀ W'.FunctionField (FiniteField.frobeniusAlgHom Fq K₀ x₀)) < 1)
    (hy_σ : let W' := W.map (algebraMap Fq K₀)
      let w := (W'.pointEquivDegreeOnePlace (Point.some x₀ y₀ hNsQ)).1
      w.valuation (FunctionField.map W (algebraMap Fq K₀)
        (W.translation (Point.equivBaseChangeSelf W R) W.genericY) -
        algebraMap K₀ W'.FunctionField (FiniteField.frobeniusAlgHom Fq K₀ y₀)) < 1)
    (hx_φ : let W' := W.map (algebraMap Fq K₀)
      let w := (W'.pointEquivDegreeOnePlace (Point.some x₀ y₀ hNsQ)).1
      w.valuation (FunctionField.map W (algebraMap Fq K₀)
        ((langFrobeniusSubOneIsogeny W).fieldPullback W.genericX) -
        algebraMap K₀ W'.FunctionField (algebraMap Fq K₀ a)) < 1)
    (hy_φ : let W' := W.map (algebraMap Fq K₀)
      let w := (W'.pointEquivDegreeOnePlace (Point.some x₀ y₀ hNsQ)).1
      w.valuation (FunctionField.map W (algebraMap Fq K₀)
        ((langFrobeniusSubOneIsogeny W).fieldPullback W.genericY) -
        algebraMap K₀ W'.FunctionField (algebraMap Fq K₀ b)) < 1) :
    R = Point.some a b hTns := by
  let f : Fq →+* K₀ := algebraMap Fq K₀
  let W' : Affine K₀ := W.map f
  have _ : W'.IsElliptic := inferInstance
  let Q_pt : W'.Point := Point.some x₀ y₀ hNsQ
  let w : TauCeti.Place K₀ W'.FunctionField := (W'.pointEquivDegreeOnePlace Q_pt).1
  have hw_deg : w.degree = 1 := (W'.pointEquivDegreeOnePlace Q_pt).2
  let R_K₀ : W'.Point := Point.mapAlong f f.injective R
  let T_K₀ : W'.Point := Point.mapAlong f f.injective (Point.some a b hTns)
  let P_tr : (W'.baseChange W'.FunctionField).toAffine.Point :=
    Point.map (W'.translation (Point.equivBaseChangeSelf W' R_K₀)).toAlgHom W'.genericPoint
  have hred_tr₁ : W'.reductionOfDegreeEqOne hw_deg P_tr =
      Point.equivBaseChangeSelf W' (Q_pt + R_K₀) := by
    dsimp only [P_tr]
    rw [map_translation_genericPoint, translatedGenericPoint_def, map_add,
      reductionOfDegreeEqOne_genericPoint, reductionOfDegreeEqOne_baseChange, map_add]
  have hred_tr₂ : W'.reductionOfDegreeEqOne hw_deg P_tr =
      Point.equivBaseChangeSelf W' (Point.map (FiniteField.frobeniusAlgHom Fq K₀) Q_pt) := by
    dsimp only [P_tr]
    rw [genericPoint_eq_some, Point.map_some]
    have hxlt : w.valuation ((W'.translation (Point.equivBaseChangeSelf W' R_K₀)).toAlgHom W'.genericX -
        algebraMap K₀ W'.FunctionField (FiniteField.frobeniusAlgHom Fq K₀ x₀)) < 1 := by
      change w.valuation (W'.translation (Point.equivBaseChangeSelf W' R_K₀) W'.genericX - _) < 1
      rwa [← FunctionField.map_genericX W f, ← FunctionField.map_translation W f R W.genericX]
    have hylt : w.valuation ((W'.translation (Point.equivBaseChangeSelf W' R_K₀)).toAlgHom W'.genericY -
        algebraMap K₀ W'.FunctionField (FiniteField.frobeniusAlgHom Fq K₀ y₀)) < 1 := by
      change w.valuation (W'.translation (Point.equivBaseChangeSelf W' R_K₀) W'.genericY - _) < 1
      rwa [← FunctionField.map_genericY W f, ← FunctionField.map_translation W f R W.genericY]
    obtain ⟨h', hmap'⟩ := point_map_some_baseChange W (FiniteField.frobeniusAlgHom Fq K₀) hNsQ
    change _ = Point.equivBaseChangeSelf W' (Point.map (W' := W) (FiniteField.frobeniusAlgHom Fq K₀)
      (Point.some x₀ y₀ hNsQ))
    rw [hmap']
    exact reduction_eq_point_some_of_lt_one W' hw_deg _ h' hxlt hylt
  let FrobQ : W'.Point := Point.map (FiniteField.frobeniusAlgHom Fq K₀) Q_pt
  have hA : Q_pt + R_K₀ = FrobQ := (Point.equivBaseChangeSelf W').injective (hred_tr₁.symm.trans hred_tr₂)
  obtain ⟨hns_diff, hdiff_eq⟩ := baseChange_tautologicalPoint_langFrob (K₀ := K₀) W
  have hB : FrobQ - Q_pt = T_K₀ := by
    dsimp only [T_K₀]; rw [Point.mapAlong_some]
    exact stepB_langFrob_aux W hNsQ hTns hns_diff hdiff_eq hx_φ hy_φ
  exact Point.mapAlong_injective f f.injective (show R_K₀ = T_K₀ by rw [← hB, ← hA, add_sub_cancel_left])

/-- Explicit Frobenius formula for the Lang cover `π - 1 : W → W`: for any `T ∈ W(Fq)`, the
geometric Frobenius at `P_T` maps under `isogenyGaloisEquivKerFieldRange` to `T`. -/
theorem langFrobeniusSubOneIsogeny_placeFrob
    {Fq : Type*} [Field Fq] [Finite Fq] [DecidableEq Fq]
    (W : WeierstrassCurve.Affine Fq) [W.IsElliptic]
    (T : W.Point) :
    let φ := langFrobeniusSubOneIsogeny W
    let hker := card_ker_langFrobeniusSubOneIsogeny_eq_degree W
    let L := φ.fieldPullback.fieldRange
    let hcov := isUnramifiedAbelianCover_of_isogeny_fieldRange φ hker
    let P_B : TauCeti.Place Fq L :=
      (W.pointEquivDegreeOnePlace T).1.map φ.fieldPullback.equivFieldRange
    hcov.placeFrob P_B =
      (isogenyGaloisEquivKerFieldRange φ hker)
        (Multiplicative.ofAdd ⟨WeierstrassCurve.Affine.Point.equivBaseChangeSelf W T, by
          rw [ker_langFrobeniusSubOneIsogeny]; trivial⟩) := by
  intro φ hker L hcov P_B
  let e_gal := isogenyGaloisEquivKerFieldRange φ hker
  let R_mul := e_gal.symm (hcov.placeFrob P_B)
  have hσ_eq : hcov.placeFrob P_B = e_gal R_mul := (e_gal.apply_symm_apply _).symm
  let R_bc : (W.baseChange Fq).toAffine.Point := (Multiplicative.toAdd R_mul : φ.ker).1
  let R : W.Point := (WeierstrassCurve.Affine.Point.equivBaseChangeSelf W).symm R_bc
  suffices hRT : R = T by
    rw [hσ_eq]; congr 1; apply Multiplicative.toAdd.injective; apply Subtype.ext
    change R_bc = Point.equivBaseChangeSelf W T
    rw [← hRT]; exact ((Point.equivBaseChangeSelf W).apply_symm_apply R_bc).symm
  have hL_ff := hcov.isFunctionField_base
  have hW_ff := hcov.isFunctionField_cover
  have := hcov.finiteDimensional; have := hcov.isGalois
  have : Algebra.IsIntegral L W.FunctionField := Algebra.IsIntegral.of_finite L W.FunctionField
  rcases T with _ | ⟨a, b, hTns⟩
  · change R = 0
    have hPB_inf : P_B = (TauCeti.Place.infinity W).map φ.fieldPullback.equivFieldRange := by
      dsimp only [P_B]; rw [coe_pointEquivDegreeOnePlace_zero]
    have hinf_res : (TauCeti.Place.infinity W).restrict Fq L = P_B :=
      hPB_inf ▸ restrict_infinity_isogeny_fieldRange φ
    have hrel1 : TauCeti.Place.relativeDegree Fq L (TauCeti.Place.infinity W) = 1 := by
      have hm := TauCeti.Place.degree_eq_degree_restrict_mul_relativeDegree Fq L
        (TauCeti.Place.infinity W)
      rw [TauCeti.Place.degree_infinity (W := W), hinf_res, hPB_inf, TauCeti.Place.degree_map,
        TauCeti.Place.degree_infinity (W := W)] at hm
      omega
    have hord1 : orderOf (hcov.placeFrob P_B) = 1 :=
      (congrArg (fun p ↦ orderOf (hcov.placeFrob p)) hinf_res.symm).trans
        ((hcov.orderOf_placeFrob_eq_relativeDegree (Q := TauCeti.Place.infinity W)).trans hrel1)
    have hfrob1 : hcov.placeFrob P_B = 1 := orderOf_eq_one_iff.mp hord1
    have hRbc0 : R_bc = 0 := by dsimp only [R_bc, R_mul]; rw [hfrob1, map_one, toAdd_one]; rfl
    dsimp only [R]; rw [hRbc0, map_zero]
  · have hPW : (W.pointEquivDegreeOnePlace (Point.some a b hTns)).1 =
        TauCeti.Place.ofPrime Fq W.FunctionField (CoordinateRing.pointPlace hTns.1) :=
      coe_pointEquivDegreeOnePlace_some W hTns
    obtain ⟨Q, hQP⟩ := TauCeti.Place.restrict_surjective_of_finiteDimensional hL_ff hW_ff P_B
    change Q.restrict Fq L = P_B at hQP
    have hQ_ne_inf : Q ≠ TauCeti.Place.infinity W := fun hinf ↦ by
      have hres := hQP
      rw [hinf, restrict_infinity_isogeny_fieldRange φ] at hres
      dsimp only [P_B] at hres
      rw [← TauCeti.Place.mapEquiv_apply, ← TauCeti.Place.mapEquiv_apply] at hres
      have hPW_inf := (TauCeti.Place.mapEquiv φ.fieldPullback.equivFieldRange).injective hres.symm
      rw [hPW] at hPW_inf
      exact TauCeti.Place.infinity_ne_ofPrime (CoordinateRing.pointPlace hTns.1) hPW_inf.symm
    obtain ⟨𝔭, hQ𝔭, -⟩ := (TauCeti.Place.eq_infinity_or_existsUnique_eq_ofPrime Q).resolve_left hQ_ne_inf
    have hCoord : ∀ r : W.CoordinateRing, algebraMap W.CoordinateRing W.FunctionField r ∈ Q.integers := fun r ↦ by
      rw [← hQ𝔭, TauCeti.Place.mem_integers_iff, TauCeti.Place.valuation_ofPrime]
      exact IsDedekindDomain.HeightOneSpectrum.valuation_le_one 𝔭 _
    have hgenX_mem : W.genericX ∈ Q.integers := by rw [genericX_def]; exact hCoord _
    have hgenY_mem : W.genericY ∈ Q.integers := by rw [genericY_def]; exact hCoord _
    let K₀ := Q.ResidueField
    let f : Fq →+* K₀ := algebraMap Fq K₀
    have _ : Finite K₀ := finite_residueField hW_ff Q
    let _ := Fintype.ofFinite K₀; let _ := Fintype.ofFinite Fq
    let _ : DecidableEq K₀ := Classical.decEq K₀
    let W' := W.map f; have _ : W'.IsElliptic := inferInstance
    let res := IsLocalRing.residue Q.integers
    let x₀ : K₀ := res ⟨W.genericX, hgenX_mem⟩
    let y₀ : K₀ := res ⟨W.genericY, hgenY_mem⟩
    have hEqQ : W'.Equation x₀ y₀ := equation_residue_of_generic W Q hgenX_mem hgenY_mem
    have hNsQ : W'.Nonsingular x₀ y₀ := W'.equation_iff_nonsingular.mp hEqQ
    let w : TauCeti.Place K₀ W'.FunctionField := (W'.pointEquivDegreeOnePlace (Point.some x₀ y₀ hNsQ)).1
    have hw_def : w = TauCeti.Place.ofPrime K₀ W'.FunctionField (CoordinateRing.pointPlace hEqQ) :=
      coe_pointEquivDegreeOnePlace_some W' hNsQ
    have hmap_sub (z : Q.integers) :
        w.valuation (FunctionField.map W f z.1 - algebraMap K₀ W'.FunctionField (res z)) < 1 := by
      rw [hw_def]
      exact valuation_map_sub_residue_lt_one_aux W f Q hCoord (RingEquiv.refl K₀) _
        (coord_map_sub_residue_lt_one W f Q hCoord hgenX_mem hgenY_mem (RingEquiv.refl K₀) (fun _ ↦ rfl) hEqQ)
        (valuation_comap_isEquiv_of_ofPrime W f Q 𝔭 hQ𝔭 hCoord hgenX_mem hgenY_mem
          (RingEquiv.refl K₀) (fun _ ↦ rfl) hEqQ) z
    let σ := hcov.placeFrob P_B
    have hσ_loc : σ = localFrob hL_ff hW_ff hcov.different_eq_zero Q :=
      placeFrob_eq_localFrob hL_ff hW_ff hcov.comm hcov.different_eq_zero hQP
    have hσ_decomp : σ ∈ Q.integers.decompositionSubgroup L :=
      hσ_loc ▸ localFrob_mem_decompositionSubgroup hL_ff hW_ff hcov.different_eq_zero Q
    have hcardPB : Nat.card (Q.restrict Fq L).ResidueField = Nat.card Fq := by
      rw [hQP]
      have hPB_deg : P_B.degree = 1 := by
        dsimp only [P_B]; rw [TauCeti.Place.degree_map]
        exact (W.pointEquivDegreeOnePlace (Point.some a b hTns)).2
      have _ : Finite P_B.ResidueField := finite_residueField hL_ff P_B
      let _ := Fintype.ofFinite P_B.ResidueField
      have hcard := Module.card_eq_pow_finrank (K := Fq) (V := P_B.ResidueField)
      rw [← TauCeti.Place.degree_eq_finrank, hPB_deg, pow_one] at hcard
      simpa [Nat.card_eq_fintype_card] using hcard
    have hσ_mem_sub {g : W.FunctionField} (hg : g ∈ Q.integers) :
        w.valuation (FunctionField.map W f (W.translation (Point.equivBaseChangeSelf W R) g) -
          algebraMap K₀ W'.FunctionField (FiniteField.frobeniusAlgHom Fq K₀ (res ⟨g, hg⟩))) < 1 := by
      have hσg : σ g ∈ Q.integers :=
        ((ValuationSubring.mem_decompositionSubgroup_iff Q.integers σ).mp hσ_decomp g).mpr hg
      have hres : res ⟨σ g, hσg⟩ = FiniteField.frobeniusAlgHom Fq K₀ (res ⟨g, hg⟩) := by
        have hl := residue_localFrob hL_ff hW_ff hcov.different_eq_zero Q ⟨g, hg⟩
        rw [FiniteField.coe_frobeniusAlgHom, ← Nat.card_eq_fintype_card, ← hcardPB]
        simpa [σ, hσ_loc] using hl
      have hσ_tr : σ g = W.translation (Point.equivBaseChangeSelf W R) g := by
        have h1 := congrArg (fun k : W.FunctionField ≃ₐ[L] W.FunctionField ↦ k g) hσ_eq
        change σ g = W.translation R_bc g at h1
        rwa [((Point.equivBaseChangeSelf W).apply_symm_apply R_bc).symm] at h1
      rw [← hσ_tr, ← hres]; exact hmap_sub ⟨σ g, hσg⟩
    have hφ_sub (g : W.FunctionField) (c : Fq)
        (hlt : (W.pointEquivDegreeOnePlace (Point.some a b hTns)).1.valuation
          (g - algebraMap Fq W.FunctionField c) < 1) :
        w.valuation (FunctionField.map W f (φ.fieldPullback g) - algebraMap K₀ W'.FunctionField (f c)) < 1 := by
      have hQ_lt : Q.valuation (φ.fieldPullback g - algebraMap Fq W.FunctionField c) < 1 := by
        rw [← φ.fieldPullback.commutes c, ← map_sub]
        exact (valuation_isogeny_lt_one_iff φ Q
          (W.pointEquivDegreeOnePlace (Point.some a b hTns)).1 hQP _).mpr hlt
      have hmem : φ.fieldPullback g ∈ Q.integers := by
        rw [← sub_add_cancel (φ.fieldPullback g) (algebraMap Fq W.FunctionField c)]
        exact add_mem (Q.mem_integers_iff.mpr hQ_lt.le) (Q.algebraMap_mem_integers c)
      have hsub_lt : Q.valuation ((⟨φ.fieldPullback g, hmem⟩ -
          algebraMap Fq Q.integers c : Q.integers) : W.FunctionField) < 1 := by
        rwa [AddSubgroupClass.coe_sub, TauCeti.Place.coe_algebraMap_constants]
      have h0 := (TauCeti.Place.residue_eq_zero_iff_valuation_lt_one Q).mpr hsub_lt
      rw [map_sub, sub_eq_zero] at h0
      have hres : res ⟨φ.fieldPullback g, hmem⟩ = f c :=
        h0.trans (by rw [← TauCeti.Place.algebraMap_residueField (P := Q) c])
      rw [← hres]; exact hmap_sub ⟨φ.fieldPullback g, hmem⟩
    exact langFrobeniusSubOneIsogeny_finiteField_eq W hTns hNsQ
      (hσ_mem_sub hgenX_mem) (hσ_mem_sub hgenY_mem)
      (hφ_sub W.genericX a (hPW ▸ valuation_pointPlace_genericX_sub_lt_one W hTns.1))
      (hφ_sub W.genericY b (hPW ▸ valuation_pointPlace_genericY_sub_lt_one W hTns.1))

private lemma translation_map_pointEquivDegreeOnePlace
    {F : Type*} [Field F] [DecidableEq F] (W : WeierstrassCurve.Affine F) [W.IsElliptic]
    (T R : W.Point) :
    let t := W.translation (Point.equivBaseChangeSelf W (-R))
    (W.pointEquivDegreeOnePlace T).1.map t.symm =
      (W.pointEquivDegreeOnePlace (T - R)).1 := by
  intro t
  have ht_symm : t.symm = (W.translation (Point.equivBaseChangeSelf W R)).restrictScalars F := by
    dsimp only [t]; rw [map_neg, translation_neg]; exact AlgEquiv.ext fun _ ↦ rfl
  rw [ht_symm, ← TauCeti.Place.smul_eq_map]
  exact translation_smul_pointEquivDegreeOnePlace W R T

end LangFrob

section QuotientCover

private noncomputable def baseEquivGalEquiv
    {Fq B' B Y : Type*} [Field Fq] [Field B'] [Field B] [Field Y]
    [Algebra Fq B'] [Algebra Fq B] [Algebra B Y] (e : B' ≃ₐ[Fq] B) :
    let _ : Algebra B' Y := Algebra.compHom Y e.toRingHom
    Gal(Y/B') ≃* Gal(Y/B) :=
  let _ : Algebra B' Y := Algebra.compHom Y e.toRingHom
  { toFun := fun σ ↦
      { σ.toRingEquiv with
        commutes' := fun b ↦ by
          have hb := σ.commutes (e.symm b)
          change σ (algebraMap B Y (e (e.symm b))) = algebraMap B Y (e (e.symm b)) at hb
          rwa [e.apply_symm_apply] at hb }
    invFun := fun σ ↦ { σ.toRingEquiv with commutes' := fun b' ↦ σ.commutes (e b') }
    left_inv := fun _ ↦ AlgEquiv.ext fun _ ↦ rfl
    right_inv := fun _ ↦ AlgEquiv.ext fun _ ↦ rfl
    map_mul' := fun _ _ ↦ AlgEquiv.ext fun _ ↦ rfl }

private theorem placeFrob_of_baseEquiv
    {Fq B' B Y : Type*} [Field Fq] [Finite Fq] [Field B'] [Field B] [Field Y]
    [Algebra Fq B'] [Algebra Fq B] [Algebra Fq Y] [Algebra B Y]
    [IsScalarTower Fq B Y]
    (e : B' ≃ₐ[Fq] B) (hcov : IsUnramifiedAbelianCover Fq B Y)
    (hcov' :
      let _ : Algebra B' Y := Algebra.compHom Y e.toRingHom
      have _ : IsScalarTower Fq B' Y := isScalarTower_compHom_algEquiv e
      IsUnramifiedAbelianCover Fq B' Y)
    (P' : TauCeti.Place Fq B') :
    let _ : Algebra B' Y := Algebra.compHom Y e.toRingHom
    have _ : IsScalarTower Fq B' Y := isScalarTower_compHom_algEquiv e
    baseEquivGalEquiv e (hcov'.placeFrob P') = hcov.placeFrob (P'.map e) := by
  intro _ _
  have hB_ff := hcov.isFunctionField_base
  have hB'_ff := hcov'.isFunctionField_base
  have hY_ff := hcov.isFunctionField_cover
  have := hcov.finiteDimensional; have := hcov'.finiteDimensional
  have := hcov.isGalois; have := hcov'.isGalois
  have : Algebra.IsIntegral B Y := Algebra.IsIntegral.of_finite B Y
  have : Algebra.IsIntegral B' Y := Algebra.IsIntegral.of_finite B' Y
  obtain ⟨Q, hQ⟩ := TauCeti.Place.restrict_surjective_of_finiteDimensional hB'_ff hY_ff P'
  change Q.restrict Fq B' = P' at hQ
  have hQB : Q.restrict Fq B = P'.map e := by
    rw [TauCeti.Place.restrict_eq_iff_isEquiv_comap] at hQ ⊢
    intro x y
    have hcoe : ∀ z : B, algebraMap B Y z = algebraMap B' Y (e.symm z) := fun z ↦ by
      change algebraMap B Y z = algebraMap B Y (e (e.symm z)); rw [e.apply_symm_apply]
    simpa [Valuation.comap_apply, TauCeti.Place.valuation_map, hcoe x, hcoe y] using hQ (e.symm x) (e.symm y)
  let σ' := hcov'.placeFrob P'
  let σ := baseEquivGalEquiv e σ'
  have hσ'_loc : σ' = localFrob hB'_ff hY_ff hcov'.different_eq_zero Q :=
    placeFrob_eq_localFrob hB'_ff hY_ff hcov'.comm hcov'.different_eq_zero hQ
  have hσ'_decomp : σ' ∈ Q.integers.decompositionSubgroup B' :=
    hσ'_loc ▸ localFrob_mem_decompositionSubgroup hB'_ff hY_ff hcov'.different_eq_zero Q
  have hσ_decomp : σ ∈ Q.integers.decompositionSubgroup B := by
    rw [ValuationSubring.mem_decompositionSubgroup_iff]; intro y
    exact (ValuationSubring.mem_decompositionSubgroup_iff Q.integers σ').mp hσ'_decomp y
  have hcard : Nat.card (Q.restrict Fq B).ResidueField = Nat.card P'.ResidueField := by
    rw [hQB]
    have _ : Finite (P'.map e).ResidueField := finite_residueField hB_ff (P'.map e)
    have _ : Finite P'.ResidueField := finite_residueField hB'_ff P'
    let _ := Fintype.ofFinite (P'.map e).ResidueField
    let _ := Fintype.ofFinite P'.ResidueField; let _ := Fintype.ofFinite Fq
    have hc1 := Module.card_eq_pow_finrank (K := Fq) (V := (P'.map e).ResidueField)
    have hc2 := Module.card_eq_pow_finrank (K := Fq) (V := P'.ResidueField)
    rw [← TauCeti.Place.degree_eq_finrank] at hc1 hc2
    rw [TauCeti.Place.degree_map] at hc1
    simpa [Nat.card_eq_fintype_card, hc2] using hc1
  refine placeFrob_eq_of_residue_eq hcov hQB hσ_decomp fun a ↦ ?_
  have hl := residue_localFrob hB'_ff hY_ff hcov'.different_eq_zero Q a
  have ha_loc : (localFrob hB'_ff hY_ff hcov'.different_eq_zero Q) ↑a ∈ Q.integers :=
    ((ValuationSubring.mem_decompositionSubgroup_iff Q.integers _).mp
      (localFrob_mem_decompositionSubgroup hB'_ff hY_ff hcov'.different_eq_zero Q) a.1).mpr a.2
  rw [show (⟨σ ↑a, _⟩ : Q.integers) =
      ⟨localFrob hB'_ff hY_ff hcov'.different_eq_zero Q ↑a, ha_loc⟩ from
    Subtype.ext (congrArg (fun g : Gal(Y/B') ↦ g a.1) hσ'_loc), hl, hQ, hcard]

/-- Canonical identification of `Multiplicative W.Point` with the Galois group of the Lang cover
`W.FunctionField / (langFrobeniusSubOneIsogeny W).fieldPullback.fieldRange`. -/
noncomputable def langGaloisEquiv {Fq : Type*} [Field Fq] [Finite Fq] [DecidableEq Fq]
    (W : WeierstrassCurve.Affine Fq) [W.IsElliptic] :
    Multiplicative W.Point ≃*
      Gal(W.FunctionField/↥(langFrobeniusSubOneIsogeny W).fieldPullback.fieldRange) :=
  let φ := langFrobeniusSubOneIsogeny W
  have hker := card_ker_langFrobeniusSubOneIsogeny_eq_degree W
  let e_pt : W.Point ≃+ φ.ker :=
    { toFun := fun T ↦ ⟨Point.equivBaseChangeSelf W T, by rw [ker_langFrobeniusSubOneIsogeny]; trivial⟩
      invFun := fun ⟨P, _⟩ ↦ (Point.equivBaseChangeSelf W).symm P
      left_inv := fun T ↦ (Point.equivBaseChangeSelf W).symm_apply_apply T
      right_inv := fun ⟨P, _⟩ ↦ Subtype.ext ((Point.equivBaseChangeSelf W).apply_symm_apply P)
      map_add' := fun T₁ T₂ ↦ Subtype.ext (map_add (Point.equivBaseChangeSelf W) T₁ T₂) }
  e_pt.toMultiplicative.trans (isogenyGaloisEquivKerFieldRange φ hker)

/-- The Galois subgroup of
`Gal(W.FunctionField / ↥(langFrobeniusSubOneIsogeny W).fieldPullback.fieldRange)` corresponding
to an additive subgroup `U ≤ W(Fq)` under `langGaloisEquiv W`. -/
@[irreducible] noncomputable def quotientCoverSubgroup {Fq : Type*} [Field Fq] [Finite Fq] [DecidableEq Fq]
    (W : WeierstrassCurve.Affine Fq) [W.IsElliptic] (U : AddSubgroup W.Point) :
    Subgroup Gal(W.FunctionField/↥(langFrobeniusSubOneIsogeny W).fieldPullback.fieldRange) :=
  let U_mul : Subgroup (Multiplicative W.Point) :=
    { carrier := Multiplicative.toAdd ⁻¹' (U : Set W.Point)
      mul_mem' := fun hx hy ↦ add_mem hx hy
      one_mem' := zero_mem U
      inv_mem' := fun hx ↦ neg_mem hx }
  Subgroup.map (langGaloisEquiv W).toMonoidHom U_mul

/-- The quotient subcover `Y_U` (as an intermediate field) of the Lang cover corresponding to
an additive subgroup `U ≤ W(Fq)`. -/
noncomputable def quotientCoverSubfield {Fq : Type*} [Field Fq] [Finite Fq] [DecidableEq Fq]
    (W : WeierstrassCurve.Affine Fq) [W.IsElliptic] (U : AddSubgroup W.Point) :
    IntermediateField ↥(langFrobeniusSubOneIsogeny W).fieldPullback.fieldRange W.FunctionField :=
  IntermediateField.fixedField (quotientCoverSubgroup W U)

/-- The quotient subcover `Y_U` of the Lang cover corresponding to an additive subgroup
`U ≤ W(Fq)`, with Galois group `W(Fq) ⧸ U`. -/
noncomputable abbrev quotientCoverField {Fq : Type*} [Field Fq] [Finite Fq] [DecidableEq Fq]
    (W : WeierstrassCurve.Affine Fq) [W.IsElliptic] (U : AddSubgroup W.Point) : Type _ :=
  ↥(quotientCoverSubfield W U)

private theorem quotientCover_props {Fq : Type*} [Field Fq] [Finite Fq] [DecidableEq Fq]
    (W : WeierstrassCurve.Affine Fq) [W.IsElliptic] (U : AddSubgroup W.Point) :
    let φ := langFrobeniusSubOneIsogeny W
    let e_base : W.FunctionField ≃ₐ[Fq] ↥φ.fieldPullback.fieldRange := φ.fieldPullback.equivFieldRange
    let _ : Algebra W.FunctionField (quotientCoverField W U) :=
      Algebra.compHom (quotientCoverField W U) e_base.toRingHom
    have _ : IsScalarTower Fq W.FunctionField (quotientCoverField W U) :=
      isScalarTower_compHom_algEquiv e_base
    ∃ hcov_U : IsUnramifiedAbelianCover Fq W.FunctionField (quotientCoverField W U),
      ∃ e_U : Gal((quotientCoverField W U)/W.FunctionField) ≃* Multiplicative (W.Point ⧸ U),
        (∀ T : W.Point,
          e_U (hcov_U.placeFrob (W.pointEquivDegreeOnePlace T).1) =
            Multiplicative.ofAdd (QuotientAddGroup.mk T)) ∧
        Module.finrank W.FunctionField (quotientCoverField W U) = Nat.card (W.Point ⧸ U) := by
  intro φ e_base _ _
  have hker := card_ker_langFrobeniusSubOneIsogeny_eq_degree W
  let L := φ.fieldPullback.fieldRange
  have hcov_φ := isUnramifiedAbelianCover_of_isogeny_fieldRange φ hker
  let H_U := quotientCoverSubgroup W U
  let M_U := quotientCoverSubfield W U
  have hcov_M : IsUnramifiedAbelianCover Fq ↥L ↥M_U := fixedField_isUnramifiedAbelianCover hcov_φ H_U
  have _ : FiniteDimensional L W.FunctionField := hcov_φ.finiteDimensional
  have _ : IsGalois L W.FunctionField := hcov_φ.isGalois
  have _ : H_U.Normal := ⟨fun n hn g ↦ by
    rw [mul_assoc, hcov_φ.comm n g⁻¹, ← mul_assoc, mul_inv_cancel, one_mul]; exact hn⟩
  let ψ : Gal(W.FunctionField/L) →* Multiplicative (W.Point ⧸ U) :=
    { toFun := fun σ ↦
        Multiplicative.ofAdd (QuotientAddGroup.mk (Multiplicative.toAdd ((langGaloisEquiv W).symm σ)))
      map_one' := by simp [map_one]
      map_mul' := fun σ₁ σ₂ ↦ by rw [map_mul, toAdd_mul, QuotientAddGroup.mk_add, ofAdd_add] }
  have hψ_ker : H_U = ψ.ker := by
    ext σ
    rw [MonoidHom.mem_ker]
    change σ ∈ H_U ↔
      Multiplicative.ofAdd (QuotientAddGroup.mk (Multiplicative.toAdd ((langGaloisEquiv W).symm σ))) = 1
    rw [ofAdd_eq_one, QuotientAddGroup.eq_zero_iff]
    dsimp only [H_U]; unfold quotientCoverSubgroup
    simp only [Subgroup.mem_map, MulEquiv.coe_toMonoidHom]
    exact ⟨by rintro ⟨x, hx, rfl⟩; rwa [(langGaloisEquiv W).symm_apply_apply],
      fun hmem ↦ ⟨(langGaloisEquiv W).symm σ, hmem, (langGaloisEquiv W).apply_symm_apply σ⟩⟩
  have hψ_surj : Function.Surjective ψ := fun y ↦ by
    obtain ⟨T, hT⟩ := QuotientAddGroup.mk_surjective (Multiplicative.toAdd y)
    exact ⟨langGaloisEquiv W (Multiplicative.ofAdd T), by simp [ψ, hT]⟩
  let e_M : Gal(↥M_U/L) ≃* Multiplicative (W.Point ⧸ U) :=
    (IsGalois.normalAutEquivQuotient H_U).symm.trans
      ((QuotientGroup.quotientMulEquivOfEq hψ_ker).trans
        (QuotientGroup.quotientKerEquivOfSurjective ψ hψ_surj))
  have hcov_U : IsUnramifiedAbelianCover Fq W.FunctionField (quotientCoverField W U) :=
    (isUnramifiedAbelianCover_of_baseEquiv e_base hcov_M).1
  let e_U : Gal((quotientCoverField W U)/W.FunctionField) ≃* Multiplicative (W.Point ⧸ U) :=
    (baseEquivGalEquiv e_base).trans e_M
  refine ⟨hcov_U, e_U, fun T ↦ ?_, ?_⟩
  · have hbase := placeFrob_of_baseEquiv e_base hcov_M hcov_U (W.pointEquivDegreeOnePlace T).1
    have hA6 : IsGalois.normalAutEquivQuotient H_U
        (QuotientGroup.mk (hcov_φ.placeFrob ((W.pointEquivDegreeOnePlace T).1.map e_base))) =
        hcov_M.placeFrob ((W.pointEquivDegreeOnePlace T).1.map e_base) :=
      lemma_A_6_i_fixedField hcov_φ H_U ((W.pointEquivDegreeOnePlace T).1.map e_base)
    have h2 : (IsGalois.normalAutEquivQuotient H_U).symm
          (hcov_M.placeFrob ((W.pointEquivDegreeOnePlace T).1.map e_base)) =
        QuotientGroup.mk (hcov_φ.placeFrob ((W.pointEquivDegreeOnePlace T).1.map e_base)) :=
      (IsGalois.normalAutEquivQuotient H_U).symm_apply_eq.mpr hA6.symm
    change e_M ((baseEquivGalEquiv e_base) (hcov_U.placeFrob (W.pointEquivDegreeOnePlace T).1)) = _
    rw [hbase]
    change (QuotientGroup.quotientKerEquivOfSurjective ψ hψ_surj)
      ((QuotientGroup.quotientMulEquivOfEq hψ_ker)
        ((IsGalois.normalAutEquivQuotient H_U).symm
          (hcov_M.placeFrob ((W.pointEquivDegreeOnePlace T).1.map e_base)))) = _
    rw [h2]
    change ψ (hcov_φ.placeFrob ((W.pointEquivDegreeOnePlace T).1.map φ.fieldPullback.equivFieldRange)) = _
    rw [langFrobeniusSubOneIsogeny_placeFrob W T]
    change Multiplicative.ofAdd (QuotientAddGroup.mk
      (Multiplicative.toAdd ((langGaloisEquiv W).symm (langGaloisEquiv W (Multiplicative.ofAdd T))))) = _
    rw [(langGaloisEquiv W).symm_apply_apply]; rfl
  · rw [← hcov_U.card_gal_eq_finrank]
    exact (Nat.card_congr e_U.toEquiv).trans (Nat.card_congr Multiplicative.toAdd)

end QuotientCover

section PullbackGalEquiv

private theorem pullbackGalEquiv_placeFrob_aux
    {Fq B F Y Ω : Type*} [Field Fq] [Finite Fq] [Field B] [Field F] [Field Y] [Field Ω]
    [Algebra Fq B] [Algebra Fq F] [Algebra Fq Y] [Algebra Fq Ω]
    [Algebra B Y] [Algebra F Ω]
    [IsScalarTower Fq B Y] [IsScalarTower Fq F Ω]
    (φ_pull : B →ₐ[Fq] F)
    [Algebra.IsIntegral ↥φ_pull.fieldRange F]
    (hcovY : IsUnramifiedAbelianCover Fq B Y)
    (hcovY_BF :
      let B_F := φ_pull.fieldRange
      let e_B : B ≃ₐ[Fq] B_F := φ_pull.equivFieldRange
      let _ : Algebra B_F Y := Algebra.compHom Y e_B.symm.toRingHom
      have _ : IsScalarTower Fq B_F Y := isScalarTower_compHom_algEquiv e_B.symm
      IsUnramifiedAbelianCover Fq B_F Y)
    (y_to_Ω : Y →ₐ[Fq] Ω)
    (hy_compat : ∀ w : B, y_to_Ω (algebraMap B Y w) = algebraMap F Ω (φ_pull w))
    (hcovX : IsUnramifiedAbelianCover Fq F ↥(IntermediateField.adjoin F (Set.range y_to_Ω)))
    (hrank : Module.finrank F ↥(IntermediateField.adjoin F (Set.range y_to_Ω)) = Module.finrank B Y) :
    let X : IntermediateField F Ω := IntermediateField.adjoin F (Set.range y_to_Ω)
    ∃ e : Gal(↥X/F) ≃* Gal(Y/B),
      ∀ (P : TauCeti.Place Fq F), P.degree = 1 →
        e (hcovX.placeFrob P) = hcovY.placeFrob
          ((P.restrict Fq ↥φ_pull.fieldRange).map φ_pull.equivFieldRange.symm) := by
  intro X
  let B_F := φ_pull.fieldRange
  let e_B : B ≃ₐ[Fq] B_F := φ_pull.equivFieldRange
  let _ : Algebra B_F Y := Algebra.compHom Y e_B.symm.toRingHom
  have _ : IsScalarTower Fq B_F Y := isScalarTower_compHom_algEquiv e_B.symm
  have _ : FiniteDimensional B_F Y := hcovY_BF.finiteDimensional
  have _ : IsGalois B_F Y := hcovY_BF.isGalois
  let _ : Algebra B_F ↥X :=
    { toSMul := inferInstance
      algebraMap := (algebraMap F ↥X).comp (algebraMap B_F F)
      commutes' := fun b x ↦ mul_comm _ _
      smul_def' := fun b x ↦ Algebra.smul_def (b : F) x }
  have _ : IsScalarTower Fq B_F ↥X :=
    IsScalarTower.of_algebraMap_eq (R := Fq) (S := ↥B_F) (A := ↥X) fun c ↦ by
      change algebraMap Fq ↥X c = algebraMap F ↥X (algebraMap B_F F (algebraMap Fq B_F c))
      rw [← IsScalarTower.algebraMap_apply Fq B_F F, ← IsScalarTower.algebraMap_apply Fq F ↥X]
  have _ : IsScalarTower B_F F ↥X :=
    IsScalarTower.of_algebraMap_eq (R := ↥B_F) (S := F) (A := ↥X) fun _ ↦ rfl
  let y_to_X : Y →ₐ[Fq] ↥X :=
    y_to_Ω.codRestrict (X.toSubalgebra.restrictScalars Fq) fun y ↦
      IntermediateField.subset_adjoin F (Set.range y_to_Ω) ⟨y, rfl⟩
  let _ : Algebra Y ↥X := y_to_X.toRingHom.toAlgebra
  have _ : IsScalarTower Fq Y ↥X := isScalarTower_of_algHom y_to_X
  have _ : IsScalarTower B_F Y ↥X := IsScalarTower.of_algebraMap_eq fun b ↦ Subtype.ext <| by
    change algebraMap F Ω (algebraMap B_F F b) = y_to_Ω (algebraMap B Y (e_B.symm b))
    rw [hy_compat]
    congr 1
    have hcoe := AlgHom.equivFieldRange_apply_coe φ_pull (e_B.symm b)
    change algebraMap B_F F (e_B (e_B.symm b)) = φ_pull (e_B.symm b) at hcoe
    rwa [e_B.apply_symm_apply] at hcoe
  have _ : FiniteDimensional F ↥X := Module.finite_of_finrank_pos (by
    rw [hrank]; have := hcovY.finiteDimensional; exact Module.finrank_pos)
  have _ : Algebra.IsAlgebraic F ↥X := Algebra.IsAlgebraic.of_finite F ↥X
  have hgen : Algebra.adjoin F (Set.range (algebraMap Y ↥X)) = ⊤ :=
    algebra_adjoin_range_eq_top_of_adjoin y_to_Ω X rfl (fun _ ↦ rfl)
  let e_gal_B : Gal(Y/B_F) ≃* Gal(Y/B) := baseEquivGalEquiv e_B.symm
  have hrank_BF : Module.finrank B_F Y = Module.finrank B Y := by
    have := hcovY.finiteDimensional; have := hcovY.isGalois
    rw [← IsGalois.card_aut_eq_finrank B_F Y, ← IsGalois.card_aut_eq_finrank B Y]
    exact Nat.card_congr e_gal_B.toEquiv
  let e_pb := pullbackCompositumGaloisEquiv hgen (hrank.trans hrank_BF.symm)
  refine ⟨e_pb.trans e_gal_B, fun P hP ↦ ?_⟩
  have h1 := placeFrob_pullback_eq_of_degree_eq_one hcovY_BF
    hcovX.isFunctionField_base hcovX.isIntegrallyClosed_base hcovX.isIntegrallyClosed_cover hgen hP
  have h2 := placeFrob_of_baseEquiv e_B.symm hcovY hcovY_BF (P.restrict Fq B_F)
  simp only [MulEquiv.trans_apply]
  rw [← h2, ← h1]
  rfl

private theorem pullbackGalEquiv_placeFrob
    {Fq B F Y Ω : Type*} [Field Fq] [Finite Fq] [Field B] [Field F] [Field Y] [Field Ω]
    [Algebra Fq B] [Algebra Fq F] [Algebra Fq Y] [Algebra Fq Ω]
    [Algebra B Y] [Algebra F Ω]
    [IsScalarTower Fq B Y] [IsScalarTower Fq F Ω]
    (φ_pull : B →ₐ[Fq] F)
    [Algebra.IsIntegral ↥φ_pull.fieldRange F]
    (hcovY : IsUnramifiedAbelianCover Fq B Y)
    (y_to_Ω : Y →ₐ[Fq] Ω)
    (hy_compat : ∀ w : B, y_to_Ω (algebraMap B Y w) = algebraMap F Ω (φ_pull w))
    (hcovX : IsUnramifiedAbelianCover Fq F ↥(IntermediateField.adjoin F (Set.range y_to_Ω)))
    (hrank : Module.finrank F ↥(IntermediateField.adjoin F (Set.range y_to_Ω)) = Module.finrank B Y) :
    let X : IntermediateField F Ω := IntermediateField.adjoin F (Set.range y_to_Ω)
    ∃ e : Gal(↥X/F) ≃* Gal(Y/B),
      ∀ (P : TauCeti.Place Fq F), P.degree = 1 →
        e (hcovX.placeFrob P) = hcovY.placeFrob
          ((P.restrict Fq ↥φ_pull.fieldRange).map φ_pull.equivFieldRange.symm) := by
  let e_B : B ≃ₐ[Fq] φ_pull.fieldRange := φ_pull.equivFieldRange
  let _ : Algebra φ_pull.fieldRange Y := Algebra.compHom Y e_B.symm.toRingHom
  have _ : IsScalarTower Fq φ_pull.fieldRange Y := isScalarTower_compHom_algEquiv e_B.symm
  exact pullbackGalEquiv_placeFrob_aux φ_pull hcovY
    (isUnramifiedAbelianCover_of_baseEquiv e_B.symm hcovY).1 y_to_Ω hy_compat hcovX hrank

private lemma alg_isIntegral_fieldRange_of_hom
    {Fq B F : Type*} [Field Fq] [Field B] [Field F] [Algebra Fq B] [Algebra Fq F]
    (hB_ff : TauCeti.IsFunctionField Fq B) (hF_ff : TauCeti.IsFunctionField Fq F)
    (φ_pull : B →ₐ[Fq] F) :
    Algebra.IsIntegral ↥φ_pull.fieldRange F := by
  let _ : Algebra B F := φ_pull.toRingHom.toAlgebra
  have _ : IsScalarTower Fq B F := isScalarTower_of_algHom φ_pull
  have _ : FiniteDimensional B F := finiteDimensional_of_isFunctionField_algHom hB_ff hF_ff φ_pull
  have hIntB : Algebra.IsIntegral B F := Algebra.IsIntegral.of_finite _ _
  refine ⟨fun x ↦ ?_⟩
  obtain ⟨q, hq_mon, hq_eval⟩ := hIntB.isIntegral x
  refine ⟨q.map φ_pull.equivFieldRange.toRingHom, hq_mon.map _, ?_⟩
  have hring : (algebraMap ↥φ_pull.fieldRange F).comp φ_pull.equivFieldRange.toRingHom =
      φ_pull.toRingHom := RingHom.ext fun w ↦ AlgHom.equivFieldRange_apply_coe φ_pull w
  rwa [Polynomial.eval₂_map, hring]

private lemma evalPlace_restrict_translation
    {E : EllipticModelℤ} {Crv : HyperellipticCurveData}
    (ϕ : OddMorphismData E Crv.g) {p : ℕ} [Fact p.Prime] (hp : ϕ.HasGoodReductionAt p)
    {d₀ : ZMod p} (hd₀ : d₀ ≠ 0)
    [Fact (Irreducible (twistCurvePoly (ZMod p) (Polynomial.map (Int.castRingHom (ZMod p)) Crv.g) d₀))]
    [(E.twistCurve d₀).IsElliptic]
    (R_pt : (E.twistCurve d₀).toAffine.Point)
    (P : { Q : TauCeti.Place (ZMod p)
      (HyperellipticField (ZMod p) (Polynomial.map (Int.castRingHom (ZMod p)) Crv.g) d₀) //
      Q.degree = 1 }) :
    let F := HyperellipticField (ZMod p) (Polynomial.map (Int.castRingHom (ZMod p)) Crv.g) d₀
    let W := (E.twistCurve d₀).toAffine
    let t := W.translation (Point.equivBaseChangeSelf W (-R_pt))
    let φ_pull : W.FunctionField →ₐ[ZMod p] F :=
      (ϕ.pullbackAlgHom (ZMod p) d₀ hp.xDenK_ne_zero_zmod hp.rDenK_ne_zero_zmod
        (ϕ.twistXRat_ne_C_of_xRat_ne_C hd₀ hp.xRat_ne_C_zmod)).comp t.toAlgHom
    have _ : Algebra.IsIntegral ↥φ_pull.fieldRange F :=
      alg_isIntegral_fieldRange_of_hom W.isFunctionField HyperellipticField.isFunctionField φ_pull
    (P.1.restrict (ZMod p) ↥φ_pull.fieldRange).map φ_pull.equivFieldRange.symm =
      (W.pointEquivDegreeOnePlace
        (evalPlace ϕ (ZMod p) d₀ hp.xDenK_ne_zero_zmod hp.rDenK_ne_zero_zmod
          (ϕ.twistXRat_ne_C_of_xRat_ne_C hd₀ hp.xRat_ne_C_zmod) P - R_pt)).1 := by
  intro F W t φ_pull _
  have hF_ff : TauCeti.IsFunctionField (ZMod p) F := HyperellipticField.isFunctionField
  have hW_ff : TauCeti.IsFunctionField (ZMod p) W.FunctionField := W.isFunctionField
  let φ_alg := ϕ.pullbackAlgHom (ZMod p) d₀ hp.xDenK_ne_zero_zmod hp.rDenK_ne_zero_zmod
    (ϕ.twistXRat_ne_C_of_xRat_ne_C hd₀ hp.xRat_ne_C_zmod)
  let _ : Algebra W.FunctionField F := φ_alg.toRingHom.toAlgebra
  have _ : IsScalarTower (ZMod p) W.FunctionField F := isScalarTower_of_algHom φ_alg
  have _ : FiniteDimensional W.FunctionField F :=
    finiteDimensional_of_isFunctionField_algHom hW_ff hF_ff φ_alg
  have _ : Algebra.IsIntegral W.FunctionField F := Algebra.IsIntegral.of_finite _ _
  have hev := evalPlace_restrict_eq ϕ (ZMod p) d₀ hp.xDenK_ne_zero_zmod hp.rDenK_ne_zero_zmod
    (ϕ.twistXRat_ne_C_of_xRat_ne_C hd₀ hp.xRat_ne_C_zmod) P
  rw [← translation_map_pointEquivDegreeOnePlace W _ R_pt]
  apply TauCeti.Place.eq_of_isEquiv; intro x y
  have hResB : (P.1.valuation.comap (algebraMap ↥φ_pull.fieldRange F)).IsEquiv
      (P.1.restrict (ZMod p) ↥φ_pull.fieldRange).valuation := by
    rw [← TauCeti.Place.restrict_eq_iff_isEquiv_comap]
  have hResW : (P.1.valuation.comap (algebraMap W.FunctionField F)).IsEquiv
      (W.pointEquivDegreeOnePlace (evalPlace ϕ (ZMod p) d₀ hp.xDenK_ne_zero_zmod
        hp.rDenK_ne_zero_zmod (ϕ.twistXRat_ne_C_of_xRat_ne_C hd₀ hp.xRat_ne_C_zmod) P)).1.valuation := by
    rw [← TauCeti.Place.restrict_eq_iff_isEquiv_comap]; exact hev
  simp only [TauCeti.Place.valuation_map, AlgEquiv.symm_symm]
  have hB_le := hResB (φ_pull.equivFieldRange x) (φ_pull.equivFieldRange y)
  have hW_le := hResW (t x) (t y)
  simp only [Valuation.comap_apply] at hB_le hW_le
  exact hB_le.symm.trans hW_le

end PullbackGalEquiv

section Section4243Standard

private theorem lemma_4_2_of_subcover_witness
    (H : HypothesesH0ToH2) {p : ℕ} [Fact p.Prime] (hp₀ : H.P₀ ≤ p)
    {d₀ : ZMod p} (hd₀ : d₀ ≠ 0)
    [Fact (Irreducible (twistCurvePoly (ZMod p)
      (Polynomial.map (Int.castRingHom (ZMod p)) H.C.g) d₀))]
    (U : AddSubgroup (H.E.twistCurve d₀).toAffine.Point)
    (R : (H.E.twistCurve d₀).toAffine.Point × (H.E.twistCurve d₀).toAffine.Point)
    {Ω : Type} [Field Ω]
    [Algebra (HyperellipticField (ZMod p) (Polynomial.map (Int.castRingHom (ZMod p)) H.C.g) d₀) Ω]
    [Algebra (ZMod p) Ω]
    [IsScalarTower (ZMod p)
      (HyperellipticField (ZMod p) (Polynomial.map (Int.castRingHom (ZMod p)) H.C.g) d₀) Ω]
    [h_ell : (H.E.twistCurve d₀).IsElliptic]
    {Y : Type} [Field Y] [Algebra (ZMod p) Y]
    [Algebra (H.E.twistCurve d₀).toAffine.FunctionField Y]
    [IsScalarTower (ZMod p) (H.E.twistCurve d₀).toAffine.FunctionField Y]
    (hcov_U : IsUnramifiedAbelianCover (ZMod p) (H.E.twistCurve d₀).toAffine.FunctionField Y)
    (e_U : Gal(Y/(H.E.twistCurve d₀).toAffine.FunctionField) ≃*
      Multiplicative ((H.E.twistCurve d₀).toAffine.Point ⧸ U))
    (he_U_frob : ∀ T : (H.E.twistCurve d₀).toAffine.Point,
      e_U (hcov_U.placeFrob ((H.E.twistCurve d₀).toAffine.pointEquivDegreeOnePlace T).1) =
        Multiplicative.ofAdd (QuotientAddGroup.mk T))
    (y₁_to_Ω y₂_to_Ω : Y →ₐ[ZMod p] Ω)
    (hy₁_compat : ∀ w : (H.E.twistCurve d₀).toAffine.FunctionField,
      y₁_to_Ω (algebraMap (H.E.twistCurve d₀).toAffine.FunctionField Y w) =
        algebraMap (HyperellipticField (ZMod p) (Polynomial.map (Int.castRingHom (ZMod p)) H.C.g) d₀) Ω
          (H.ϕ₁.pullbackAlgHom (ZMod p) d₀ ((H.good₁ p hp₀ Fact.out).xDenK_ne_zero_of_algebra (ZMod p))
            ((H.good₁ p hp₀ Fact.out).rDenK_ne_zero_of_algebra (ZMod p))
            (H.ϕ₁.twistXRat_ne_C_of_xRat_ne_C hd₀ ((H.good₁ p hp₀ Fact.out).xRat_ne_C_of_algebra (ZMod p)))
            ((H.E.twistCurve d₀).toAffine.translation
              (Point.equivBaseChangeSelf (H.E.twistCurve d₀).toAffine (-R.1)) w)))
    (hy₂_compat : ∀ w : (H.E.twistCurve d₀).toAffine.FunctionField,
      y₂_to_Ω (algebraMap (H.E.twistCurve d₀).toAffine.FunctionField Y w) =
        algebraMap (HyperellipticField (ZMod p) (Polynomial.map (Int.castRingHom (ZMod p)) H.C.g) d₀) Ω
          (H.ϕ₂.pullbackAlgHom (ZMod p) d₀ ((H.good₂ p hp₀ Fact.out).xDenK_ne_zero_of_algebra (ZMod p))
            ((H.good₂ p hp₀ Fact.out).rDenK_ne_zero_of_algebra (ZMod p))
            (H.ϕ₂.twistXRat_ne_C_of_xRat_ne_C hd₀ ((H.good₂ p hp₀ Fact.out).xRat_ne_C_of_algebra (ZMod p)))
            ((H.E.twistCurve d₀).toAffine.translation
              (Point.equivBaseChangeSelf (H.E.twistCurve d₀).toAffine (-R.2)) w)))
    (hcovX₁ : IsUnramifiedAbelianCover (ZMod p)
      (HyperellipticField (ZMod p) (Polynomial.map (Int.castRingHom (ZMod p)) H.C.g) d₀)
      ↥(IntermediateField.adjoin
        (HyperellipticField (ZMod p) (Polynomial.map (Int.castRingHom (ZMod p)) H.C.g) d₀)
        (Set.range y₁_to_Ω)))
    (hcovX₂ : IsUnramifiedAbelianCover (ZMod p)
      (HyperellipticField (ZMod p) (Polynomial.map (Int.castRingHom (ZMod p)) H.C.g) d₀)
      ↥(IntermediateField.adjoin
        (HyperellipticField (ZMod p) (Polynomial.map (Int.castRingHom (ZMod p)) H.C.g) d₀)
        (Set.range y₂_to_Ω)))
    (hcov_pair : IsUnramifiedAbelianCover (ZMod p)
      (HyperellipticField (ZMod p) (Polynomial.map (Int.castRingHom (ZMod p)) H.C.g) d₀)
      ↥(IntermediateField.adjoin
        (HyperellipticField (ZMod p) (Polynomial.map (Int.castRingHom (ZMod p)) H.C.g) d₀)
        (Set.range y₁_to_Ω) ⊔
        IntermediateField.adjoin
          (HyperellipticField (ZMod p) (Polynomial.map (Int.castRingHom (ZMod p)) H.C.g) d₀)
          (Set.range y₂_to_Ω)))
    (hld : (IntermediateField.adjoin
      (HyperellipticField (ZMod p) (Polynomial.map (Int.castRingHom (ZMod p)) H.C.g) d₀)
      (Set.range y₁_to_Ω)).LinearDisjoint
      ↥(IntermediateField.adjoin
        (HyperellipticField (ZMod p) (Polynomial.map (Int.castRingHom (ZMod p)) H.C.g) d₀)
        (Set.range y₂_to_Ω)))
    (hrankX₁ : Module.finrank
      (HyperellipticField (ZMod p) (Polynomial.map (Int.castRingHom (ZMod p)) H.C.g) d₀)
      ↥(IntermediateField.adjoin
        (HyperellipticField (ZMod p) (Polynomial.map (Int.castRingHom (ZMod p)) H.C.g) d₀)
        (Set.range y₁_to_Ω)) =
      Module.finrank (H.E.twistCurve d₀).toAffine.FunctionField Y)
    (hrankX₂ : Module.finrank
      (HyperellipticField (ZMod p) (Polynomial.map (Int.castRingHom (ZMod p)) H.C.g) d₀)
      ↥(IntermediateField.adjoin
        (HyperellipticField (ZMod p) (Polynomial.map (Int.castRingHom (ZMod p)) H.C.g) d₀)
        (Set.range y₂_to_Ω)) =
      Module.finrank (H.E.twistCurve d₀).toAffine.FunctionField Y) :
    let F := HyperellipticField (ZMod p) (Polynomial.map (Int.castRingHom (ZMod p)) H.C.g) d₀
    let W := (H.E.twistCurve d₀).toAffine
    let hp₁ := H.good₁ p hp₀ Fact.out
    let hp₂ := H.good₂ p hp₀ Fact.out
    let X := ↥(IntermediateField.adjoin F (Set.range y₁_to_Ω) ⊔
      IntermediateField.adjoin F (Set.range y₂_to_Ω))
    ∃ e : Gal(X/F) ≃* Multiplicative ((W.Point ⧸ U) × (W.Point ⧸ U)),
      ∀ P : { Q : TauCeti.Place (ZMod p) F // Q.degree = 1 },
        e (hcov_pair.placeFrob P.1) =
          Multiplicative.ofAdd
            (QuotientAddGroup.mk
              (evalPlace H.ϕ₁ (ZMod p) d₀ hp₁.xDenK_ne_zero_zmod hp₁.rDenK_ne_zero_zmod
                (H.ϕ₁.twistXRat_ne_C_of_xRat_ne_C hd₀ hp₁.xRat_ne_C_zmod) P - R.1),
             QuotientAddGroup.mk
              (evalPlace H.ϕ₂ (ZMod p) d₀ hp₂.xDenK_ne_zero_zmod hp₂.rDenK_ne_zero_zmod
                (H.ϕ₂.twistXRat_ne_C_of_xRat_ne_C hd₀ hp₂.xRat_ne_C_zmod) P - R.2)) := by
  intro F W hp₁ hp₂ X
  let X₁ : IntermediateField F Ω := IntermediateField.adjoin F (Set.range y₁_to_Ω)
  let X₂ : IntermediateField F Ω := IntermediateField.adjoin F (Set.range y₂_to_Ω)
  have _ : FiniteDimensional F ↥X₁ := hcovX₁.finiteDimensional
  have _ : FiniteDimensional F ↥X₂ := hcovX₂.finiteDimensional
  have _ : IsGalois F ↥X₁ := hcovX₁.isGalois
  have _ : IsGalois F ↥X₂ := hcovX₂.isGalois
  let e_prod : Gal(↥(X₁ ⊔ X₂)/F) ≃* Gal(↥X₁/F) × Gal(↥X₂/F) :=
    compositumGaloisEquivProd X₁ X₂ hld
  let t₁ := W.translation (Point.equivBaseChangeSelf W (-R.1))
  let t₂ := W.translation (Point.equivBaseChangeSelf W (-R.2))
  let φ₁_pull : W.FunctionField →ₐ[ZMod p] F :=
    (H.ϕ₁.pullbackAlgHom (ZMod p) d₀ hp₁.xDenK_ne_zero_zmod hp₁.rDenK_ne_zero_zmod
      (H.ϕ₁.twistXRat_ne_C_of_xRat_ne_C hd₀ hp₁.xRat_ne_C_zmod)).comp t₁.toAlgHom
  let φ₂_pull : W.FunctionField →ₐ[ZMod p] F :=
    (H.ϕ₂.pullbackAlgHom (ZMod p) d₀ hp₂.xDenK_ne_zero_zmod hp₂.rDenK_ne_zero_zmod
      (H.ϕ₂.twistXRat_ne_C_of_xRat_ne_C hd₀ hp₂.xRat_ne_C_zmod)).comp t₂.toAlgHom
  have hF_ff := hcovX₁.isFunctionField_base
  have hW_ff := W.isFunctionField
  have _ : Algebra.IsIntegral ↥φ₁_pull.fieldRange F :=
    alg_isIntegral_fieldRange_of_hom hW_ff hF_ff φ₁_pull
  have _ : Algebra.IsIntegral ↥φ₂_pull.fieldRange F :=
    alg_isIntegral_fieldRange_of_hom hW_ff hF_ff φ₂_pull
  let e_mul_prod : Multiplicative (W.Point ⧸ U) × Multiplicative (W.Point ⧸ U) ≃*
      Multiplicative ((W.Point ⧸ U) × (W.Point ⧸ U)) :=
    { toFun := fun ⟨x, y⟩ ↦ Multiplicative.ofAdd (Multiplicative.toAdd x, Multiplicative.toAdd y)
      invFun := fun z ↦ (Multiplicative.ofAdd (Multiplicative.toAdd z).1,
        Multiplicative.ofAdd (Multiplicative.toAdd z).2)
      left_inv := fun ⟨_, _⟩ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_mul' := fun ⟨_, _⟩ ⟨_, _⟩ ↦ rfl }
  obtain ⟨e₁, he₁⟩ := pullbackGalEquiv_placeFrob φ₁_pull hcov_U y₁_to_Ω hy₁_compat hcovX₁ hrankX₁
  obtain ⟨e₂, he₂⟩ := pullbackGalEquiv_placeFrob φ₂_pull hcov_U y₂_to_Ω hy₂_compat hcovX₂ hrankX₂
  let e_final : Gal(X/F) ≃* Multiplicative ((W.Point ⧸ U) × (W.Point ⧸ U)) :=
    e_prod.trans ((MulEquiv.prodCongr (e₁.trans e_U) (e₂.trans e_U)).trans e_mul_prod)
  refine ⟨e_final, fun P ↦ ?_⟩
  have hcomp₁ : (e_prod (hcov_pair.placeFrob P.1)).1 = hcovX₁.placeFrob P.1 := by
    let _ : Algebra ↥X₁ ↥(X₁ ⊔ X₂) := (IntermediateField.inclusion le_sup_left).toAlgebra
    have _ : IsScalarTower (ZMod p) ↥X₁ ↥(X₁ ⊔ X₂) := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
    have _ : IsScalarTower F ↥X₁ ↥(X₁ ⊔ X₂) := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
    exact lemma_A_6_i (M := X₁) hcov_pair P.1
  have hcomp₂ : (e_prod (hcov_pair.placeFrob P.1)).2 = hcovX₂.placeFrob P.1 := by
    let _ : Algebra ↥X₂ ↥(X₁ ⊔ X₂) := (IntermediateField.inclusion le_sup_right).toAlgebra
    have _ : IsScalarTower (ZMod p) ↥X₂ ↥(X₁ ⊔ X₂) := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
    have _ : IsScalarTower F ↥X₂ ↥(X₁ ⊔ X₂) := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
    exact lemma_A_6_i (M := X₂) hcov_pair P.1
  have hfst : e_U (e₁ (e_prod (hcov_pair.placeFrob P.1)).1) =
      Multiplicative.ofAdd (QuotientAddGroup.mk
        (evalPlace H.ϕ₁ (ZMod p) d₀ hp₁.xDenK_ne_zero_zmod hp₁.rDenK_ne_zero_zmod
          (H.ϕ₁.twistXRat_ne_C_of_xRat_ne_C hd₀ hp₁.xRat_ne_C_zmod) P - R.1)) := by
    rw [hcomp₁, he₁ P.1 P.2, evalPlace_restrict_translation H.ϕ₁ hp₁ hd₀ R.1 P, he_U_frob]
  have hsnd : e_U (e₂ (e_prod (hcov_pair.placeFrob P.1)).2) =
      Multiplicative.ofAdd (QuotientAddGroup.mk
        (evalPlace H.ϕ₂ (ZMod p) d₀ hp₂.xDenK_ne_zero_zmod hp₂.rDenK_ne_zero_zmod
          (H.ϕ₂.twistXRat_ne_C_of_xRat_ne_C hd₀ hp₂.xRat_ne_C_zmod) P - R.2)) := by
    rw [hcomp₂, he₂ P.1 P.2, evalPlace_restrict_translation H.ϕ₂ hp₂ hd₀ R.2 P, he_U_frob]
  change e_mul_prod (e_U (e₁ (e_prod (hcov_pair.placeFrob P.1)).1),
    e_U (e₂ (e_prod (hcov_pair.placeFrob P.1)).2)) = _
  rw [hfst, hsnd]
  rfl

/-- Explicit `p`-primary disjointness condition for the quotient cover `Y_U` shifted by `R`
over all algebraically closed extensions `Ω` of `F = 𝔽_p(C_{d₀})`. -/
def QuotientPDisjointAt
    (H : HypothesesH0ToH2) (p : ℕ) [Fact p.Prime] (hp₀ : H.P₀ ≤ p)
    {d₀ : ZMod p} (hd₀ : d₀ ≠ 0)
    [Fact (Irreducible (twistCurvePoly (ZMod p)
      (Polynomial.map (Int.castRingHom (ZMod p)) H.C.g) d₀))]
    (U : AddSubgroup (H.E.twistCurve d₀).toAffine.Point)
    (R : (H.E.twistCurve d₀).toAffine.Point × (H.E.twistCurve d₀).toAffine.Point) : Prop :=
  let hp₁ := H.good₁ p hp₀ Fact.out
  let hp₂ := H.good₂ p hp₀ Fact.out
  let W := (H.E.twistCurve d₀).toAffine
  let _ : (H.E.twistCurve d₀).IsElliptic := isElliptic_twist_zmod_of_ne_zero hp₁.elliptic_good hd₀
  let φ := langFrobeniusSubOneIsogeny W
  let e_base := φ.fieldPullback.equivFieldRange
  let _ : Algebra W.FunctionField (quotientCoverField W U) :=
    Algebra.compHom (quotientCoverField W U) e_base.toRingHom
  let F := HyperellipticField (ZMod p) (Polynomial.map (Int.castRingHom (ZMod p)) H.C.g) d₀
  let k := AlgebraicClosure (ZMod p)
  let Ω := AlgebraicClosure F
  let t₁ := W.translation (Point.equivBaseChangeSelf W (-R.1))
  let t₂ := W.translation (Point.equivBaseChangeSelf W (-R.2))
  ∀ (i_k : k →ₐ[ZMod p] Ω),
    let _ : Algebra k Ω := i_k.toRingHom.toAlgebra
    ∀ (y₁_to_Ω y₂_to_Ω : quotientCoverField W U →ₐ[ZMod p] Ω),
      (∀ w : W.FunctionField,
        y₁_to_Ω (algebraMap W.FunctionField (quotientCoverField W U) w) =
          algebraMap F Ω (H.ϕ₁.pullbackAlgHom (ZMod p) d₀
            (hp₁.xDenK_ne_zero_of_algebra (ZMod p))
            (hp₁.rDenK_ne_zero_of_algebra (ZMod p))
            (H.ϕ₁.twistXRat_ne_C_of_xRat_ne_C hd₀ (hp₁.xRat_ne_C_of_algebra (ZMod p)))
            (t₁ w))) →
      (∀ w : W.FunctionField,
        y₂_to_Ω (algebraMap W.FunctionField (quotientCoverField W U) w) =
          algebraMap F Ω (H.ϕ₂.pullbackAlgHom (ZMod p) d₀
            (hp₂.xDenK_ne_zero_of_algebra (ZMod p))
            (hp₂.rDenK_ne_zero_of_algebra (ZMod p))
            (H.ϕ₂.twistXRat_ne_C_of_xRat_ne_C hd₀ (hp₂.xRat_ne_C_of_algebra (ZMod p)))
            (t₂ w))) →
      ∀ (W₁_k Y₁_k W₂_k Y₂_k F_k : IntermediateField k Ω),
        F_k = IntermediateField.adjoin k (Set.range (algebraMap F Ω)) →
        W₁_k = IntermediateField.adjoin k (Set.range fun w : W.FunctionField ↦
          y₁_to_Ω (algebraMap W.FunctionField (quotientCoverField W U) (t₁.symm w))) →
        W₂_k = IntermediateField.adjoin k (Set.range fun w : W.FunctionField ↦
          y₂_to_Ω (algebraMap W.FunctionField (quotientCoverField W U) (t₂.symm w))) →
        Y₁_k = IntermediateField.adjoin k (Set.range y₁_to_Ω) →
        Y₂_k = IntermediateField.adjoin k (Set.range y₂_to_Ω) →
        PDisjointAt W₁_k Y₁_k W₂_k Y₂_k F_k p

/-- Lemma 4.2 (`p`-disjoint form): given an additive subgroup `U ≤ E_{d₀}(𝔽_p)` with
`Nat.card (E_{d₀}(𝔽_p) ⧸ U)` coprime to `H.c_ker` satisfying `QuotientPDisjointAt` and any shift
`R ∈ E_{d₀}(𝔽_p) × E_{d₀}(𝔽_p)`, there exists an unramified abelian cover `X_U^R / 𝔽_p(C_{d₀})`
with Galois group `(E_{d₀}(𝔽_p) ⧸ U) × (E_{d₀}(𝔽_p) ⧸ U)` whose geometric Frobenius at any
degree-1 place `P` is the quotient class `[Φ(P) - R]`. -/
theorem lemma_4_2_of_p_disjoint
    (H : HypothesesH0ToH2) {p : ℕ} [Fact p.Prime] (hp₀ : H.P₀ ≤ p)
    {d₀ : ZMod p} (hd₀ : d₀ ≠ 0)
    [Fact (Irreducible (twistCurvePoly (ZMod p)
      (Polynomial.map (Int.castRingHom (ZMod p)) H.C.g) d₀))]
    (U : AddSubgroup (H.E.twistCurve d₀).toAffine.Point)
    (R : (H.E.twistCurve d₀).toAffine.Point × (H.E.twistCurve d₀).toAffine.Point)
    (hcop : Nat.Coprime (Nat.card ((H.E.twistCurve d₀).toAffine.Point ⧸ U)) H.c_ker)
    (hp_disj : QuotientPDisjointAt H p hp₀ hd₀ U R) :
    let F := HyperellipticField (ZMod p) (Polynomial.map (Int.castRingHom (ZMod p)) H.C.g) d₀
    let W := (H.E.twistCurve d₀).toAffine
    let hp₁ := H.good₁ p hp₀ Fact.out
    let hp₂ := H.good₂ p hp₀ Fact.out
    let _ : (H.E.twistCurve d₀).IsElliptic := isElliptic_twist_zmod_of_ne_zero hp₁.elliptic_good hd₀
    ∃ (X : Type) (_ : Field X) (_ : Algebra (ZMod p) X) (_ : Algebra F X)
      (_ : IsScalarTower (ZMod p) F X) (hcov : IsUnramifiedAbelianCover (ZMod p) F X)
      (e : Gal(X/F) ≃* Multiplicative ((W.Point ⧸ U) × (W.Point ⧸ U))),
      ∀ P : { Q : TauCeti.Place (ZMod p) F // Q.degree = 1 },
        e (hcov.placeFrob P.1) =
          Multiplicative.ofAdd
            (QuotientAddGroup.mk
              (evalPlace H.ϕ₁ (ZMod p) d₀ hp₁.xDenK_ne_zero_zmod hp₁.rDenK_ne_zero_zmod
                (H.ϕ₁.twistXRat_ne_C_of_xRat_ne_C hd₀ hp₁.xRat_ne_C_zmod) P - R.1),
             QuotientAddGroup.mk
              (evalPlace H.ϕ₂ (ZMod p) d₀ hp₂.xDenK_ne_zero_zmod hp₂.rDenK_ne_zero_zmod
                (H.ϕ₂.twistXRat_ne_C_of_xRat_ne_C hd₀ hp₂.xRat_ne_C_zmod) P - R.2)) := by
  intro F W hp₁ hp₂ hell
  let φ := langFrobeniusSubOneIsogeny W
  let e_base := φ.fieldPullback.equivFieldRange
  let _ : Algebra W.FunctionField (quotientCoverField W U) :=
    Algebra.compHom (quotientCoverField W U) e_base.toRingHom
  have _ : IsScalarTower (ZMod p) W.FunctionField (quotientCoverField W U) :=
    isScalarTower_compHom_algEquiv e_base
  obtain ⟨hcov_U, e_U, he_U_frob, hfin_U⟩ := quotientCover_props W U
  have hcop' : Nat.Coprime (Module.finrank W.FunctionField (quotientCoverField W U)) H.c_ker :=
    hfin_U ▸ hcop
  let k := AlgebraicClosure (ZMod p)
  have _ : Fact (Irreducible (twistCurvePoly k (Polynomial.map (Int.castRingHom k) H.C.g) 1)) :=
    ⟨hyperelliptic_good_irreducible_one_k H.C hp₁.curve_good⟩
  let Ω := AlgebraicClosure F
  obtain ⟨lam, hlam, f₁_to_Ω, k_to_Ω, hf₁_k⟩ := mkAlgClosureLiftSetup H.C p hd₀
  let F₁ := HyperellipticField k (Polynomial.map (Int.castRingHom k) H.C.g) 1
  let _ : Algebra F F₁ := (baseChangeToOneHom H.C lam hlam).toRingHom.toAlgebra
  let _ : Algebra k Ω := k_to_Ω.toRingHom.toAlgebra
  have _ : IsScalarTower (ZMod p) k Ω := isScalarTower_of_algHom k_to_Ω
  let t₁ := W.translation (Point.equivBaseChangeSelf W (-R.1))
  let t₂ := W.translation (Point.equivBaseChangeSelf W (-R.2))
  obtain ⟨y₁_to_Ω, hy₁_compat⟩ := liftSubcoverToAlgClosure hd₀ H.ϕ₁ hp₁ t₁ (quotientCoverField W U) hcov_U
  obtain ⟨y₂_to_Ω, hy₂_compat⟩ := liftSubcoverToAlgClosure hd₀ H.ϕ₂ hp₂ t₂ (quotientCoverField W U) hcov_U
  let f₁_k_hom : F₁ →ₐ[k] Ω := { f₁_to_Ω with commutes' := hf₁_k }
  let W₁ := (H.E.twistCurve (1 : k)).toAffine
  let w₁_to_Ω : W₁.FunctionField →ₐ[k] Ω := f₁_k_hom.comp (pullbackOneAlgHom H.ϕ₁ hp₁)
  let w₂_to_Ω : W₁.FunctionField →ₐ[k] Ω := f₁_k_hom.comp (pullbackOneAlgHom H.ϕ₂ hp₂)
  let W₁_k := w₁_to_Ω.fieldRange
  let W₂_k := w₂_to_Ω.fieldRange
  let Y₁_k := IntermediateField.adjoin k (Set.range y₁_to_Ω)
  let Y₂_k := IntermediateField.adjoin k (Set.range y₂_to_Ω)
  let F_k := IntermediateField.adjoin k (Set.range (algebraMap F Ω))
  have hW₁_adj : W₁_k = IntermediateField.adjoin k (Set.range fun w : W.FunctionField ↦
      y₁_to_Ω (algebraMap W.FunctionField (quotientCoverField W U) (t₁.symm w))) :=
    fieldRange_eq_adjoin_of_adjoin_top (ellipticBaseChangeToOneHom H.E lam hlam) w₁_to_Ω _
      (adjoin_ellipticBaseChangeToOneHom_eq_top H.E lam hlam) fun w ↦ by
        rw [hy₁_compat (t₁.symm w), t₁.apply_symm_apply]
        change f₁_to_Ω (pullbackOneAlgHom H.ϕ₁ hp₁ (ellipticBaseChangeToOneHom H.E lam hlam w)) = _
        rw [← baseChangeToOneHom_comp_pullbackAlgHom H.ϕ₁ hp₁ hd₀ lam hlam w]
        exact f₁_to_Ω.commutes _
  have hW₂_adj : W₂_k = IntermediateField.adjoin k (Set.range fun w : W.FunctionField ↦
      y₂_to_Ω (algebraMap W.FunctionField (quotientCoverField W U) (t₂.symm w))) :=
    fieldRange_eq_adjoin_of_adjoin_top (ellipticBaseChangeToOneHom H.E lam hlam) w₂_to_Ω _
      (adjoin_ellipticBaseChangeToOneHom_eq_top H.E lam hlam) fun w ↦ by
        rw [hy₂_compat (t₂.symm w), t₂.apply_symm_apply]
        change f₁_to_Ω (pullbackOneAlgHom H.ϕ₂ hp₂ (ellipticBaseChangeToOneHom H.E lam hlam w)) = _
        rw [← baseChangeToOneHom_comp_pullbackAlgHom H.ϕ₂ hp₂ hd₀ lam hlam w]
        exact f₁_to_Ω.commutes _
  have hpd := hp_disj k_to_Ω y₁_to_Ω y₂_to_Ω hy₁_compat hy₂_compat
    W₁_k Y₁_k W₂_k Y₂_k F_k rfl hW₁_adj hW₂_adj rfl rfl
  obtain ⟨hcovX₁, hcovX₂, hcov_pair, hld, hrankX₁, hrankX₂, _⟩ :=
    lemma_4_1_subcover_of_embed_p_disjoint H hp₀ hd₀ t₁ t₂ (quotientCoverField W U)
      (quotientCoverField W U) hcov_U hcov_U hcop' hcop' y₁_to_Ω y₂_to_Ω hy₁_compat hy₂_compat
      lam hlam f₁_to_Ω hf₁_k W₁_k Y₁_k W₂_k Y₂_k F_k rfl rfl rfl rfl rfl hpd.1 hpd.2.1 hpd.2.2
  obtain ⟨e_final, he_final⟩ :=
    lemma_4_2_of_subcover_witness H hp₀ hd₀ U R hcov_U e_U
      he_U_frob y₁_to_Ω y₂_to_Ω hy₁_compat hy₂_compat hcovX₁ hcovX₂ hcov_pair hld hrankX₁ hrankX₂
  exact ⟨_, inferInstance, inferInstance, inferInstance, inferInstance, hcov_pair, e_final, he_final⟩

/-- Lemma 4.2: given an additive subgroup `U ≤ E_{d₀}(𝔽_p)` with
`Nat.Coprime (Nat.card (E_{d₀}(𝔽_p) ⧸ U)) (p * H.c_ker)` and a shift `R ∈ E_{d₀}(𝔽_p)²`,
there exists an unramified abelian cover `X_U^R / 𝔽_p(C_{d₀})` with Galois group
`(E_{d₀}(𝔽_p) ⧸ U) × (E_{d₀}(𝔽_p) ⧸ U)` whose geometric Frobenius at any degree-1 place `P` is
`[Φ(P) - R]`. -/
theorem lemma_4_2
    (H : HypothesesH0ToH2) {p : ℕ} [Fact p.Prime] (hp₀ : H.P₀ ≤ p)
    {d₀ : ZMod p} (hd₀ : d₀ ≠ 0)
    [Fact (Irreducible (twistCurvePoly (ZMod p)
      (Polynomial.map (Int.castRingHom (ZMod p)) H.C.g) d₀))]
    (U : AddSubgroup (H.E.twistCurve d₀).toAffine.Point)
    (R : (H.E.twistCurve d₀).toAffine.Point × (H.E.twistCurve d₀).toAffine.Point)
    (hcop : Nat.Coprime (Nat.card ((H.E.twistCurve d₀).toAffine.Point ⧸ U)) (p * H.c_ker)) :
    let F := HyperellipticField (ZMod p) (Polynomial.map (Int.castRingHom (ZMod p)) H.C.g) d₀
    let W := (H.E.twistCurve d₀).toAffine
    let hp₁ := H.good₁ p hp₀ Fact.out
    let hp₂ := H.good₂ p hp₀ Fact.out
    let _ : (H.E.twistCurve d₀).IsElliptic := isElliptic_twist_zmod_of_ne_zero hp₁.elliptic_good hd₀
    ∃ (X : Type) (_ : Field X) (_ : Algebra (ZMod p) X) (_ : Algebra F X)
      (_ : IsScalarTower (ZMod p) F X) (hcov : IsUnramifiedAbelianCover (ZMod p) F X)
      (e : Gal(X/F) ≃* Multiplicative ((W.Point ⧸ U) × (W.Point ⧸ U))),
      ∀ P : { Q : TauCeti.Place (ZMod p) F // Q.degree = 1 },
        e (hcov.placeFrob P.1) =
          Multiplicative.ofAdd
            (QuotientAddGroup.mk
              (evalPlace H.ϕ₁ (ZMod p) d₀ hp₁.xDenK_ne_zero_zmod hp₁.rDenK_ne_zero_zmod
                (H.ϕ₁.twistXRat_ne_C_of_xRat_ne_C hd₀ hp₁.xRat_ne_C_zmod) P - R.1),
             QuotientAddGroup.mk
              (evalPlace H.ϕ₂ (ZMod p) d₀ hp₂.xDenK_ne_zero_zmod hp₂.rDenK_ne_zero_zmod
                (H.ϕ₂.twistXRat_ne_C_of_xRat_ne_C hd₀ hp₂.xRat_ne_C_zmod) P - R.2)) := by
  intro F W hp₁ hp₂ hell
  let φ := langFrobeniusSubOneIsogeny W
  let e_base := φ.fieldPullback.equivFieldRange
  let _ : Algebra W.FunctionField (quotientCoverField W U) :=
    Algebra.compHom (quotientCoverField W U) e_base.toRingHom
  have _ : IsScalarTower (ZMod p) W.FunctionField (quotientCoverField W U) :=
    isScalarTower_compHom_algEquiv e_base
  obtain ⟨hcov_U, e_U, he_U_frob, hfin_U⟩ := quotientCover_props W U
  have hcop' : Nat.Coprime (Module.finrank W.FunctionField (quotientCoverField W U)) (p * H.c_ker) :=
    hfin_U ▸ hcop
  let k := AlgebraicClosure (ZMod p)
  have _ : Fact (Irreducible (twistCurvePoly k (Polynomial.map (Int.castRingHom k) H.C.g) 1)) :=
    ⟨hyperelliptic_good_irreducible_one_k H.C hp₁.curve_good⟩
  let Ω := AlgebraicClosure F
  obtain ⟨lam, hlam, f₁_to_Ω, k_to_Ω, hf₁_k⟩ := mkAlgClosureLiftSetup H.C p hd₀
  let _ : Algebra k Ω := k_to_Ω.toRingHom.toAlgebra
  have _ : IsScalarTower (ZMod p) k Ω := isScalarTower_of_algHom k_to_Ω
  let t₁ := W.translation (Point.equivBaseChangeSelf W (-R.1))
  let t₂ := W.translation (Point.equivBaseChangeSelf W (-R.2))
  obtain ⟨y₁_to_Ω, hy₁_compat⟩ := liftSubcoverToAlgClosure hd₀ H.ϕ₁ hp₁ t₁ (quotientCoverField W U) hcov_U
  obtain ⟨y₂_to_Ω, hy₂_compat⟩ := liftSubcoverToAlgClosure hd₀ H.ϕ₂ hp₂ t₂ (quotientCoverField W U) hcov_U
  obtain ⟨hcovX₁, hcovX₂, hcov_pair, hld, hrankX₁, hrankX₂, _⟩ :=
    lemma_4_1_subcover_of_embed H hp₀ hd₀ t₁ t₂ (quotientCoverField W U)
      (quotientCoverField W U) hcov_U hcov_U hcop' hcop' y₁_to_Ω y₂_to_Ω hy₁_compat hy₂_compat
      lam hlam f₁_to_Ω hf₁_k
  obtain ⟨e_final, he_final⟩ :=
    lemma_4_2_of_subcover_witness H hp₀ hd₀ U R hcov_U e_U
      he_U_frob y₁_to_Ω y₂_to_Ω hy₁_compat hy₂_compat hcovX₁ hcovX₂ hcov_pair hld hrankX₁ hrankX₂
  exact ⟨_, inferInstance, inferInstance, inferInstance, inferInstance, hcov_pair, e_final, he_final⟩

/-!
## Section 4.3: Equidistribution in cosets (`Proposition 4.3`)
-/

private lemma coset_subgroup_index {G : Type*} [AddCommGroup G]
    (U : AddSubgroup G) (H_sub : AddSubgroup (G × G)) (hU : U.prod U ≤ H_sub) :
    let π : G × G →+ (G ⧸ U) × (G ⧸ U) :=
      { toFun := fun x ↦ (QuotientAddGroup.mk x.1, QuotientAddGroup.mk x.2)
        map_zero' := by simp
        map_add' := fun x y ↦ by simp [QuotientAddGroup.mk_add] }
    let H_bar : AddSubgroup ((G ⧸ U) × (G ⧸ U)) := H_sub.map π
    (∀ x : G × G, π x ∈ H_bar ↔ x ∈ H_sub) ∧ H_bar.index = H_sub.index := by
  intro π H_bar
  have hker : π.ker = U.prod U := by
    ext ⟨a, b⟩
    rw [AddMonoidHom.mem_ker]
    change (QuotientAddGroup.mk a, QuotientAddGroup.mk b) = (0, 0) ↔ (a, b) ∈ U.prod U
    rw [Prod.ext_iff, QuotientAddGroup.eq_zero_iff, QuotientAddGroup.eq_zero_iff,
      AddSubgroup.mem_prod]
  have hsurj : Function.Surjective π := by
    rintro ⟨⟨a⟩, ⟨b⟩⟩
    exact ⟨(a, b), rfl⟩
  have hrange : π.range = ⊤ := AddMonoidHom.range_eq_top.mpr hsurj
  constructor
  · intro x
    constructor
    · rintro ⟨y, hy, hyx⟩
      have hsub : x - y ∈ π.ker := by
        rw [AddMonoidHom.mem_ker, map_sub, hyx, sub_self]
      rw [hker] at hsub
      have hxy := hU hsub
      rw [← sub_add_cancel x y]
      exact add_mem hxy hy
    · intro hx
      exact ⟨x, hx, rfl⟩
  · have him := AddSubgroup.index_map H_sub π
    rw [hker, sup_of_le_left hU, hrange, AddSubgroup.index_top, mul_one] at him
    exact him

private lemma prop_4_3_of_witness
    (H : HypothesesH0ToH2) {p : ℕ} [Fact p.Prime] (hp₀ : H.P₀ ≤ p)
    {d₀ : ZMod p} (hd₀ : d₀ ≠ 0)
    [Fact (Irreducible (twistCurvePoly (ZMod p)
      (Polynomial.map (Int.castRingHom (ZMod p)) H.C.g) d₀))]
    (U : AddSubgroup (H.E.twistCurve d₀).toAffine.Point)
    (H_sub : AddSubgroup ((H.E.twistCurve d₀).toAffine.Point × (H.E.twistCurve d₀).toAffine.Point))
    (hU_le : U.prod U ≤ H_sub)
    (R : (H.E.twistCurve d₀).toAffine.Point × (H.E.twistCurve d₀).toAffine.Point)
    {X : Type} [Field X] [Algebra (ZMod p) X]
    [Algebra (HyperellipticField (ZMod p) (Polynomial.map (Int.castRingHom (ZMod p)) H.C.g) d₀) X]
    [IsScalarTower (ZMod p)
      (HyperellipticField (ZMod p) (Polynomial.map (Int.castRingHom (ZMod p)) H.C.g) d₀) X]
    (hcov : IsUnramifiedAbelianCover (ZMod p)
      (HyperellipticField (ZMod p) (Polynomial.map (Int.castRingHom (ZMod p)) H.C.g) d₀) X)
    (e : Gal(X/(HyperellipticField (ZMod p) (Polynomial.map (Int.castRingHom (ZMod p)) H.C.g) d₀)) ≃*
      Multiplicative (((H.E.twistCurve d₀).toAffine.Point ⧸ U) ×
        ((H.E.twistCurve d₀).toAffine.Point ⧸ U)))
    (he_frob : ∀ P : { Q : TauCeti.Place (ZMod p)
        (HyperellipticField (ZMod p) (Polynomial.map (Int.castRingHom (ZMod p)) H.C.g) d₀) //
        Q.degree = 1 },
      let hp₁ := H.good₁ p hp₀ Fact.out
      let hp₂ := H.good₂ p hp₀ Fact.out
      have _ : (H.E.twistCurve d₀).IsElliptic := isElliptic_twist_zmod_of_ne_zero hp₁.elliptic_good hd₀
      e (hcov.placeFrob P.1) =
        Multiplicative.ofAdd
          (QuotientAddGroup.mk
            (evalPlace H.ϕ₁ (ZMod p) d₀ hp₁.xDenK_ne_zero_zmod hp₁.rDenK_ne_zero_zmod
              (H.ϕ₁.twistXRat_ne_C_of_xRat_ne_C hd₀ hp₁.xRat_ne_C_zmod) P - R.1),
           QuotientAddGroup.mk
            (evalPlace H.ϕ₂ (ZMod p) d₀ hp₂.xDenK_ne_zero_zmod hp₂.rDenK_ne_zero_zmod
              (H.ϕ₂.twistXRat_ne_C_of_xRat_ne_C hd₀ hp₂.xRat_ne_C_zmod) P - R.2))) :
    let F := HyperellipticField (ZMod p) (Polynomial.map (Int.castRingHom (ZMod p)) H.C.g) d₀
    let hp₁ := H.good₁ p hp₀ Fact.out
    let hp₂ := H.good₂ p hp₀ Fact.out
    have _ : (H.E.twistCurve d₀).IsElliptic := isElliptic_twist_zmod_of_ne_zero hp₁.elliptic_good hd₀
    |(Nat.card { P : { Q : TauCeti.Place (ZMod p) F // Q.degree = 1 } //
        (evalPlace H.ϕ₁ (ZMod p) d₀ hp₁.xDenK_ne_zero_zmod hp₁.rDenK_ne_zero_zmod
          (H.ϕ₁.twistXRat_ne_C_of_xRat_ne_C hd₀ hp₁.xRat_ne_C_zmod) P - R.1,
         evalPlace H.ϕ₂ (ZMod p) d₀ hp₂.xDenK_ne_zero_zmod hp₂.rDenK_ne_zero_zmod
          (H.ϕ₂.twistXRat_ne_C_of_xRat_ne_C hd₀ hp₂.xRat_ne_C_zmod) P - R.2) ∈ H_sub } : ℝ) -
      (cardDegOnePlaces (ZMod p) F : ℝ) / (H_sub.index : ℝ)| ≤
      (2 * (H.C.genus : ℝ) - 2) * Real.sqrt p := by
  intro F hp₁ hp₂ _
  let W := (H.E.twistCurve d₀).toAffine
  let π : W.Point × W.Point →+ (W.Point ⧸ U) × (W.Point ⧸ U) :=
    { toFun := fun x ↦ (QuotientAddGroup.mk x.1, QuotientAddGroup.mk x.2)
      map_zero' := by simp
      map_add' := fun x y ↦ by simp [QuotientAddGroup.mk_add] }
  obtain ⟨hmem_bar, hidx_bar⟩ := coset_subgroup_index U H_sub hU_le
  let H_gal : Subgroup Gal(X/F) := (AddSubgroup.toSubgroup (H_sub.map π)).comap e.toMonoidHom
  have hidx_gal : H_gal.index = H_sub.index := by
    rw [Subgroup.index_comap, MonoidHom.range_eq_top.mpr e.surjective,
      Subgroup.relIndex_top_right, AddSubgroup.index_toSubgroup]
    exact hidx_bar
  have hmem_gal : ∀ P : { Q : TauCeti.Place (ZMod p) F // Q.degree = 1 },
      hcov.placeFrob P.1 ∈ H_gal ↔
        (evalPlace H.ϕ₁ (ZMod p) d₀ hp₁.xDenK_ne_zero_zmod hp₁.rDenK_ne_zero_zmod
          (H.ϕ₁.twistXRat_ne_C_of_xRat_ne_C hd₀ hp₁.xRat_ne_C_zmod) P - R.1,
         evalPlace H.ϕ₂ (ZMod p) d₀ hp₂.xDenK_ne_zero_zmod hp₂.rDenK_ne_zero_zmod
          (H.ϕ₂.twistXRat_ne_C_of_xRat_ne_C hd₀ hp₂.xRat_ne_C_zmod) P - R.2) ∈ H_sub := fun P ↦ by
    change e (hcov.placeFrob P.1) ∈ AddSubgroup.toSubgroup (H_sub.map π) ↔ _
    rw [he_frob P]
    exact hmem_bar (_, _)
  have heq_card :
      Nat.card { P : TauCeti.Place (ZMod p) F // P.degree = 1 ∧ hcov.placeFrob P ∈ H_gal } =
      Nat.card { P : { Q : TauCeti.Place (ZMod p) F // Q.degree = 1 } //
        (evalPlace H.ϕ₁ (ZMod p) d₀ hp₁.xDenK_ne_zero_zmod hp₁.rDenK_ne_zero_zmod
          (H.ϕ₁.twistXRat_ne_C_of_xRat_ne_C hd₀ hp₁.xRat_ne_C_zmod) P - R.1,
         evalPlace H.ϕ₂ (ZMod p) d₀ hp₂.xDenK_ne_zero_zmod hp₂.rDenK_ne_zero_zmod
          (H.ϕ₂.twistXRat_ne_C_of_xRat_ne_C hd₀ hp₂.xRat_ne_C_zmod) P - R.2) ∈ H_sub } :=
    Nat.card_congr
      { toFun := fun P ↦ ⟨⟨P.1, P.2.1⟩, (hmem_gal ⟨P.1, P.2.1⟩).mp P.2.2⟩
        invFun := fun P ↦ ⟨P.1.1, P.1.2, (hmem_gal P.1).mpr P.2⟩
        left_inv := fun _ ↦ Subtype.ext rfl
        right_inv := fun _ ↦ Subtype.ext (Subtype.ext rfl) }
  have _ : Fact (Irreducible (twistCurvePoly (ZMod p) (H.C.polyK (ZMod p)) d₀)) := ‹Fact _›
  have hgenus : genus (ZMod p) F = H.C.genus :=
    HyperellipticField.genus_eq_curve_genus H.C hp₁.curve_good.two_ne_zero
      hp₁.curve_good.2.2.2 hp₁.curve_good.natDegree_polyK_zmod hd₀
  have hA7 := lemma_A_7_index hcov H_gal (hgenus ▸ le_trans (by norm_num) H.C.genus_ge_two)
  rwa [heq_card, hidx_gal, hgenus, Nat.card_zmod p] at hA7

/-- Proposition 4.3 (`p`-disjoint form): discrepancy bound for degree-1 places of `C_{d₀}(𝔽_p)`
mapping into a coset `R + H_sub` containing `U × U`. -/
theorem prop_4_3_of_p_disjoint
    (H : HypothesesH0ToH2) {p : ℕ} [Fact p.Prime] (hp₀ : H.P₀ ≤ p)
    {d₀ : ZMod p} (hd₀ : d₀ ≠ 0)
    [Fact (Irreducible (twistCurvePoly (ZMod p)
      (Polynomial.map (Int.castRingHom (ZMod p)) H.C.g) d₀))]
    (U : AddSubgroup (H.E.twistCurve d₀).toAffine.Point)
    (H_sub : AddSubgroup ((H.E.twistCurve d₀).toAffine.Point × (H.E.twistCurve d₀).toAffine.Point))
    (hU_le : U.prod U ≤ H_sub)
    (R : (H.E.twistCurve d₀).toAffine.Point × (H.E.twistCurve d₀).toAffine.Point)
    (hcop : Nat.Coprime (Nat.card ((H.E.twistCurve d₀).toAffine.Point ⧸ U)) H.c_ker)
    (hp_disj : QuotientPDisjointAt H p hp₀ hd₀ U R) :
    let F := HyperellipticField (ZMod p) (Polynomial.map (Int.castRingHom (ZMod p)) H.C.g) d₀
    let hp₁ := H.good₁ p hp₀ Fact.out
    let hp₂ := H.good₂ p hp₀ Fact.out
    let _ : (H.E.twistCurve d₀).IsElliptic := isElliptic_twist_zmod_of_ne_zero hp₁.elliptic_good hd₀
    |(Nat.card { P : { Q : TauCeti.Place (ZMod p) F // Q.degree = 1 } //
        (evalPlace H.ϕ₁ (ZMod p) d₀ hp₁.xDenK_ne_zero_zmod hp₁.rDenK_ne_zero_zmod
          (H.ϕ₁.twistXRat_ne_C_of_xRat_ne_C hd₀ hp₁.xRat_ne_C_zmod) P - R.1,
         evalPlace H.ϕ₂ (ZMod p) d₀ hp₂.xDenK_ne_zero_zmod hp₂.rDenK_ne_zero_zmod
          (H.ϕ₂.twistXRat_ne_C_of_xRat_ne_C hd₀ hp₂.xRat_ne_C_zmod) P - R.2) ∈ H_sub } : ℝ) -
      (cardDegOnePlaces (ZMod p) F : ℝ) / (H_sub.index : ℝ)| ≤
      (2 * (H.C.genus : ℝ) - 2) * Real.sqrt p := by
  obtain ⟨X, _, _, _, _, hcov, e, he_frob⟩ := lemma_4_2_of_p_disjoint H hp₀ hd₀ U R hcop hp_disj
  exact prop_4_3_of_witness H hp₀ hd₀ U H_sub hU_le R hcov e he_frob

/-- Proposition 4.3: for any subgroup `U ≤ E_{d₀}(𝔽_p)` with
`Nat.Coprime (Nat.card (E_{d₀}(𝔽_p) ⧸ U)) (p * H.c_ker)`, any `H_sub ≤ E_{d₀}(𝔽_p)²` containing
`U × U`, and any shift `R`,
`|#{P ∈ C_{d₀}(𝔽_p) : Φ(P) ∈ R + H_sub} - #C_{d₀}(𝔽_p) / [E_{d₀}(𝔽_p)² : H_sub]| ≤ (2 g_C - 2) √p`. -/
theorem prop_4_3
    (H : HypothesesH0ToH2) {p : ℕ} [Fact p.Prime] (hp₀ : H.P₀ ≤ p)
    {d₀ : ZMod p} (hd₀ : d₀ ≠ 0)
    [Fact (Irreducible (twistCurvePoly (ZMod p)
      (Polynomial.map (Int.castRingHom (ZMod p)) H.C.g) d₀))]
    (U : AddSubgroup (H.E.twistCurve d₀).toAffine.Point)
    (H_sub : AddSubgroup ((H.E.twistCurve d₀).toAffine.Point × (H.E.twistCurve d₀).toAffine.Point))
    (hU_le : U.prod U ≤ H_sub)
    (R : (H.E.twistCurve d₀).toAffine.Point × (H.E.twistCurve d₀).toAffine.Point)
    (hcop : Nat.Coprime (Nat.card ((H.E.twistCurve d₀).toAffine.Point ⧸ U)) (p * H.c_ker)) :
    let F := HyperellipticField (ZMod p) (Polynomial.map (Int.castRingHom (ZMod p)) H.C.g) d₀
    let hp₁ := H.good₁ p hp₀ Fact.out
    let hp₂ := H.good₂ p hp₀ Fact.out
    let _ : (H.E.twistCurve d₀).IsElliptic := isElliptic_twist_zmod_of_ne_zero hp₁.elliptic_good hd₀
    |(Nat.card { P : { Q : TauCeti.Place (ZMod p) F // Q.degree = 1 } //
        (evalPlace H.ϕ₁ (ZMod p) d₀ hp₁.xDenK_ne_zero_zmod hp₁.rDenK_ne_zero_zmod
          (H.ϕ₁.twistXRat_ne_C_of_xRat_ne_C hd₀ hp₁.xRat_ne_C_zmod) P - R.1,
         evalPlace H.ϕ₂ (ZMod p) d₀ hp₂.xDenK_ne_zero_zmod hp₂.rDenK_ne_zero_zmod
          (H.ϕ₂.twistXRat_ne_C_of_xRat_ne_C hd₀ hp₂.xRat_ne_C_zmod) P - R.2) ∈ H_sub } : ℝ) -
      (cardDegOnePlaces (ZMod p) F : ℝ) / (H_sub.index : ℝ)| ≤
      (2 * (H.C.genus : ℝ) - 2) * Real.sqrt p := by
  obtain ⟨X, _, _, _, _, hcov, e, he_frob⟩ := lemma_4_2 H hp₀ hd₀ U R hcop
  exact prop_4_3_of_witness H hp₀ hd₀ U H_sub hU_le R hcov e he_frob

private lemma affine_place_discrepancy_bounds
    (H : HypothesesH0ToH2) {p : ℕ} [Fact p.Prime] (hp₀ : H.P₀ ≤ p)
    {d₀ : ZMod p} (hd₀ : d₀ ≠ 0)
    [Fact (Irreducible (twistCurvePoly (ZMod p)
      (Polynomial.map (Int.castRingHom (ZMod p)) H.C.g) d₀))]
    (H_sub : AddSubgroup ((H.E.twistCurve d₀).toAffine.Point × (H.E.twistCurve d₀).toAffine.Point))
    (R : (H.E.twistCurve d₀).toAffine.Point × (H.E.twistCurve d₀).toAffine.Point) :
    let F := HyperellipticField (ZMod p) (Polynomial.map (Int.castRingHom (ZMod p)) H.C.g) d₀
    let gK := Polynomial.map (Int.castRingHom (ZMod p)) H.C.g
    let hp₁ := H.good₁ p hp₀ Fact.out
    let hp₂ := H.good₂ p hp₀ Fact.out
    have _ : (H.E.twistCurve d₀).IsElliptic := isElliptic_twist_zmod_of_ne_zero hp₁.elliptic_good hd₀
    let N := Nat.card { P : { Q : TauCeti.Place (ZMod p) F // Q.degree = 1 } //
      (evalPlace H.ϕ₁ (ZMod p) d₀ hp₁.xDenK_ne_zero_zmod hp₁.rDenK_ne_zero_zmod
        (H.ϕ₁.twistXRat_ne_C_of_xRat_ne_C hd₀ hp₁.xRat_ne_C_zmod) P - R.1,
       evalPlace H.ϕ₂ (ZMod p) d₀ hp₂.xDenK_ne_zero_zmod hp₂.rDenK_ne_zero_zmod
        (H.ϕ₂.twistXRat_ne_C_of_xRat_ne_C hd₀ hp₂.xRat_ne_C_zmod) P - R.2) ∈ H_sub }
    let A := Nat.card { pt : HyperellipticAffinePoint gK d₀ //
      (evalPointZMod H.ϕ₁ hp₁ hd₀ pt - R.1, evalPointZMod H.ϕ₂ hp₂ hd₀ pt - R.2) ∈ H_sub }
    let M := cardDegOnePlaces (ZMod p) F
    let M₀ := Nat.card (HyperellipticAffinePoint gK d₀)
    A ≤ N ∧ N - A ≤ M - M₀ ∧ M₀ ≤ M ∧ M - M₀ ≤ 2 := by
  classical
  intro F gK hp₁ hp₂ _ N A M M₀
  have _ : Fact (Irreducible (twistCurvePoly (ZMod p) gK d₀)) := ‹Fact _›
  have hF_ff : TauCeti.IsFunctionField (ZMod p) F := HyperellipticField.isFunctionField
  let S := { Q : TauCeti.Place (ZMod p) F // Q.degree = 1 }
  have _ : Finite S := (finite_setOf_degree_eq_one (ZMod p) F hF_ff).to_subtype
  let _ : Fintype S := Fintype.ofFinite S
  have _ : Finite (HyperellipticAffinePoint gK d₀) :=
    Finite.of_equiv _ (HyperellipticAffinePoint.equivSqProd gK hd₀).symm
  let _ : Fintype (HyperellipticAffinePoint gK d₀) := Fintype.ofFinite _
  let f_aff : HyperellipticAffinePoint gK d₀ → S :=
    placeOfAffinePoint hp₁.curve_good.two_ne_zero H.C hp₁.curve_good.2.2.2
      hp₁.curve_good.deg_pos_zmod hd₀
  have hf_inj : Function.Injective f_aff := by
    intro pt₁ pt₂ h
    exact placeOfAffinePoint_injective hp₁.curve_good.two_ne_zero H.C hp₁.curve_good.2.2.2
      hp₁.curve_good.deg_pos_zmod hd₀ (congrArg Subtype.val h)
  have hev₁ : ∀ pt, evalPointZMod H.ϕ₁ hp₁ hd₀ pt =
      evalPlace H.ϕ₁ (ZMod p) d₀ hp₁.xDenK_ne_zero_zmod hp₁.rDenK_ne_zero_zmod
        (H.ϕ₁.twistXRat_ne_C_of_xRat_ne_C hd₀ hp₁.xRat_ne_C_zmod) (f_aff pt) := fun pt ↦ by
    rw [evalPointZMod_eq_evalPoint]
    rfl
  have hev₂ : ∀ pt, evalPointZMod H.ϕ₂ hp₂ hd₀ pt =
      evalPlace H.ϕ₂ (ZMod p) d₀ hp₂.xDenK_ne_zero_zmod hp₂.rDenK_ne_zero_zmod
        (H.ϕ₂.twistXRat_ne_C_of_xRat_ne_C hd₀ hp₂.xRat_ne_C_zmod) (f_aff pt) := fun pt ↦ by
    rw [evalPointZMod_eq_evalPoint]
    rfl
  let P_good : S → Prop := fun P ↦
    (evalPlace H.ϕ₁ (ZMod p) d₀ hp₁.xDenK_ne_zero_zmod hp₁.rDenK_ne_zero_zmod
      (H.ϕ₁.twistXRat_ne_C_of_xRat_ne_C hd₀ hp₁.xRat_ne_C_zmod) P - R.1,
     evalPlace H.ϕ₂ (ZMod p) d₀ hp₂.xDenK_ne_zero_zmod hp₂.rDenK_ne_zero_zmod
      (H.ϕ₂.twistXRat_ne_C_of_xRat_ne_C hd₀ hp₂.xRat_ne_C_zmod) P - R.2) ∈ H_sub
  let s_aff : Finset S := Finset.univ.map ⟨f_aff, hf_inj⟩
  have hM_card : M = Finset.univ.card (α := S) := by
    dsimp only [M]
    rw [cardDegOnePlaces_def]
    change Nat.card S = _
    rw [Nat.card_eq_fintype_card, Finset.card_univ]
  have hM₀_card : M₀ = s_aff.card := by
    dsimp only [M₀, s_aff]
    rw [Finset.card_map, Finset.card_univ, Nat.card_eq_fintype_card]
  let s_good : Finset S := Finset.univ.filter P_good
  have hN_card : N = s_good.card := by
    dsimp only [N, s_good, P_good]
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  let P_aff_good : HyperellipticAffinePoint gK d₀ → Prop := fun pt ↦
    (evalPointZMod H.ϕ₁ hp₁ hd₀ pt - R.1, evalPointZMod H.ϕ₂ hp₂ hd₀ pt - R.2) ∈ H_sub
  let s_aff_good : Finset (HyperellipticAffinePoint gK d₀) := Finset.univ.filter P_aff_good
  have hA_sub : A = s_aff_good.card := by
    dsimp only [A, s_aff_good, P_aff_good]
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  have h_inter_eq : s_good ∩ s_aff = s_aff_good.map ⟨f_aff, hf_inj⟩ := by
    ext P
    simp only [Finset.mem_inter, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_map, Function.Embedding.coeFn_mk, s_good, s_aff, s_aff_good]
    constructor
    · rintro ⟨hPg, pt, rfl⟩
      refine ⟨pt, ?_, rfl⟩
      dsimp only [P_aff_good]
      dsimp only [P_good] at hPg
      rw [hev₁ pt, hev₂ pt]
      exact hPg
    · rintro ⟨pt, hPa, rfl⟩
      refine ⟨?_, pt, rfl⟩
      dsimp only [P_good]
      dsimp only [P_aff_good] at hPa
      rw [← hev₁ pt, ← hev₂ pt]
      exact hPa
  have hA_card : A = (s_good ∩ s_aff).card := by
    rw [hA_sub, h_inter_eq, Finset.card_map]
  have hAN : A ≤ N := by
    rw [hA_card, hN_card]
    exact Finset.card_le_card Finset.inter_subset_left
  have hsdiff : s_good \ s_aff ⊆ Finset.univ \ s_aff :=
    Finset.sdiff_subset_sdiff (Finset.subset_univ _) le_rfl
  have hN_sub_A : N - A ≤ M - M₀ := by
    rw [hN_card, hA_card, hM_card, hM₀_card]
    have hsplit := Finset.card_inter_add_card_sdiff s_good s_aff
    have hle1 : (s_good \ s_aff).card ≤ (Finset.univ \ s_aff).card := Finset.card_le_card hsdiff
    have hle2 : (Finset.univ \ s_aff).card = Finset.univ.card (α := S) - s_aff.card :=
      Finset.card_sdiff_of_subset (Finset.subset_univ _)
    omega
  -- Now bound M - M₀ ≤ 2 via cardDegOnePlaces_sq_eq_odd / cardDegOnePlaces_sq_eq_even
  let f : Polynomial (ZMod p) := Polynomial.C d₀ * gK
  have hf_sq : Squarefree f := by
    have hgK_sq : Squarefree gK := hp₁.curve_good.2.2.2
    intro x hx
    have hmul : Polynomial.C d₀⁻¹ * f = gK := by
      dsimp only [f]
      rw [← mul_assoc, ← Polynomial.C_mul, inv_mul_cancel₀ hd₀, map_one, one_mul]
    exact hgK_sq x (hmul ▸ dvd_mul_of_dvd_right hx _)
  have hf_deg : f.natDegree = gK.natDegree := Polynomial.natDegree_C_mul hd₀
  have hf_pos : 0 < f.natDegree := hf_deg ▸ hp₁.curve_good.deg_pos_zmod
  have hgenW_top : (RatFunc (ZMod p))⟮HyperellipticField.genW (ZMod p) gK d₀⟯ = ⊤ :=
    HyperellipticField.adjoin_genW_eq_top
  have hgenW_sq : (HyperellipticField.genW (ZMod p) gK d₀) ^ 2 =
      algebraMap (RatFunc (ZMod p)) F (algebraMap (Polynomial (ZMod p)) (RatFunc (ZMod p)) f) :=
    HyperellipticField.genW_sq_eq_C_mul
  have hM₀_eq_sq : M₀ = Nat.card { q : ZMod p × ZMod p // q.2 ^ 2 = Polynomial.eval q.1 f } := by
    refine Nat.card_congr ?_
    refine (HyperellipticAffinePoint.equivSqProd gK hd₀).trans ?_
    exact
      { toFun := fun ⟨q, hq⟩ ↦ ⟨q, by
          dsimp only [f]
          rw [Polynomial.eval_mul, Polynomial.eval_C]
          exact hq⟩
        invFun := fun ⟨q, hq⟩ ↦ ⟨q, by
          dsimp only [f] at hq
          rw [Polynomial.eval_mul, Polynomial.eval_C] at hq
          exact hq⟩
        left_inv := fun ⟨_, _⟩ ↦ rfl
        right_inv := fun ⟨_, _⟩ ↦ rfl }
  have hM_bounds : M₀ ≤ M ∧ M - M₀ ≤ 2 := by
    rcases Nat.even_or_odd f.natDegree with hev | hodd
    · have hsq := cardDegOnePlaces_sq_eq_even hp₁.curve_good.two_ne_zero hf_sq hf_pos hev
        hgenW_top hgenW_sq
      have hle2 := card_sq_eq_le_two f.leadingCoeff
      dsimp only [M]
      rw [hsq, ← hM₀_eq_sq]
      omega
    · have hsq := cardDegOnePlaces_sq_eq_odd hp₁.curve_good.two_ne_zero hf_sq hf_pos hodd
        hgenW_top hgenW_sq
      dsimp only [M]
      rw [hsq, ← hM₀_eq_sq]
      omega
  exact ⟨hAN, hN_sub_A, hM_bounds.1, hM_bounds.2⟩

private lemma prop_4_3_affine_of_bounds
    (H : HypothesesH0ToH2) {p : ℕ} [Fact p.Prime] (hp₀ : H.P₀ ≤ p)
    {d₀ : ZMod p} (hd₀ : d₀ ≠ 0)
    [Fact (Irreducible (twistCurvePoly (ZMod p)
      (Polynomial.map (Int.castRingHom (ZMod p)) H.C.g) d₀))]
    (H_sub : AddSubgroup ((H.E.twistCurve d₀).toAffine.Point × (H.E.twistCurve d₀).toAffine.Point))
    (R : (H.E.twistCurve d₀).toAffine.Point × (H.E.twistCurve d₀).toAffine.Point)
    (hprop : let F := HyperellipticField (ZMod p) (Polynomial.map (Int.castRingHom (ZMod p)) H.C.g) d₀
      let hp₁ := H.good₁ p hp₀ Fact.out
      let hp₂ := H.good₂ p hp₀ Fact.out
      have _ : (H.E.twistCurve d₀).IsElliptic := isElliptic_twist_zmod_of_ne_zero hp₁.elliptic_good hd₀
      |(Nat.card { P : { Q : TauCeti.Place (ZMod p) F // Q.degree = 1 } //
          (evalPlace H.ϕ₁ (ZMod p) d₀ hp₁.xDenK_ne_zero_zmod hp₁.rDenK_ne_zero_zmod
            (H.ϕ₁.twistXRat_ne_C_of_xRat_ne_C hd₀ hp₁.xRat_ne_C_zmod) P - R.1,
           evalPlace H.ϕ₂ (ZMod p) d₀ hp₂.xDenK_ne_zero_zmod hp₂.rDenK_ne_zero_zmod
            (H.ϕ₂.twistXRat_ne_C_of_xRat_ne_C hd₀ hp₂.xRat_ne_C_zmod) P - R.2) ∈ H_sub } : ℝ) -
        (cardDegOnePlaces (ZMod p) F : ℝ) / (H_sub.index : ℝ)| ≤
        (2 * (H.C.genus : ℝ) - 2) * Real.sqrt p) :
    let gK := Polynomial.map (Int.castRingHom (ZMod p)) H.C.g
    let hp₁ := H.good₁ p hp₀ Fact.out
    let hp₂ := H.good₂ p hp₀ Fact.out
    |(Nat.card { pt : HyperellipticAffinePoint gK d₀ //
        (evalPointZMod H.ϕ₁ hp₁ hd₀ pt - R.1, evalPointZMod H.ϕ₂ hp₂ hd₀ pt - R.2) ∈ H_sub } : ℝ) -
      (Nat.card (HyperellipticAffinePoint gK d₀) : ℝ) / (H_sub.index : ℝ)| ≤
      (2 * (H.C.genus : ℝ) - 2) * Real.sqrt p + 2 := by
  intro gK hp₁ hp₂
  obtain ⟨hAN, hN_sub_A, hM₀M, hM_sub_M₀⟩ := affine_place_discrepancy_bounds H hp₀ hd₀ H_sub R
  have _ : (H.E.twistCurve d₀).IsElliptic := isElliptic_twist_zmod_of_ne_zero hp₁.elliptic_good hd₀
  have hW_ff : TauCeti.IsFunctionField (ZMod p) (H.E.twistCurve d₀).toAffine.FunctionField :=
    (H.E.twistCurve d₀).toAffine.isFunctionField
  have _ : Finite { P : TauCeti.Place (ZMod p) (H.E.twistCurve d₀).toAffine.FunctionField //
      P.degree = 1 } :=
    (finite_setOf_degree_eq_one (ZMod p) _ hW_ff).to_subtype
  have hfin_W : Finite (H.E.twistCurve d₀).toAffine.Point :=
    Finite.of_equiv _ ((H.E.twistCurve d₀).toAffine.pointEquivDegreeOnePlace).symm
  have hidx_pos : 0 < H_sub.index := H_sub.index_ne_zero_of_finite.bot_lt
  have hk_ge_one : (1 : ℝ) ≤ (H_sub.index : ℝ) := by exact_mod_cast hidx_pos
  have hk_pos : (0 : ℝ) < (H_sub.index : ℝ) := lt_of_lt_of_le zero_lt_one hk_ge_one
  set N := Nat.card { P : { Q : TauCeti.Place (ZMod p)
      (HyperellipticField (ZMod p) gK d₀) // Q.degree = 1 } //
    (evalPlace H.ϕ₁ (ZMod p) d₀ hp₁.xDenK_ne_zero_zmod hp₁.rDenK_ne_zero_zmod
      (H.ϕ₁.twistXRat_ne_C_of_xRat_ne_C hd₀ hp₁.xRat_ne_C_zmod) P - R.1,
     evalPlace H.ϕ₂ (ZMod p) d₀ hp₂.xDenK_ne_zero_zmod hp₂.rDenK_ne_zero_zmod
      (H.ϕ₂.twistXRat_ne_C_of_xRat_ne_C hd₀ hp₂.xRat_ne_C_zmod) P - R.2) ∈ H_sub }
  set A := Nat.card { pt : HyperellipticAffinePoint gK d₀ //
    (evalPointZMod H.ϕ₁ hp₁ hd₀ pt - R.1, evalPointZMod H.ϕ₂ hp₂ hd₀ pt - R.2) ∈ H_sub }
  set M := cardDegOnePlaces (ZMod p) (HyperellipticField (ZMod p) gK d₀)
  set M₀ := Nat.card (HyperellipticAffinePoint gK d₀)
  have hdiff_split : (A : ℝ) - (M₀ : ℝ) / (H_sub.index : ℝ) =
      ((N : ℝ) - (M : ℝ) / (H_sub.index : ℝ)) +
        (((M : ℝ) - (M₀ : ℝ)) / (H_sub.index : ℝ) - ((N : ℝ) - (A : ℝ))) := by
    ring
  have h_u_bounds : 0 ≤ ((M : ℝ) - (M₀ : ℝ)) / (H_sub.index : ℝ) ∧
      ((M : ℝ) - (M₀ : ℝ)) / (H_sub.index : ℝ) ≤ 2 := by
    have hMM₀_nonneg : (0 : ℝ) ≤ (M : ℝ) - (M₀ : ℝ) := by
      have : (M₀ : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM₀M
      linarith
    have hMM₀_le : (M : ℝ) - (M₀ : ℝ) ≤ 2 := by
      have : M ≤ M₀ + 2 := by omega
      have : (M : ℝ) ≤ (M₀ : ℝ) + 2 := by exact_mod_cast this
      linarith
    refine ⟨div_nonneg hMM₀_nonneg hk_pos.le, ?_⟩
    rw [div_le_iff₀ hk_pos]
    nlinarith
  have h_v_bounds : 0 ≤ (N : ℝ) - (A : ℝ) ∧ (N : ℝ) - (A : ℝ) ≤ 2 := by
    have hAN_real : (A : ℝ) ≤ (N : ℝ) := by exact_mod_cast hAN
    have hle : N ≤ A + 2 := by omega
    have hle_real : (N : ℝ) ≤ (A : ℝ) + 2 := by exact_mod_cast hle
    exact ⟨by linarith, by linarith⟩
  have herr : |((M : ℝ) - (M₀ : ℝ)) / (H_sub.index : ℝ) - ((N : ℝ) - (A : ℝ))| ≤ 2 :=
    abs_le.mpr ⟨by linarith [h_u_bounds.1, h_v_bounds.2], by linarith [h_u_bounds.2, h_v_bounds.1]⟩
  calc |(A : ℝ) - (M₀ : ℝ) / (H_sub.index : ℝ)|
      = |((N : ℝ) - (M : ℝ) / (H_sub.index : ℝ)) +
          (((M : ℝ) - (M₀ : ℝ)) / (H_sub.index : ℝ) - ((N : ℝ) - (A : ℝ)))| := by rw [hdiff_split]
    _ ≤ |(N : ℝ) - (M : ℝ) / (H_sub.index : ℝ)| +
          |((M : ℝ) - (M₀ : ℝ)) / (H_sub.index : ℝ) - ((N : ℝ) - (A : ℝ))| := abs_add_le _ _
    _ ≤ (2 * (H.C.genus : ℝ) - 2) * Real.sqrt p + 2 := add_le_add hprop herr

/-- Proposition 4.3 (`HyperellipticAffinePoint` form, `p`-disjoint variant). -/
theorem prop_4_3_affine_of_p_disjoint
    (H : HypothesesH0ToH2) {p : ℕ} [Fact p.Prime] (hp₀ : H.P₀ ≤ p)
    {d₀ : ZMod p} (hd₀ : d₀ ≠ 0)
    [Fact (Irreducible (twistCurvePoly (ZMod p)
      (Polynomial.map (Int.castRingHom (ZMod p)) H.C.g) d₀))]
    (U : AddSubgroup (H.E.twistCurve d₀).toAffine.Point)
    (H_sub : AddSubgroup ((H.E.twistCurve d₀).toAffine.Point × (H.E.twistCurve d₀).toAffine.Point))
    (hU_le : U.prod U ≤ H_sub)
    (R : (H.E.twistCurve d₀).toAffine.Point × (H.E.twistCurve d₀).toAffine.Point)
    (hcop : Nat.Coprime (Nat.card ((H.E.twistCurve d₀).toAffine.Point ⧸ U)) H.c_ker)
    (hp_disj : QuotientPDisjointAt H p hp₀ hd₀ U R) :
    let gK := Polynomial.map (Int.castRingHom (ZMod p)) H.C.g
    let hp₁ := H.good₁ p hp₀ Fact.out
    let hp₂ := H.good₂ p hp₀ Fact.out
    |(Nat.card { pt : HyperellipticAffinePoint gK d₀ //
        (evalPointZMod H.ϕ₁ hp₁ hd₀ pt - R.1, evalPointZMod H.ϕ₂ hp₂ hd₀ pt - R.2) ∈ H_sub } : ℝ) -
      (Nat.card (HyperellipticAffinePoint gK d₀) : ℝ) / (H_sub.index : ℝ)| ≤
      (2 * (H.C.genus : ℝ) - 2) * Real.sqrt p + 2 :=
  prop_4_3_affine_of_bounds H hp₀ hd₀ H_sub R
    (prop_4_3_of_p_disjoint H hp₀ hd₀ U H_sub hU_le R hcop hp_disj)

/-- Proposition 4.3 (`HyperellipticAffinePoint` form): explicit affine-point discrepancy bound
`|#{pt ∈ C_{d₀}^aff(𝔽_p) : Φ(pt) ∈ R + H_sub} - #C_{d₀}^aff(𝔽_p) / [E_{d₀}(𝔽_p)² : H_sub]| ≤ (2 g_C - 2) √p + 2`. -/
theorem prop_4_3_affine
    (H : HypothesesH0ToH2) {p : ℕ} [Fact p.Prime] (hp₀ : H.P₀ ≤ p)
    {d₀ : ZMod p} (hd₀ : d₀ ≠ 0)
    [Fact (Irreducible (twistCurvePoly (ZMod p)
      (Polynomial.map (Int.castRingHom (ZMod p)) H.C.g) d₀))]
    (U : AddSubgroup (H.E.twistCurve d₀).toAffine.Point)
    (H_sub : AddSubgroup ((H.E.twistCurve d₀).toAffine.Point × (H.E.twistCurve d₀).toAffine.Point))
    (hU_le : U.prod U ≤ H_sub)
    (R : (H.E.twistCurve d₀).toAffine.Point × (H.E.twistCurve d₀).toAffine.Point)
    (hcop : Nat.Coprime (Nat.card ((H.E.twistCurve d₀).toAffine.Point ⧸ U)) (p * H.c_ker)) :
    let gK := Polynomial.map (Int.castRingHom (ZMod p)) H.C.g
    let hp₁ := H.good₁ p hp₀ Fact.out
    let hp₂ := H.good₂ p hp₀ Fact.out
    |(Nat.card { pt : HyperellipticAffinePoint gK d₀ //
        (evalPointZMod H.ϕ₁ hp₁ hd₀ pt - R.1, evalPointZMod H.ϕ₂ hp₂ hd₀ pt - R.2) ∈ H_sub } : ℝ) -
      (Nat.card (HyperellipticAffinePoint gK d₀) : ℝ) / (H_sub.index : ℝ)| ≤
      (2 * (H.C.genus : ℝ) - 2) * Real.sqrt p + 2 :=
  prop_4_3_affine_of_bounds H hp₀ hd₀ H_sub R
    (prop_4_3 H hp₀ hd₀ U H_sub hU_le R hcop)

end Section4243Standard

section Section4243H3

/-- Lemma 4.2 (under `(H3)`): requires only `Nat.Coprime (Nat.card (E_{d₀}(𝔽_p) ⧸ U)) p`. -/
theorem lemma_4_2_h3
    (H : HypothesesH0ToH2) (h3 : HypothesisH3 H) {p : ℕ} [Fact p.Prime] (hp₀ : H.P₀ ≤ p)
    {d₀ : ZMod p} (hd₀ : d₀ ≠ 0)
    [Fact (Irreducible (twistCurvePoly (ZMod p)
      (Polynomial.map (Int.castRingHom (ZMod p)) H.C.g) d₀))]
    (U : AddSubgroup (H.E.twistCurve d₀).toAffine.Point)
    (R : (H.E.twistCurve d₀).toAffine.Point × (H.E.twistCurve d₀).toAffine.Point)
    (hcop : Nat.Coprime (Nat.card ((H.E.twistCurve d₀).toAffine.Point ⧸ U)) p) :
    let F := HyperellipticField (ZMod p) (Polynomial.map (Int.castRingHom (ZMod p)) H.C.g) d₀
    let W := (H.E.twistCurve d₀).toAffine
    let hp₁ := H.good₁ p hp₀ Fact.out
    let hp₂ := H.good₂ p hp₀ Fact.out
    let _ : (H.E.twistCurve d₀).IsElliptic := isElliptic_twist_zmod_of_ne_zero hp₁.elliptic_good hd₀
    ∃ (X : Type) (_ : Field X) (_ : Algebra (ZMod p) X) (_ : Algebra F X)
      (_ : IsScalarTower (ZMod p) F X) (hcov : IsUnramifiedAbelianCover (ZMod p) F X)
      (e : Gal(X/F) ≃* Multiplicative ((W.Point ⧸ U) × (W.Point ⧸ U))),
      ∀ P : { Q : TauCeti.Place (ZMod p) F // Q.degree = 1 },
        e (hcov.placeFrob P.1) =
          Multiplicative.ofAdd
            (QuotientAddGroup.mk
              (evalPlace H.ϕ₁ (ZMod p) d₀ hp₁.xDenK_ne_zero_zmod hp₁.rDenK_ne_zero_zmod
                (H.ϕ₁.twistXRat_ne_C_of_xRat_ne_C hd₀ hp₁.xRat_ne_C_zmod) P - R.1),
             QuotientAddGroup.mk
              (evalPlace H.ϕ₂ (ZMod p) d₀ hp₂.xDenK_ne_zero_zmod hp₂.rDenK_ne_zero_zmod
                (H.ϕ₂.twistXRat_ne_C_of_xRat_ne_C hd₀ hp₂.xRat_ne_C_zmod) P - R.2)) := by
  have hcop' : Nat.Coprime (Nat.card ((H.E.twistCurve d₀).toAffine.Point ⧸ U)) (p * H.c_ker) := by
    rw [h3, mul_one]; exact hcop
  exact lemma_4_2 H hp₀ hd₀ U R hcop'

/-- Proposition 4.3 (under `(H3)`): requires only `Nat.Coprime (Nat.card (E_{d₀}(𝔽_p) ⧸ U)) p`. -/
theorem prop_4_3_h3
    (H : HypothesesH0ToH2) (h3 : HypothesisH3 H) {p : ℕ} [Fact p.Prime] (hp₀ : H.P₀ ≤ p)
    {d₀ : ZMod p} (hd₀ : d₀ ≠ 0)
    [Fact (Irreducible (twistCurvePoly (ZMod p)
      (Polynomial.map (Int.castRingHom (ZMod p)) H.C.g) d₀))]
    (U : AddSubgroup (H.E.twistCurve d₀).toAffine.Point)
    (H_sub : AddSubgroup ((H.E.twistCurve d₀).toAffine.Point × (H.E.twistCurve d₀).toAffine.Point))
    (hU_le : U.prod U ≤ H_sub)
    (R : (H.E.twistCurve d₀).toAffine.Point × (H.E.twistCurve d₀).toAffine.Point)
    (hcop : Nat.Coprime (Nat.card ((H.E.twistCurve d₀).toAffine.Point ⧸ U)) p) :
    let F := HyperellipticField (ZMod p) (Polynomial.map (Int.castRingHom (ZMod p)) H.C.g) d₀
    let hp₁ := H.good₁ p hp₀ Fact.out
    let hp₂ := H.good₂ p hp₀ Fact.out
    let _ : (H.E.twistCurve d₀).IsElliptic := isElliptic_twist_zmod_of_ne_zero hp₁.elliptic_good hd₀
    |(Nat.card { P : { Q : TauCeti.Place (ZMod p) F // Q.degree = 1 } //
        (evalPlace H.ϕ₁ (ZMod p) d₀ hp₁.xDenK_ne_zero_zmod hp₁.rDenK_ne_zero_zmod
          (H.ϕ₁.twistXRat_ne_C_of_xRat_ne_C hd₀ hp₁.xRat_ne_C_zmod) P - R.1,
         evalPlace H.ϕ₂ (ZMod p) d₀ hp₂.xDenK_ne_zero_zmod hp₂.rDenK_ne_zero_zmod
          (H.ϕ₂.twistXRat_ne_C_of_xRat_ne_C hd₀ hp₂.xRat_ne_C_zmod) P - R.2) ∈ H_sub } : ℝ) -
      (cardDegOnePlaces (ZMod p) F : ℝ) / (H_sub.index : ℝ)| ≤
      (2 * (H.C.genus : ℝ) - 2) * Real.sqrt p := by
  have hcop' : Nat.Coprime (Nat.card ((H.E.twistCurve d₀).toAffine.Point ⧸ U)) (p * H.c_ker) := by
    rw [h3, mul_one]; exact hcop
  exact prop_4_3 H hp₀ hd₀ U H_sub hU_le R hcop'

/-- Proposition 4.3 (`HyperellipticAffinePoint` form, under `(H3)`): requires only
`Nat.Coprime (Nat.card (E_{d₀}(𝔽_p) ⧸ U)) p`. -/
theorem prop_4_3_affine_h3
    (H : HypothesesH0ToH2) (h3 : HypothesisH3 H) {p : ℕ} [Fact p.Prime] (hp₀ : H.P₀ ≤ p)
    {d₀ : ZMod p} (hd₀ : d₀ ≠ 0)
    [Fact (Irreducible (twistCurvePoly (ZMod p)
      (Polynomial.map (Int.castRingHom (ZMod p)) H.C.g) d₀))]
    (U : AddSubgroup (H.E.twistCurve d₀).toAffine.Point)
    (H_sub : AddSubgroup ((H.E.twistCurve d₀).toAffine.Point × (H.E.twistCurve d₀).toAffine.Point))
    (hU_le : U.prod U ≤ H_sub)
    (R : (H.E.twistCurve d₀).toAffine.Point × (H.E.twistCurve d₀).toAffine.Point)
    (hcop : Nat.Coprime (Nat.card ((H.E.twistCurve d₀).toAffine.Point ⧸ U)) p) :
    let gK := Polynomial.map (Int.castRingHom (ZMod p)) H.C.g
    let hp₁ := H.good₁ p hp₀ Fact.out
    let hp₂ := H.good₂ p hp₀ Fact.out
    |(Nat.card { pt : HyperellipticAffinePoint gK d₀ //
        (evalPointZMod H.ϕ₁ hp₁ hd₀ pt - R.1, evalPointZMod H.ϕ₂ hp₂ hd₀ pt - R.2) ∈ H_sub } : ℝ) -
      (Nat.card (HyperellipticAffinePoint gK d₀) : ℝ) / (H_sub.index : ℝ)| ≤
      (2 * (H.C.genus : ℝ) - 2) * Real.sqrt p + 2 :=
  prop_4_3_affine_of_bounds H hp₀ hd₀ H_sub R
    (prop_4_3_h3 H h3 hp₀ hd₀ U H_sub hU_le R hcop)

end Section4243H3

end Section4243

end Kummer

end
