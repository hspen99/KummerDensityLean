/-
Copyright (c) 2026 Kummer Formalisation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Kummer.Serre.LocalInertia
public import Kummer.Serre.TateInertia

import Mathlib.Algebra.Polynomial.Div
import Mathlib.FieldTheory.Galois.Abelian
import Mathlib.NumberTheory.Cyclotomic.PrimitiveRoots
import TauCeti.AlgebraicGeometry.EllipticCurve.HasseBound
import TauCeti.AlgebraicGeometry.EllipticCurve.MinimalModel.PotentialGoodReduction
import TauCeti.AlgebraicGeometry.EllipticCurve.TateModule.Galois
import TauCeti.AlgebraicGeometry.EllipticCurve.TateModule.PotentialGoodReduction
import TauCeti.NumberTheory.ClassFieldTheory.ClassFields.KroneckerWeber
import TauCeti.NumberTheory.ClassFieldTheory.Global.AdmissibleModulus.Ramification
import TauCeti.NumberTheory.LocalField.Padic
import TauCeti.NumberTheory.NumberField.Frobenius
import TauCeti.NumberTheory.NumberField.Frobenius.DecompositionGroup
import TauCeti.NumberTheory.NumberField.Frobenius.FixedField.Inertia
import TauCeti.NumberTheory.NumberField.Ideal.IntegersRat
import TauCeti.RingTheory.IsGaloisGroup.IntegralClosure

/-!
# Borel exclusion and non-integral `j`-invariant mod-`ℓ` surjectivity

Proves the global Borel exclusion theorem (`borel_bound_of_ellipticModel`) and Dedekind/Serre's
mod-`ℓ` surjectivity theorem for elliptic curves over `ℚ` with non-integral `j`-invariant
(`serre_nonIntegral_j_surjective`):
* At good primes `q ≠ ℓ`, `I_q` acts trivially on `E[ℓ]`.
* At bad primes `q` with `q ∤ j(E).den` (`E` has potential good reduction at `q`), `I_q` acts
  through a bounded finite quotient whose exponent `m_q` is independent of `ℓ`.
* At multiplicative primes `q ∣ j(E).den` (`TateInertia.lean`), elements of `I_q` act
  quadratically unipotently `(g - ε I)² = 0` with `ε² = 1`, so Borel diagonal characters have
  order dividing `2`.
* At `ℓ` itself (when `E` has good reduction at `ℓ`), one of the two Borel characters is trivial
  on `I_ℓ` (`ordinary_inertia_upper_triangular`). Raising it to the bad-prime exponent `M_bad` gives
  an everywhere-unramified abelian character of `Gal(ℚ(E[ℓ])/ℚ)`, hence trivial by
  Kronecker–Weber + class field theory (`nonempty_algHom_cyclotomicField_iff _ 1`).
* Testing at a single fixed good prime `p₀` (`a_{p₀}² < 4 p₀`) rules out all sufficiently large `ℓ`.
-/

public section

noncomputable section

namespace Kummer.Serre

open WeierstrassCurve ValuativeRel IsLocalRing IsDedekindDomain TauCeti
open scoped Classical Pointwise NumberField

/-- Transfer triviality of inertia action on `W[ℓ]` from `ℚ_[q]` to `ℚ` for any modulus `M`. -/
theorem transfer_localGalRepGL_eq_one (W : WeierstrassCurve ℚ)
    {q M : ℕ} [Fact q.Prime]
    (ι : AlgebraicClosure ℚ →ₐ[ℚ] AlgebraicClosure ℚ_[q])
    (b : Module.Basis (Fin 2) (ZMod M)
      (AddSubgroup.torsionBy (W ⁄ (AlgebraicClosure ℚ)).toAffine.Point (M : ℤ)))
    (σ : Field.absoluteGaloisGroup ℚ_[q])
    (hfix : ∀ P : ((W.baseChange ℚ_[q]) ⁄ (AlgebraicClosure ℚ_[q])).toAffine.Point,
      (M : ℤ) • P = 0 →
      Affine.Point.map (σ : AlgebraicClosure ℚ_[q] ≃ₐ[ℚ_[q]] AlgebraicClosure ℚ_[q]).toAlgHom P = P) :
    localGalRepGL W M b ι σ = 1 := by
  let W_q := W.baseChange ℚ_[q]
  have hbc : W ⁄ (AlgebraicClosure ℚ_[q]) = W_q ⁄ (AlgebraicClosure ℚ_[q]) := by
    ext <;> simp [W_q, WeierstrassCurve.baseChange, WeierstrassCurve.map]
  apply Units.ext
  rw [localGalRepGL_apply, coe_galRepGL, Units.val_one, ← LinearMap.toMatrix_id (v₁ := b)]
  congr 1; ext P
  have hP_q : (M : ℤ) • pointCastEquiv hbc (Affine.Point.map ι P.1) = 0 := by
    rw [← map_zsmul (pointCastEquiv hbc), ← map_zsmul (Affine.Point.map ι),
      show (M : ℤ) • P.1 = 0 from P.2, map_zero, map_zero]
  have hfixP := hfix _ hP_q
  apply Affine.Point.map_injective ι; apply (pointCastEquiv hbc).injective
  let σe : AlgebraicClosure ℚ_[q] ≃ₐ[ℚ_[q]] AlgebraicClosure ℚ_[q] := σ
  rcases hP1 : P.1 with _ | ⟨x, y, hns⟩
  · have hP0 : P = 0 := Subtype.ext (hP1.trans Affine.Point.zero_def.symm)
    simp [hP0, ← Affine.Point.zero_def]
  · have hfixP' : Affine.Point.map σe.toAlgHom
        (pointCastEquiv hbc (Affine.Point.map ι (.some x y hns))) =
        pointCastEquiv hbc (Affine.Point.map ι (.some x y hns)) := by simpa [σe, hP1] using hfixP
    have hcomm : pointCastEquiv hbc
        (Affine.Point.map ι ((torsionLinearEquivOfAlgEquiv W M (restrictAlgEquivFromLocal ι σ) P).1)) =
        Affine.Point.map σe.toAlgHom (pointCastEquiv hbc (Affine.Point.map ι (.some x y hns))) := by
      simp only [coe_torsionLinearEquivOfAlgEquiv_apply, hP1, Affine.Point.map_some,
        pointCastEquiv_some, σe, Affine.Point.some.injEq]
      exact ⟨restrictAlgEquivFromLocal_apply ι σ x, restrictAlgEquivFromLocal_apply ι σ y⟩
    exact hcomm.trans (hfixP'.trans (by rw [← hP1]))

/-! ### Local inertia action at good and potential-good primes -/

private lemma residueField_padic_natCast_ne_zero {q M : ℕ} [hq : Fact q.Prime]
    (hqM : ¬ q ∣ M) : (M : 𝓀[ℚ_[q]]) ≠ 0 := by
  have : CharP 𝓀[ℚ_[q]] q := charP_residueField_of_valuativeExtension ℚ_[q]
  rwa [ne_eq, CharP.cast_eq_zero_iff 𝓀[ℚ_[q]] q]

private lemma exists_inertia_exp_of_potentialGood (W : WeierstrassCurve ℚ) [W.IsElliptic]
    (q : ℕ) [hq : Fact q.Prime] (hndvd : ¬ q ∣ W.j.den) :
    ∃ m : ℕ, 0 < m ∧
      ∀ (ℓ : ℕ) [Fact ℓ.Prime], q ≠ ℓ →
        ∀ (ι : AlgebraicClosure ℚ →ₐ[ℚ] AlgebraicClosure ℚ_[q])
          (b : Module.Basis (Fin 2) (ZMod ℓ)
            (AddSubgroup.torsionBy (W ⁄ (AlgebraicClosure ℚ)).toAffine.Point (ℓ : ℤ)))
          (σ : Field.absoluteGaloisGroup ℚ_[q]), σ ∈ TauCeti.inertiaSubgroup ℚ_[q] →
          (localGalRepGL W ℓ b ι σ) ^ m = 1 := by
  let W_q := W.baseChange ℚ_[q]
  have hj_int : IsLocalization.IsInteger 𝒪[ℚ_[q]] W_q.j := by
    refine ⟨⟨W_q.j, ?_⟩, rfl⟩
    rw [show W_q.j = (W.j : ℚ_[q]) by simp [W_q, WeierstrassCurve.baseChange, eq_ratCast],
      Valuation.mem_integer_iff]
    have hden_one : ‖(W.j.den : ℚ_[q])‖ = 1 := by
      have hne : ¬ (q : ℤ) ∣ (W.j.den : ℤ) := fun h ↦ hndvd (Int.natCast_dvd.mp h)
      simpa [PadicInt.norm_def] using le_antisymm (PadicInt.norm_le_one ((W.j.den : ℤ) : ℤ_[q]))
        (not_lt.mp fun h ↦ hne ((PadicInt.norm_int_lt_one_iff_dvd _).mp h))
    have hnorm_le : ‖(W.j : ℚ_[q])‖ ≤ 1 := by
      rw [Rat.cast_def, norm_div, hden_one, div_one]
      simpa using Padic.norm_int_le_one (p := q) W.j.num
    simpa using (_root_.Padic.valuation_le_valuation_iff_norm_le (p := q)
      (x := (W.j : ℚ_[q])) (y := 1)).mpr (by simpa using hnorm_le)
  obtain ⟨M, _, hM⟩ := (WeierstrassCurve.hasPotentialGoodReduction_of_isInteger_j 𝒪[ℚ_[q]]
    hj_int).exists_tateModuleGaloisRepresentation_eq_one
  let N := IntermediateField.normalClosure ℚ_[q] M (AlgebraicClosure ℚ_[q])
  have : FiniteDimensional ℚ_[q] N := inferInstance
  let m := Nat.card (N ≃ₐ[ℚ_[q]] N)
  refine ⟨m, Nat.card_pos, fun ℓ hℓ hqℓ ι b σ hσ ↦ ?_⟩
  let σe : AlgebraicClosure ℚ_[q] ≃ₐ[ℚ_[q]] AlgebraicClosure ℚ_[q] := σ
  let σm := σe ^ m
  have hσm_fixN : σm ∈ N.fixingSubgroup := (IntermediateField.mem_fixingSubgroup_iff N _).mpr fun x hx ↦ by
    let _ : Fintype (N ≃ₐ[ℚ_[q]] N) := Fintype.ofFinite _
    have hpow : (AlgEquiv.restrictNormalHom N) σm = 1 := by
      rw [show σm = σe ^ m from rfl, map_pow,
        show m = Fintype.card (N ≃ₐ[ℚ_[q]] N) from Nat.card_eq_fintype_card, pow_card_eq_one]
    simpa [AlgEquiv.one_apply] using (AlgEquiv.restrictNormal_commutes σm N ⟨x, hx⟩).symm.trans
      (congrArg (fun τ : N ≃ₐ[ℚ_[q]] N ↦ (τ ⟨x, hx⟩ : AlgebraicClosure ℚ_[q])) hpow)
  have hσm_fixM : σm ∈ M.fixingSubgroup :=
    IntermediateField.fixingSubgroup_antitone (IntermediateField.le_normalClosure M) hσm_fixN
  have hℓ_res : (ℓ : 𝓀[ℚ_[q]]) ≠ 0 := residueField_padic_natCast_ne_zero
    fun hdvd ↦ hqℓ ((Nat.prime_dvd_prime_iff_eq hq.out hℓ.out).mp hdvd)
  have hfix_pow := (WeierstrassCurve.tateModuleGaloisRepresentation_eq_one_iff
    (by simp [hℓ.out.ne_zero] : (ℓ : AlgebraicClosure ℚ_[q]) ≠ 0)).1
    (hM ℓ hℓ_res (σ ^ m) (Subgroup.pow_mem _ hσ m) hσm_fixM) 1
  rw [← map_pow (localGalRepGL W ℓ b ι) σ m]
  exact transfer_localGalRepGL_eq_one W ι b (σ ^ m) fun P hP ↦
    hfix_pow P (by rwa [pow_one, ← natCast_zsmul])

private lemma subgroup_union_eq_univ_imp {G : Type*} [Group G] (H₁ H₂ : Subgroup G)
    (huniv : ∀ x : G, x ∈ H₁ ∨ x ∈ H₂) :
    H₁ = ⊤ ∨ H₂ = ⊤ := by
  by_contra hnot; push Not at hnot
  obtain ⟨a, ha1⟩ : ∃ a, a ∉ H₁ := by by_contra h; push Not at h; exact hnot.1 (by ext x; simp [h x])
  obtain ⟨b, hb2⟩ : ∃ b, b ∉ H₂ := by by_contra h; push Not at h; exact hnot.2 (by ext x; simp [h x])
  rcases huniv (a * b) with hab1 | hab2
  · exact ha1 (by simpa using H₁.mul_mem hab1 (H₁.inv_mem ((huniv b).resolve_right hb2)))
  · exact hb2 (by simpa using H₂.mul_mem (H₂.inv_mem ((huniv a).resolve_left ha1)) hab2)

/-! ### Global class field theory: everywhere-unramified abelian quotients over `ℚ` -/

private lemma hom_eq_one_of_forall_inertia_le_ker
    (L : IntermediateField ℚ (AlgebraicClosure ℚ)) [FiniteDimensional ℚ L] [IsGalois ℚ L]
    {A : Type*} [CommGroup A] (ψ : (L ≃ₐ[ℚ] L) →* A)
    (hunram : ∀ Q : HeightOneSpectrum (𝓞 L), Q.asIdeal.inertia (L ≃ₐ[ℚ] L) ≤ ψ.ker) :
    ∀ τ : L ≃ₐ[ℚ] L, ψ τ = 1 := by
  let F : IntermediateField ℚ L := IntermediateField.fixedField ψ.ker
  have : Subgroup.Normal ψ.ker := ψ.normal_ker
  have : IsGalois ℚ F := IsGalois.of_fixedField_normal_subgroup ψ.ker
  have : NumberField L := ⟨⟩
  have : NumberField F := NumberField.of_tower ℚ L F
  let qEquiv : (L ≃ₐ[ℚ] L) ⧸ ψ.ker ≃* (F ≃ₐ[ℚ] F) := IsGalois.normalAutEquivQuotient ψ.ker
  let : CommMonoid (F ≃ₐ[ℚ] F) :=
    { mul_comm := fun a b ↦ by
        obtain ⟨x, rfl⟩ := qEquiv.surjective a
        obtain ⟨y, rfl⟩ := qEquiv.surjective b
        rw [← map_mul, ← map_mul]
        exact congrArg qEquiv (QuotientGroup.kerLift_injective ψ (by simp [map_mul, mul_comm])) }
  have : IsAbelianGalois ℚ F := ⟨⟩
  have hF_unram : ∀ w : HeightOneSpectrum (𝓞 F), Algebra.IsUnramifiedAt (𝓞 ℚ) w.asIdeal := fun w ↦ by
    obtain ⟨Q, hQ⟩ := HeightOneSpectrum.under_surjective (𝓞 F) (𝓞 L) w
    rw [← Ideal.ramificationIdx_eq_one_iff (R := 𝓞 ℚ) (q := w.asIdeal), ← hQ]
    change (Q.asIdeal.under (𝓞 ↥F)).ramificationIdx (𝓞 ℚ) = 1
    rw [Ideal.ramificationIdx_under_fixedField_eq_one_iff]; exact hunram Q
  have hdvd_fin := (TauCeti.GlobalNumberFields.Modulus.dvd_iff.mp
    ((TauCeti.ClassFieldTheory.isAdmissibleModulus_iff_abelianConductor_dvd _).mp
      (TauCeti.ClassFieldTheory.isAdmissibleModulus_narrowModulus_iff.mpr hF_unram))).1
  rw [TauCeti.GlobalNumberFields.narrowModulus_finitePart, Ideal.dvd_iff_le] at hdvd_fin
  obtain ⟨f⟩ := (TauCeti.ClassFieldTheory.nonempty_algHom_cyclotomicField_iff F 1).mpr
    (by rw [top_le_iff.mp hdvd_fin, Ideal.absNorm_top])
  have : IsCyclotomicExtension {1} ℚ (CyclotomicField 1 ℚ) := CyclotomicField.isCyclotomicExtension 1 ℚ
  have hfin_cyc : Module.finrank ℚ (CyclotomicField 1 ℚ) = 1 := by
    rw [IsCyclotomicExtension.finrank (CyclotomicField 1 ℚ)
      (Polynomial.cyclotomic.irreducible_rat one_pos), Nat.totient_one]
  have hfin_eq : Module.finrank ℚ F = 1 :=
    le_antisymm (by simpa [hfin_cyc] using f.toLinearMap.finrank_le_finrank_of_injective f.injective)
      Module.finrank_pos
  have : Finite ((L ≃ₐ[ℚ] L) ⧸ ψ.ker) := Finite.of_equiv (F ≃ₐ[ℚ] F) qEquiv.symm.toEquiv
  let _ : Fintype ((L ≃ₐ[ℚ] L) ⧸ ψ.ker) := Fintype.ofFinite _
  have : Subsingleton ((L ≃ₐ[ℚ] L) ⧸ ψ.ker) := Fintype.card_le_one_iff_subsingleton.mp
    (by rw [← Nat.card_eq_fintype_card, Nat.card_congr qEquiv.toEquiv, IsGalois.card_aut_eq_finrank, hfin_eq])
  intro τ
  rw [← QuotientGroup.kerLift_mk ψ τ, Subsingleton.elim (QuotientGroup.mk τ) 1, map_one]

section BorelEllipticModel
variable (E : EllipticModelℤ)

/-- At a good prime `q ∤ M`, the inertia group `I_q` acts trivially on `E[M]`. -/
theorem localGalRepGL_eq_one_of_good_inertia_of_not_dvd
    {q M : ℕ} [hq : Fact q.Prime] (hqM : ¬ q ∣ M) (hgood : E.HasGoodReductionAt q)
    (ι : AlgebraicClosure ℚ →ₐ[ℚ] AlgebraicClosure ℚ_[q])
    (b : Module.Basis (Fin 2) (ZMod M)
      (AddSubgroup.torsionBy ((E.toWeierstrassCurve ℚ) ⁄ (AlgebraicClosure ℚ)).toAffine.Point (M : ℤ)))
    (σ : Field.absoluteGaloisGroup ℚ_[q]) (hσ : σ ∈ TauCeti.inertiaSubgroup ℚ_[q]) :
    localGalRepGL (E.toWeierstrassCurve ℚ) M b ι σ = 1 := by
  let W := E.toWeierstrassCurve ℚ
  have : W.IsElliptic := E.isElliptic_of_charZero
  refine transfer_localGalRepGL_eq_one W ι b σ fun P hP ↦ ?_
  let W_q := E.toWeierstrassCurve ℚ_[q]
  have hC1 : ((1 : VariableChange ℚ_[q]) • ((W.baseChange ℚ_[q]) ⁄ ℚ_[q])) = W_q := by
    rw [one_smul, baseChange, Algebra.algebraMap_self, map_id, E.toWeierstrassCurve_baseChange ℚ ℚ_[q]]
  have : IsIntegral 𝒪[ℚ_[q]] ((1 : VariableChange ℚ_[q]) • ((W.baseChange ℚ_[q]) ⁄ ℚ_[q])) :=
    hC1 ▸ ⟨E.toWeierstrassCurve 𝒪[ℚ_[q]], E.toWeierstrassCurve_baseChange 𝒪[ℚ_[q]] ℚ_[q]⟩
  have : (integralModel 𝒪[ℚ_[q]] ((1 : VariableChange ℚ_[q]) • ((W.baseChange ℚ_[q]) ⁄ ℚ_[q]))).IsElliptic := by
    rw [integralModel_eq_of_baseChange_eq (by rw [hC1]; exact E.toWeierstrassCurve_baseChange 𝒪[ℚ_[q]] ℚ_[q]),
      WeierstrassCurve.isElliptic_iff, E.toWeierstrassCurve_Δ]
    exact _root_.Padic.isUnit_intCast_integerRing hgood.2
  have hσL : (σ : AlgebraicClosure ℚ_[q] ≃ₐ[ℚ_[q]] AlgebraicClosure ℚ_[q]) ∈
      (Algebra.ofId ℚ_[q] (AlgebraicClosure ℚ_[q])).fieldRange.fixingSubgroup :=
    (IntermediateField.mem_fixingSubgroup_iff _ _).mpr fun x ⟨r, hr⟩ ↦ hr ▸ σ.commutes r
  have hP_nsmul : M • P = 0 := by rwa [← natCast_zsmul]
  exact WeierstrassCurve.Affine.Point.map_eq_self_of_mem_inertiaSubgroup_of_mem_fixingSubgroup
    (K := ℚ_[q]) (L := ℚ_[q]) (W := W.baseChange ℚ_[q])
    (Algebra.ofId ℚ_[q] (AlgebraicClosure ℚ_[q])) (1 : VariableChange ℚ_[q])
    (residueField_padic_natCast_ne_zero hqM) hσ hσL (P := P) (by rw [hP_nsmul, map_zero])

/-- At a good prime `q ≠ ℓ`, the inertia group `I_q` acts trivially on `E[ℓ]`. -/
theorem localGalRepGL_eq_one_of_good_inertia
    {q ℓ : ℕ} [hq : Fact q.Prime] [hℓ : Fact ℓ.Prime] (hqℓ : q ≠ ℓ)
    (hgood : E.HasGoodReductionAt q)
    (ι : AlgebraicClosure ℚ →ₐ[ℚ] AlgebraicClosure ℚ_[q])
    (b : Module.Basis (Fin 2) (ZMod ℓ)
      (AddSubgroup.torsionBy ((E.toWeierstrassCurve ℚ) ⁄ (AlgebraicClosure ℚ)).toAffine.Point (ℓ : ℤ)))
    (σ : Field.absoluteGaloisGroup ℚ_[q]) (hσ : σ ∈ TauCeti.inertiaSubgroup ℚ_[q]) :
    localGalRepGL (E.toWeierstrassCurve ℚ) ℓ b ι σ = 1 :=
  localGalRepGL_eq_one_of_good_inertia_of_not_dvd E
    (fun hdvd ↦ hqℓ ((Nat.prime_dvd_prime_iff_eq hq.out hℓ.out).mp hdvd)) hgood ι b σ hσ

private lemma exists_bad_inertia_exp :
    ∃ M_bad : ℕ, 0 < M_bad ∧
      ∀ (ℓ : ℕ) [Fact ℓ.Prime], 3 ≤ ℓ →
        ∀ (b : Module.Basis (Fin 2) (ZMod ℓ)
          (AddSubgroup.torsionBy ((E.toWeierstrassCurve ℚ) ⁄ (AlgebraicClosure ℚ)).toAffine.Point (ℓ : ℤ)))
          (g : GL (Fin 2) (ZMod ℓ)),
          (hg : ∀ x ∈ (galRepGL (E.toWeierstrassCurve ℚ) ℓ b).range,
            g * x * g⁻¹ ∈ TauCeti.GL2Borel (ZMod ℓ)) →
          ∀ (q : ℕ) [Fact q.Prime], q ≠ ℓ →
            ∀ (ι : AlgebraicClosure ℚ →ₐ[ℚ] AlgebraicClosure ℚ_[q])
              (σ : Field.absoluteGaloisGroup ℚ_[q]), σ ∈ TauCeti.inertiaSubgroup ℚ_[q] →
              let M : TauCeti.GL2Borel (ZMod ℓ) :=
                ⟨g * localGalRepGL (E.toWeierstrassCurve ℚ) ℓ b ι σ * g⁻¹, hg _ ⟨_, rfl⟩⟩
              (TauCeti.GL2Borel.diag M).1 ^ M_bad = 1 ∧
              (TauCeti.GL2Borel.diag M).2 ^ M_bad = 1 := by
  let W := E.toWeierstrassCurve ℚ
  have : W.IsElliptic := E.isElliptic_of_charZero
  let S_pg := E.discr.natAbs.primeFactors.filter fun q ↦ ¬ q ∣ W.j.den
  have hex : ∀ q ∈ S_pg, ∃ m : ℕ, 0 < m ∧
      ∀ [Fact q.Prime] (ℓ : ℕ) [Fact ℓ.Prime], q ≠ ℓ →
        ∀ (ι : AlgebraicClosure ℚ →ₐ[ℚ] AlgebraicClosure ℚ_[q])
          (b : Module.Basis (Fin 2) (ZMod ℓ)
            (AddSubgroup.torsionBy (W ⁄ (AlgebraicClosure ℚ)).toAffine.Point (ℓ : ℤ)))
          (σ : Field.absoluteGaloisGroup ℚ_[q]), σ ∈ TauCeti.inertiaSubgroup ℚ_[q] →
          (localGalRepGL W ℓ b ι σ) ^ m = 1 := fun q hq ↦ by
    have hq' := Finset.mem_filter.mp hq
    have : Fact q.Prime := ⟨Nat.prime_of_mem_primeFactors hq'.1⟩
    obtain ⟨m, hm, h⟩ := exists_inertia_exp_of_potentialGood W q hq'.2
    exact ⟨m, hm, fun ℓ ↦ h ℓ⟩
  choose m hm_pos hm_pow using hex
  let M_bad := 2 * ∏ q ∈ S_pg.attach, m q.1 q.2
  refine ⟨M_bad, mul_pos two_pos (Finset.prod_pos fun q _ ↦ hm_pos q.1 q.2),
    fun ℓ hℓ hℓ3 b g hg q hq hqℓ ι σ hσ ↦ ?_⟩
  let A_loc := localGalRepGL W ℓ b ι σ
  let M : TauCeti.GL2Borel (ZMod ℓ) := ⟨g * A_loc * g⁻¹, hg _ ⟨_, rfl⟩⟩
  change (TauCeti.GL2Borel.diag M).1 ^ M_bad = 1 ∧ (TauCeti.GL2Borel.diag M).2 ^ M_bad = 1
  by_cases hgood : E.HasGoodReductionAt q
  · have hM1 : M = 1 := Subtype.ext (by
      dsimp [M, A_loc]
      rw [localGalRepGL_eq_one_of_good_inertia E hqℓ hgood ι b σ hσ]
      simp)
    simp [hM1]
  · have hq_mem_pf : q ∈ E.discr.natAbs.primeFactors :=
      Nat.mem_primeFactors.mpr ⟨hq.out, Int.natCast_dvd.mp (by by_contra hn; exact hgood ⟨hq.out, hn⟩),
        Int.natAbs_ne_zero.mpr E.discr_ne_zero'⟩
    by_cases hjden : q ∣ W.j.den
    · obtain ⟨ε, hε2, hsq⟩ := (tate_inertia_quadratic_unipotent W hqℓ hℓ3 hjden ι b).1 σ hσ
      have hconj_sq : ((M : GL (Fin 2) (ZMod ℓ)).val - ε • 1) ^ 2 = 0 := by
        rw [show (M : GL (Fin 2) (ZMod ℓ)).val - ε • 1 = g.val * (A_loc.val - ε • 1) * g⁻¹.val by
            simp [M, mul_sub, sub_mul],
          show (g.val * (A_loc.val - ε • 1) * g⁻¹.val) ^ 2 =
            g.val * (A_loc.val - ε • 1) ^ 2 * g⁻¹.val by
              simp only [pow_two, mul_assoc]
              rw [show g⁻¹.val * (g.val * ((A_loc.val - ε • 1) * g⁻¹.val)) =
                (g⁻¹.val * g.val) * ((A_loc.val - ε • 1) * g⁻¹.val) by simp only [mul_assoc],
                show g⁻¹.val * g.val = 1 from by simp, one_mul],
          hsq, mul_zero, zero_mul]
      have h01 : (TauCeti.GL2Borel.diag M).1 ^ 2 = 1 ∧ (TauCeti.GL2Borel.diag M).2 ^ 2 = 1 := by
        have htri := TauCeti.GL2Borel.apply_one_zero M
        have h00 := congrArg (fun X : Matrix (Fin 2) (Fin 2) (ZMod ℓ) ↦ X 0 0) hconj_sq
        have h11 := congrArg (fun X : Matrix (Fin 2) (Fin 2) (ZMod ℓ) ↦ X 1 1) hconj_sq
        simp only [pow_two, Matrix.mul_apply, Fin.sum_univ_two, Matrix.sub_apply, Matrix.smul_apply,
          Matrix.one_apply, smul_eq_mul, Matrix.zero_apply, htri] at h00 h11
        have hd1 : (((TauCeti.GL2Borel.diag M).1 : (ZMod ℓ)ˣ) : ZMod ℓ) = ε := by
          rw [TauCeti.GL2Borel.diag_fst_val]; exact sub_eq_zero.mp (sq_eq_zero_iff.mp (by simpa [pow_two] using h00))
        have hd2 : (((TauCeti.GL2Borel.diag M).2 : (ZMod ℓ)ˣ) : ZMod ℓ) = ε := by
          rw [TauCeti.GL2Borel.diag_snd_val]; exact sub_eq_zero.mp (sq_eq_zero_iff.mp (by simpa [pow_two] using h11))
        constructor <;> apply Units.ext <;> simp [Units.val_pow_eq_pow_val, hd1, hd2, hε2]
      obtain ⟨k, hk⟩ : 2 ∣ M_bad := dvd_mul_right 2 _
      exact ⟨by rw [hk, pow_mul, h01.1, one_pow], by rw [hk, pow_mul, h01.2, one_pow]⟩
    · have hq_S : q ∈ S_pg := Finset.mem_filter.mpr ⟨hq_mem_pf, hjden⟩
      have hMm : M ^ (m q hq_S) = 1 := Subtype.ext <| Units.ext <| by
        change ((g * A_loc * g⁻¹) ^ (m q hq_S) : GL (Fin 2) (ZMod ℓ)).val = 1
        rw [conj_pow, hm_pow q hq_S ℓ hqℓ ι b σ hσ, mul_one, mul_inv_cancel, Units.val_one]
      have hdiag_m : TauCeti.GL2Borel.diag M ^ (m q hq_S) = 1 := by rw [← map_pow, hMm, map_one]
      obtain ⟨k, hk⟩ : m q hq_S ∣ M_bad := dvd_mul_of_dvd_right
        (Finset.dvd_prod_of_mem (fun x : {x // x ∈ S_pg} ↦ m x.1 x.2)
          (Finset.mem_attach S_pg ⟨q, hq_S⟩)) 2
      exact ⟨by rw [hk, pow_mul, show (TauCeti.GL2Borel.diag M).1 ^ m q hq_S = 1 from
            congrArg Prod.fst hdiag_m, one_pow],
        by rw [hk, pow_mul, show (TauCeti.GL2Borel.diag M).2 ^ m q hq_S = 1 from
            congrArg Prod.snd hdiag_m, one_pow]⟩

/-! ### Borel characters and ordinary inertia at `ℓ` -/

section BorelChars
variable (ℓ : ℕ) [hℓ : Fact ℓ.Prime]
  (b : Module.Basis (Fin 2) (ZMod ℓ)
    (AddSubgroup.torsionBy ((E.toWeierstrassCurve ℚ) ⁄ (AlgebraicClosure ℚ)).toAffine.Point (ℓ : ℤ)))
  (g : GL (Fin 2) (ZMod ℓ))
  (hborel : ∀ x ∈ (galRepGL (E.toWeierstrassCurve ℚ) ℓ b).range,
    g * x * g⁻¹ ∈ TauCeti.GL2Borel (ZMod ℓ))

private noncomputable def borelConjRep :
    (divisionField (E.toWeierstrassCurve ℚ) ℓ ≃ₐ[ℚ]
      divisionField (E.toWeierstrassCurve ℚ) ℓ) →* TauCeti.GL2Borel (ZMod ℓ) :=
  { toFun := fun τ ↦
      ⟨g * divisionFieldRepGL (E.toWeierstrassCurve ℚ) ℓ b τ * g⁻¹,
        hborel _ (by rw [range_galRepGL_eq_range_divisionFieldRepGL]; exact ⟨τ, rfl⟩)⟩
    map_one' := Subtype.ext (by simp)
    map_mul' := fun τ₁ τ₂ ↦ Subtype.ext (by simp [map_mul, mul_assoc]) }

private noncomputable def borelDiagChar (i : Bool) :
    (divisionField (E.toWeierstrassCurve ℚ) ℓ ≃ₐ[ℚ]
      divisionField (E.toWeierstrassCurve ℚ) ℓ) →* (ZMod ℓ)ˣ :=
  (cond i (MonoidHom.fst (ZMod ℓ)ˣ (ZMod ℓ)ˣ) (MonoidHom.snd (ZMod ℓ)ˣ (ZMod ℓ)ˣ)).comp
    (TauCeti.GL2Borel.diag.comp (borelConjRep E ℓ b g hborel))

private lemma borelConjRep_trace_det
    (τ : divisionField (E.toWeierstrassCurve ℚ) ℓ ≃ₐ[ℚ]
      divisionField (E.toWeierstrassCurve ℚ) ℓ) :
    (borelConjRep E ℓ b g hborel τ : GL (Fin 2) (ZMod ℓ)).val.trace =
      ((borelDiagChar E ℓ b g hborel true τ : (ZMod ℓ)ˣ) : ZMod ℓ) +
        ((borelDiagChar E ℓ b g hborel false τ : (ZMod ℓ)ˣ) : ZMod ℓ) ∧
    (borelConjRep E ℓ b g hborel τ : GL (Fin 2) (ZMod ℓ)).val.det =
      ((borelDiagChar E ℓ b g hborel true τ : (ZMod ℓ)ˣ) : ZMod ℓ) *
        ((borelDiagChar E ℓ b g hborel false τ : (ZMod ℓ)ˣ) : ZMod ℓ) ∧
    (borelConjRep E ℓ b g hborel τ : GL (Fin 2) (ZMod ℓ)).val.trace =
      (divisionFieldRepGL (E.toWeierstrassCurve ℚ) ℓ b τ).val.trace ∧
    (borelConjRep E ℓ b g hborel τ : GL (Fin 2) (ZMod ℓ)).val.det =
      (divisionFieldRepGL (E.toWeierstrassCurve ℚ) ℓ b τ).val.det := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [Matrix.trace_fin_two, ← TauCeti.GL2Borel.diag_fst_val, ← TauCeti.GL2Borel.diag_snd_val]; rfl
  · change (Matrix.GeneralLinearGroup.det (borelConjRep E ℓ b g hborel τ : GL (Fin 2) (ZMod ℓ)) : ZMod ℓ) = _
    rw [TauCeti.GL2Borel.det_diag, Units.val_mul]; rfl
  · change (g.val * (divisionFieldRepGL (E.toWeierstrassCurve ℚ) ℓ b τ).val * g⁻¹.val).trace = _
    rw [Matrix.trace_mul_comm _ g⁻¹.val, ← mul_assoc, show g⁻¹.val * g.val = 1 from by simp, one_mul]
  · change (g.val * (divisionFieldRepGL (E.toWeierstrassCurve ℚ) ℓ b τ).val * g⁻¹.val).det = _
    rw [Matrix.det_mul, Matrix.det_mul, mul_right_comm, ← Matrix.det_mul,
      show g.val * g⁻¹.val = 1 from by simp, Matrix.det_one, one_mul]

private lemma exists_borel_char_trivial_on_inertia_ell (hℓ3 : 3 ≤ ℓ)
    (hgood : E.HasGoodReductionAt ℓ) :
    let W := E.toWeierstrassCurve ℚ
    let L := divisionField W ℓ
    let φ₁ := borelDiagChar E ℓ b g hborel true
    let φ₂ := borelDiagChar E ℓ b g hborel false
    (∀ Q : HeightOneSpectrum (𝓞 L), Q.asIdeal.LiesOver (Ideal.span {(ℓ : ℤ)}) →
      Q.asIdeal.inertia (L ≃ₐ[ℚ] L) ≤ φ₁.ker) ∨
    (∀ Q : HeightOneSpectrum (𝓞 L), Q.asIdeal.LiesOver (Ideal.span {(ℓ : ℤ)}) →
      Q.asIdeal.inertia (L ≃ₐ[ℚ] L) ≤ φ₂.ker) := by
  let W := E.toWeierstrassCurve ℚ
  have : W.IsElliptic := E.isElliptic_of_charZero
  let L := divisionField W ℓ
  let φ₁ := borelDiagChar E ℓ b g hborel true
  let φ₂ := borelDiagChar E ℓ b g hborel false
  let ι₀ : AlgebraicClosure ℚ →ₐ[ℚ] AlgebraicClosure ℚ_[ℓ] := IsAlgClosed.lift
  obtain ⟨g₀, hg₀⟩ := ordinary_inertia_upper_triangular W ℓ ι₀
    (good_prime_ordinary_of_le_borel E ℓ hℓ3 hgood b ⟨g, hborel⟩) b
  let Q₀ := primeOfLocalEmbedding L ι₀
  have hmem_union : ∀ τ : Q₀.asIdeal.inertia (L ≃ₐ[ℚ] L), τ.1 ∈ φ₁.ker ∨ τ.1 ∈ φ₂.ker := by
    rintro ⟨τ, hτ⟩
    obtain ⟨σ, hσ, hres⟩ := exists_mem_inertiaSubgroup_restrictToDivisionField_eq W ℓ ι₀ hτ
    obtain ⟨h10_0, h11_0, _⟩ := hg₀ σ hσ
    have hconj_eq : divisionFieldRepGL W ℓ b τ = localGalRepGL W ℓ b ι₀ σ := by
      rw [← hres, localGalRepGL_apply, ← galRepGL_eq_divisionFieldRepGL_comp]
    obtain ⟨htr_A, hdet_A, htr_c, hdet_c⟩ := borelConjRep_trace_det E ℓ b g hborel τ
    let B := (g₀ * localGalRepGL W ℓ b ι₀ σ * g₀⁻¹).val
    have htr_B : B.trace = (divisionFieldRepGL W ℓ b τ).val.trace := by
      simp only [B, ← hconj_eq, Units.val_mul]
      rw [Matrix.trace_mul_comm _ g₀⁻¹.val, ← mul_assoc,
        show g₀⁻¹.val * g₀.val = 1 from by simp, one_mul]
    have hdet_B : B.det = (divisionFieldRepGL W ℓ b τ).val.det := by
      simp only [B, ← hconj_eq, Units.val_mul, Matrix.det_mul]
      rw [mul_right_comm, ← Matrix.det_mul, show g₀.val * g₀⁻¹.val = 1 from by simp,
        Matrix.det_one, one_mul]
    dsimp only [B] at htr_B hdet_B
    rw [htr_c, ← htr_B, Matrix.trace_fin_two, h11_0] at htr_A
    rw [hdet_c, ← hdet_B, Matrix.det_fin_two, h10_0, h11_0, mul_one, mul_zero, sub_zero] at hdet_A
    have hprod0 : (((φ₁ τ : (ZMod ℓ)ˣ) : ZMod ℓ) - 1) *
        (((φ₂ τ : (ZMod ℓ)ˣ) : ZMod ℓ) - 1) = 0 := by linear_combination htr_A - hdet_A
    rcases mul_eq_zero.mp hprod0 with h1 | h2
    · exact Or.inl (MonoidHom.mem_ker.mpr (Units.ext (sub_eq_zero.mp h1)))
    · exact Or.inr (MonoidHom.mem_ker.mpr (Units.ext (sub_eq_zero.mp h2)))
  have hconj_all : ∀ (φ : (L ≃ₐ[ℚ] L) →* (ZMod ℓ)ˣ),
      Q₀.asIdeal.inertia (L ≃ₐ[ℚ] L) ≤ φ.ker →
      ∀ Q : HeightOneSpectrum (𝓞 L), Q.asIdeal.LiesOver (Ideal.span {(ℓ : ℤ)}) →
        Q.asIdeal.inertia (L ≃ₐ[ℚ] L) ≤ φ.ker := fun φ hQ₀_le Q hQ τ hτ ↦ by
    have : NumberField L := ⟨⟩
    have : Q₀.asIdeal.LiesOver (Ideal.span {(ℓ : ℤ)}) := primeOfLocalEmbedding_liesOver_span L ι₀
    have : Q.asIdeal.LiesOver (Ideal.span {(ℓ : ℤ)}) := hQ
    have : IsGaloisGroup (L ≃ₐ[ℚ] L) ℤ (𝓞 L) :=
      IsGaloisGroup.of_isIntegralClosure (L ≃ₐ[ℚ] L) ℤ (𝓞 L) ℚ L
    obtain ⟨c, hc⟩ := Ideal.exists_smul_eq_of_isGaloisGroup
      (Ideal.span {(ℓ : ℤ)}) Q₀.asIdeal Q.asIdeal (L ≃ₐ[ℚ] L)
    have hcτ : c⁻¹ * τ * c ∈ Q₀.asIdeal.inertia (L ≃ₐ[ℚ] L) := Ideal.mem_inertia.mpr fun x ↦ by
      have h := (Ideal.mem_inertia.mp (hc ▸ hτ)) (c • x)
      rw [Ideal.mem_pointwise_smul_iff_inv_smul_mem] at h
      simpa [smul_sub, mul_smul] using h
    have hc1 := hQ₀_le hcτ
    rwa [MonoidHom.mem_ker, map_mul, map_mul, map_inv, mul_right_comm, inv_mul_cancel, one_mul] at hc1
  rcases subgroup_union_eq_univ_imp (φ₁.ker.comap (Q₀.asIdeal.inertia (L ≃ₐ[ℚ] L)).subtype)
      (φ₂.ker.comap (Q₀.asIdeal.inertia (L ≃ₐ[ℚ] L)).subtype) hmem_union with hK₁ | hK₂
  · exact Or.inl (hconj_all φ₁ fun τ hτ ↦ by
      have : (⟨τ, hτ⟩ : Q₀.asIdeal.inertia (L ≃ₐ[ℚ] L)) ∈ ⊤ := Subgroup.mem_top _
      rw [← hK₁] at this; exact this)
  · exact Or.inr (hconj_all φ₂ fun τ hτ ↦ by
      have : (⟨τ, hτ⟩ : Q₀.asIdeal.inertia (L ≃ₐ[ℚ] L)) ∈ ⊤ := Subgroup.mem_top _
      rw [← hK₂] at this; exact this)

end BorelChars

/-! ### Borel exclusion and non-integral `j`-invariant surjectivity -/

private lemma exists_goodPrime_resultant_nonzero (M_bad : ℕ) (hM : 0 < M_bad) :
    ∃ p₀ : ℕ, p₀.Prime ∧ E.HasGoodReductionAt p₀ ∧
      let a : ℤ := E.frobeniusTrace p₀
      let f : Polynomial ℤ := Polynomial.X ^ 2 - Polynomial.C a * Polynomial.X + Polynomial.C (p₀ : ℤ)
      let r : Polynomial ℤ := (Polynomial.X ^ M_bad - 1) %ₘ f
      let N₀ : ℤ := r.coeff 0 ^ 2 + a * r.coeff 0 * r.coeff 1 + (p₀ : ℤ) * r.coeff 1 ^ 2
      N₀ ≠ 0 ∧ r = Polynomial.C (r.coeff 0) + Polynomial.C (r.coeff 1) * Polynomial.X ∧
        (Polynomial.X ^ M_bad - 1 : Polynomial ℤ) =
          f * ((Polynomial.X ^ M_bad - 1) /ₘ f) + r := by
  obtain ⟨p₀, hp₀_ge, hp₀_prime⟩ := Nat.exists_infinite_primes (E.discr.natAbs + 1)
  have hp₀ : Fact p₀.Prime := ⟨hp₀_prime⟩
  have hgood : E.HasGoodReductionAt p₀ := ⟨hp₀_prime, fun hdvd ↦ by
    have := Nat.le_of_dvd (Int.natAbs_pos.mpr E.discr_ne_zero') (Int.natCast_dvd.mp hdvd)
    omega⟩
  let a : ℤ := E.frobeniusTrace p₀
  let f : Polynomial ℤ := Polynomial.X ^ 2 - Polynomial.C a * Polynomial.X + Polynomial.C (p₀ : ℤ)
  have hf_eq : f = Polynomial.X ^ 2 + (Polynomial.C (-a) * Polynomial.X + Polynomial.C (p₀ : ℤ)) := by
    simp only [f, map_neg]; ring
  have hdeg_tail : (Polynomial.C (-a) * Polynomial.X + Polynomial.C (p₀ : ℤ)).degree <
      (Polynomial.X ^ 2 : Polynomial ℤ).degree := by
    rw [Polynomial.degree_X_pow]
    exact lt_of_le_of_lt (Polynomial.degree_add_le _ _)
      (max_lt (lt_of_le_of_lt (Polynomial.degree_C_mul_X_le (-a)) (by decide))
        (lt_of_le_of_lt Polynomial.degree_C_le (by decide)))
  have hf_monic : f.Monic := hf_eq ▸ (Polynomial.monic_X_pow 2).add_of_left hdeg_tail
  have hf_deg : f.natDegree = 2 := by
    rw [hf_eq, Polynomial.natDegree_add_eq_left_of_degree_lt hdeg_tail, Polynomial.natDegree_X_pow]
  let r : Polynomial ℤ := (Polynomial.X ^ M_bad - 1) %ₘ f
  have hr_deg : r.natDegree < 2 := by
    by_cases hr0 : r = 0
    · simp [hr0]
    · exact hf_deg ▸ Polynomial.natDegree_lt_natDegree hr0 (Polynomial.degree_modByMonic_lt _ hf_monic)
  have hr_eq : r = Polynomial.C (r.coeff 0) + Polynomial.C (r.coeff 1) * Polynomial.X :=
    AddMonoidAlgebra.ext <| Finsupp.ext fun n ↦ by
      rcases n with _ | _ | n
      · rw [Polynomial.coeff_add, Polynomial.coeff_C_zero, Polynomial.coeff_mul_X_zero, add_zero]
      · rw [Polynomial.coeff_add, Polynomial.coeff_C_succ, zero_add, Polynomial.coeff_mul_X,
          Polynomial.coeff_C_zero, zero_add]
      · rw [Polynomial.coeff_add, Polynomial.coeff_mul_X, Polynomial.coeff_C_succ, zero_add,
          Polynomial.coeff_C_succ]
        exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
  have hdiv : (Polynomial.X ^ M_bad - 1 : Polynomial ℤ) =
      f * ((Polynomial.X ^ M_bad - 1) /ₘ f) + r :=
    (Polynomial.modByMonic_add_div (Polynomial.X ^ M_bad - 1) f).symm.trans (add_comm _ _)
  let N₀ : ℤ := r.coeff 0 ^ 2 + a * r.coeff 0 * r.coeff 1 + (p₀ : ℤ) * r.coeff 1 ^ 2
  have hN₀ : N₀ ≠ 0 := by
    have : (E.toWeierstrassCurve (ZMod p₀)).IsElliptic := E.isElliptic_zmod hgood
    have ha_le : a ^ 2 ≤ 4 * (p₀ : ℤ) := by
      have ha_eq : a = (E.toWeierstrassCurve (ZMod p₀)).toAffine.frobeniusTrace := by
        simp [a, EllipticModelℤ.frobeniusTrace, hp₀_prime, hgood]
      rw [ha_eq]
      simpa [Nat.card_zmod] using (E.toWeierstrassCurve (ZMod p₀)).toAffine.frobeniusTrace_sq_le_four_mul_card
    have ha_ne : a ^ 2 ≠ 4 * (p₀ : ℤ) := by
      intro heq
      have hp_dvd_a2 : (p₀ : ℤ) ∣ a ^ 2 := ⟨4, by linarith⟩
      obtain ⟨k, hk⟩ := (Nat.prime_iff_prime_int.mp hp₀_prime).dvd_of_dvd_pow hp_dvd_a2
      have hk2 : (p₀ : ℤ) * k ^ 2 = 4 := mul_left_cancel₀ (Nat.cast_ne_zero.mpr hp₀_prime.ne_zero)
        (by rw [hk] at heq; nlinarith)
      have hp_dvd4 : p₀ ∣ 4 := Int.natCast_dvd.mp ⟨k ^ 2, hk2.symm⟩
      rcases hp₀_prime.eq_two_or_odd with rfl | hodd
      · have hk_sq : k ^ 2 = 2 := by norm_num at hk2; linarith
        have : -2 < k := by nlinarith
        have : k < 2 := by nlinarith
        interval_cases k <;> norm_num at hk_sq
      · have := Nat.le_of_dvd (by decide) hp_dvd4
        have := hp₀_prime.two_le
        have : p₀ = 3 := by omega
        subst this; norm_num at hp_dvd4
    have hdisc_pos : 0 < 4 * (p₀ : ℤ) - a ^ 2 :=
      lt_of_le_of_ne (sub_nonneg.mpr ha_le) (sub_ne_zero.mpr ha_ne.symm).symm
    have h4N : 4 * N₀ = (2 * r.coeff 0 + a * r.coeff 1) ^ 2 + (4 * (p₀ : ℤ) - a ^ 2) * r.coeff 1 ^ 2 := by
      simp only [N₀]; ring
    intro h0; rw [h0, mul_zero] at h4N
    have hr1 : r.coeff 1 = 0 := by nlinarith [sq_nonneg (2 * r.coeff 0 + a * r.coeff 1)]
    have hr0 : r.coeff 0 = 0 := by rw [hr1] at h4N; nlinarith
    have hr_zero : r = 0 := by rw [hr_eq, hr0, hr1]; simp
    have hdvd_eval := congrArg (Polynomial.eval (0 : ℤ)) hdiv
    simp only [Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_one,
      zero_pow hM.ne', zero_sub, Polynomial.eval_add, hr_zero, add_zero, Polynomial.eval_mul, f,
      Polynomial.eval_C, mul_zero, sub_zero, zero_pow two_ne_zero, zero_add] at hdvd_eval
    have : (p₀ : ℤ) ≤ 1 := Int.le_of_dvd one_pos (dvd_neg.mp ⟨_, hdvd_eval⟩)
    exact hp₀_prime.one_lt.not_ge (by exact_mod_cast this)
  exact ⟨p₀, hp₀_prime, hgood, hN₀, hr_eq, hdiv⟩

/-- **Global Borel exclusion bound**: for any elliptic curve `E / ℚ` (whether CM or non-CM,
integral `j` or non-integral `j`), the mod-`ℓ` Galois image is not contained in any Borel subgroup
for all sufficiently large primes `ℓ`. -/
theorem borel_bound_of_ellipticModel :
    ∃ B : ℕ, ∀ (ℓ : ℕ) [Fact ℓ.Prime], B < ℓ →
      ∀ (b : Module.Basis (Fin 2) (ZMod ℓ)
        (AddSubgroup.torsionBy ((E.toWeierstrassCurve ℚ) ⁄ (AlgebraicClosure ℚ)).toAffine.Point (ℓ : ℤ))),
        ¬ ∃ g : GL (Fin 2) (ZMod ℓ),
          ∀ x ∈ (galRepGL (E.toWeierstrassCurve ℚ) ℓ b).range,
            g * x * g⁻¹ ∈ TauCeti.GL2Borel (ZMod ℓ) := by
  let W := E.toWeierstrassCurve ℚ
  have : W.IsElliptic := E.isElliptic_of_charZero
  obtain ⟨M_bad, hM_pos, hM_bad⟩ := exists_bad_inertia_exp E
  obtain ⟨p₀, hp₀_prime, hgood_p₀, hN₀, hr_eq, hdiv⟩ :=
    exists_goodPrime_resultant_nonzero E M_bad hM_pos
  have hp₀ : Fact p₀.Prime := ⟨hp₀_prime⟩
  let a : ℤ := E.frobeniusTrace p₀
  let f : Polynomial ℤ := Polynomial.X ^ 2 - Polynomial.C a * Polynomial.X + Polynomial.C (p₀ : ℤ)
  let r : Polynomial ℤ := (Polynomial.X ^ M_bad - 1) %ₘ f
  let N₀ : ℤ := r.coeff 0 ^ 2 + a * r.coeff 0 * r.coeff 1 + (p₀ : ℤ) * r.coeff 1 ^ 2
  refine ⟨max (max 3 (max p₀ E.discr.natAbs)) N₀.natAbs, fun ℓ hℓ hB b ⟨g, hborel⟩ ↦ ?_⟩
  have hℓ3 : 3 ≤ ℓ := by omega
  have hp₀_lt_ℓ : p₀ < ℓ := by omega
  have hdiscr_lt_ℓ : E.discr.natAbs < ℓ := by omega
  have hN₀_lt_ℓ : N₀.natAbs < ℓ := by omega
  have hgood_ℓ : E.HasGoodReductionAt ℓ := ⟨hℓ.out, fun hdvd ↦
    absurd (Nat.le_of_dvd (Int.natAbs_pos.mpr E.discr_ne_zero') (Int.natCast_dvd.mp hdvd))
      (not_le_of_gt hdiscr_lt_ℓ)⟩
  let L := divisionField W ℓ
  let conjRep := borelConjRep E ℓ b g hborel
  let φ₁ := borelDiagChar E ℓ b g hborel true
  let φ₂ := borelDiagChar E ℓ b g hborel false
  have hunram_all : (∀ τ : L ≃ₐ[ℚ] L, (φ₁ τ) ^ M_bad = 1) ∨ (∀ τ : L ≃ₐ[ℚ] L, (φ₂ τ) ^ M_bad = 1) := by
    have htriv_of_inertia_ell : ∀ (φ : (L ≃ₐ[ℚ] L) →* (ZMod ℓ)ˣ),
        (∀ M : TauCeti.GL2Borel (ZMod ℓ), ∀ τ, conjRep τ = M →
          (φ τ) = (TauCeti.GL2Borel.diag M).1 ∨ (φ τ) = (TauCeti.GL2Borel.diag M).2) →
        (∀ Q : HeightOneSpectrum (𝓞 L), Q.asIdeal.LiesOver (Ideal.span {(ℓ : ℤ)}) →
          Q.asIdeal.inertia (L ≃ₐ[ℚ] L) ≤ φ.ker) →
        ∀ τ : L ≃ₐ[ℚ] L, (φ τ) ^ M_bad = 1 := by
      intro φ hφ_diag hφ_ell
      let ψ : (L ≃ₐ[ℚ] L) →* (ZMod ℓ)ˣ :=
        { toFun := fun τ ↦ (φ τ) ^ M_bad
          map_one' := by simp
          map_mul' := fun τ₁ τ₂ ↦ by simp [map_mul, mul_pow] }
      refine hom_eq_one_of_forall_inertia_le_ker L ψ fun Q ↦ ?_
      let v : HeightOneSpectrum (𝓞 ℚ) := Q.under (𝓞 ℚ)
      let q := Ideal.absNorm v.asIdeal
      have : Q.asIdeal.LiesOver v.asIdeal := ⟨rfl⟩
      have hq_prime : q.Prime := by
        simpa [q, Rat.HeightOneSpectrum.absNorm_asIdeal] using Rat.HeightOneSpectrum.prime_natGenerator v
      have hq : Fact q.Prime := ⟨hq_prime⟩
      have hQ_over_q : Q.asIdeal.LiesOver (Ideal.span {(q : ℤ)}) :=
        Rat.HeightOneSpectrum.liesOver_span_absNorm v Q.asIdeal
      by_cases hqℓ : q = ℓ
      · intro τ hτ
        rw [MonoidHom.mem_ker]
        have h1 : φ τ = 1 := MonoidHom.mem_ker.mp (hφ_ell Q (hqℓ ▸ hQ_over_q) hτ)
        change (φ τ) ^ M_bad = 1; rw [h1, one_pow]
      · obtain ⟨ι_Q, hι_Q⟩ := exists_algHom_algClosed_inducing_primeOver L (p := q) Q
        intro τ hτ
        rw [← hι_Q] at hτ
        obtain ⟨σ, hσ, hres⟩ := exists_mem_inertiaSubgroup_restrictToDivisionField_eq W ℓ ι_Q hτ
        obtain ⟨hd1, hd2⟩ := hM_bad ℓ hℓ3 b g hborel q hqℓ ι_Q σ hσ
        have hrep_eq : divisionFieldRepGL W ℓ b τ = localGalRepGL W ℓ b ι_Q σ := by
          rw [← hres, localGalRepGL_apply, ← galRepGL_eq_divisionFieldRepGL_comp]
        let M_σ : TauCeti.GL2Borel (ZMod ℓ) :=
          ⟨g * localGalRepGL W ℓ b ι_Q σ * g⁻¹, hborel _ ⟨_, rfl⟩⟩
        have hconj_eq : conjRep τ = M_σ := Subtype.ext (by
          simp only [conjRep, borelConjRep, M_σ, MonoidHom.coe_mk, OneHom.coe_mk]
          rw [hrep_eq])
        change (φ τ) ^ M_bad = 1
        rcases hφ_diag M_σ τ hconj_eq with h1 | h2
        · rw [h1]; exact hd1
        · rw [h2]; exact hd2
    rcases exists_borel_char_trivial_on_inertia_ell E ℓ b g hborel hℓ3 hgood_ℓ with h1 | h2
    · left; exact htriv_of_inertia_ell φ₁ (fun M τ h ↦ Or.inl (congrArg (fun x ↦ (TauCeti.GL2Borel.diag x).1) h)) h1
    · right; exact htriv_of_inertia_ell φ₂ (fun M τ h ↦ Or.inr (congrArg (fun x ↦ (TauCeti.GL2Borel.diag x).2) h)) h2
  have : NumberField L := ⟨⟩
  obtain ⟨v₀, hv₀⟩ := Rat.HeightOneSpectrum.exists_absNorm_eq hp₀_prime
  obtain ⟨Q₀, hQ₀⟩ := HeightOneSpectrum.under_surjective (𝓞 ℚ) (𝓞 L) v₀
  have : Q₀.asIdeal.LiesOver v₀.asIdeal := ⟨congrArg HeightOneSpectrum.asIdeal hQ₀.symm⟩
  obtain ⟨τ₀, hτ₀⟩ := _root_.NumberField.exists_isArithFrobAt (K := ℚ) Q₀.asIdeal Q₀.ne_bot
  have hp₀_ndvd : ¬ Ideal.absNorm v₀.asIdeal ∣ ℓ := by
    rw [hv₀]; intro hdvd
    rcases (Nat.dvd_prime hℓ.out).mp hdvd with h1 | heq
    · exact absurd h1 hp₀_prime.ne_one
    · exact absurd heq hp₀_lt_ℓ.ne
  obtain ⟨hdet_τ, htr_τ⟩ := frobenius_charpoly_trace_det E ℓ b Q₀ hτ₀ (hv₀ ▸ hgood_p₀) hp₀_ndvd
  rw [hv₀] at hdet_τ htr_τ
  let d₁ : ZMod ℓ := ((φ₁ τ₀ : (ZMod ℓ)ˣ) : ZMod ℓ)
  let d₂ : ZMod ℓ := ((φ₂ τ₀ : (ZMod ℓ)ˣ) : ZMod ℓ)
  obtain ⟨htr_A, hdet_A, htr_c, hdet_c⟩ := borelConjRep_trace_det E ℓ b g hborel τ₀
  have hsum_d : d₁ + d₂ = (a : ZMod ℓ) := by rw [← htr_A, htr_c, htr_τ]
  have hprod_d : d₁ * d₂ = (p₀ : ZMod ℓ) := by rw [← hdet_A, hdet_c, hdet_τ]
  have hquad_of : ∀ (u : ZMod ℓ), u = d₁ ∨ u = d₂ →
      u ^ 2 - (a : ZMod ℓ) * u + (p₀ : ZMod ℓ) = 0 := by
    rintro u (rfl | rfl)
    · linear_combination d₁ * hsum_d - hprod_d
    · linear_combination d₂ * hsum_d - hprod_d
  obtain ⟨u, hquad, hpow⟩ : ∃ u : ZMod ℓ,
      u ^ 2 - (a : ZMod ℓ) * u + (p₀ : ZMod ℓ) = 0 ∧ u ^ M_bad - 1 = 0 := by
    rcases hunram_all with h1 | h2
    · exact ⟨d₁, hquad_of d₁ (Or.inl rfl), sub_eq_zero.mpr
        (by simpa [d₁, Units.val_pow_eq_pow_val] using congrArg Units.val (h1 τ₀))⟩
    · exact ⟨d₂, hquad_of d₂ (Or.inr rfl), sub_eq_zero.mpr
        (by simpa [d₂, Units.val_pow_eq_pow_val] using congrArg Units.val (h2 τ₀))⟩
  let π : ℤ →+* ZMod ℓ := Int.castRingHom (ZMod ℓ)
  have hlin : (r.coeff 0 : ZMod ℓ) + (r.coeff 1 : ZMod ℓ) * u = 0 := by
    have hpow_eval : ((Polynomial.X ^ M_bad - 1 : Polynomial ℤ).map π).eval u = 0 := by
      simpa [π] using hpow
    have hf_eval : (f.map π).eval u = 0 := by simpa [f, π] using hquad
    have hrm : (r.map π).eval u = (r.coeff 0 : ZMod ℓ) + (r.coeff 1 : ZMod ℓ) * u := by
      conv_lhs =>
        rw [show r = Polynomial.C (r.coeff 0) + Polynomial.C (r.coeff 1) * Polynomial.X from hr_eq]
      simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_X,
        Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
      rfl
    have hdiv' : ((Polynomial.X ^ M_bad - 1 : Polynomial ℤ).map π).eval u =
        (f.map π).eval u * (((Polynomial.X ^ M_bad - 1 : Polynomial ℤ) /ₘ f).map π).eval u +
        (r.map π).eval u := by
      dsimp only [f, r]
      simpa only [Polynomial.map_add, Polynomial.map_mul, Polynomial.eval_add, Polynomial.eval_mul] using
        congrArg (fun p : Polynomial ℤ ↦ (p.map π).eval u) hdiv
    rw [hpow_eval, hf_eval, zero_mul, zero_add, hrm] at hdiv'
    exact hdiv'.symm
  have hN₀_zmod : (N₀ : ZMod ℓ) = 0 := by
    dsimp only [N₀]; push_cast
    linear_combination
      ((r.coeff 0 : ZMod ℓ) - (r.coeff 1 : ZMod ℓ) * u + (a : ZMod ℓ) * (r.coeff 1 : ZMod ℓ)) * hlin +
      (r.coeff 1 : ZMod ℓ) ^ 2 * hquad
  have hℓ_dvd_nat : ℓ ∣ N₀.natAbs := Int.natCast_dvd.mp ((ZMod.intCast_zmod_eq_zero_iff_dvd N₀ ℓ).mp hN₀_zmod)
  exact absurd (Nat.le_of_dvd (Int.natAbs_pos.mpr hN₀) hℓ_dvd_nat) (not_le_of_gt hN₀_lt_ℓ)

/-- **Serre's mod-`ℓ` surjectivity for non-integral `j`-invariant**:
if `j(E) ∉ ℤ`, then `galRepGL E ℓ b` is surjective onto `GL₂(𝔽_ℓ)` for all sufficiently large `ℓ`. -/
theorem serre_nonIntegral_j_surjective
    (hj : (E.toWeierstrassCurve ℚ).j.den ≠ 1) :
    ∃ B : ℕ, ∀ (ℓ : ℕ) [Fact ℓ.Prime], B < ℓ →
      ∀ (b : Module.Basis (Fin 2) (ZMod ℓ)
        (AddSubgroup.torsionBy ((E.toWeierstrassCurve ℚ) ⁄ (AlgebraicClosure ℚ)).toAffine.Point (ℓ : ℤ))),
        (galRepGL (E.toWeierstrassCurve ℚ) ℓ b).range = ⊤ := by
  let W := E.toWeierstrassCurve ℚ
  have : W.IsElliptic := E.isElliptic_of_charZero
  obtain ⟨B₁, hB₁⟩ := nonIntegral_j_sl2_or_borel W hj
  obtain ⟨B₂, hB₂⟩ := borel_bound_of_ellipticModel E
  refine ⟨max B₁ B₂, fun ℓ hℓ hB b ↦ ?_⟩
  rcases hB₁ ℓ (lt_of_le_of_lt (le_max_left _ _) hB) b with htop | hborel
  · exact htop
  · exact absurd hborel (hB₂ ℓ (lt_of_le_of_lt (le_max_right _ _) hB) b)

end BorelEllipticModel

end Kummer.Serre
