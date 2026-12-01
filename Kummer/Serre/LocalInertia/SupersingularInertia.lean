/-
Copyright (c) 2026 Kummer Formalisation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Kummer.Serre.LocalInertia.FormalGroupTorsion
import Mathlib.FieldTheory.Finite.Basic
import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Point.VariableChange
import TauCeti.AlgebraicGeometry.EllipticCurve.IntegralModel
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.RelativeFrobenius.Supersingular
import TauCeti.NumberTheory.LocalField.AlgebraicExtension.Basic

/-!
# Good supersingular inertia representation

For an elliptic curve `W / ℚ` with good supersingular reduction at an odd prime `p ≥ 3`,
the formal-group parameter of `W_min[p]` over the quadratic unramified extension `K₂ / ℚ_p`
identifies `W_min[p]` with `𝔽_{p^2}` and conjugates the local inertia representation into
the non-split Cartan subgroup via the level-2 tame Kummer character.

## Main results

* `Kummer.Serre.supersingular_inertia_level2_char`: the conjugated inertia representation
  equals the multiplication-matrix embedding of the residue of `χ_{p^2-1, p}(σ)`.
* `Kummer.Serre.supersingular_inertia_nonSplitCartan`: the local inertia image is conjugate
  to all of `nonSplitCartan p d hd`.
-/

public section

noncomputable section

namespace Kummer.Serre

open WeierstrassCurve IntermediateField ValuativeRel IsLocalRing IsDedekindDomain
open scoped Classical Pointwise

section NonSplitCartanMatrix

/-- Matrix of left multiplication by `x` in a `ZMod p`-basis `{b₀, 1}` satisfying `b₀² = d`. -/
lemma toMatrix_lmul_sq_eq {p : ℕ} {K : Type*} [CommRing K] [Algebra (ZMod p) K]
    (b_K : Module.Basis (Fin 2) (ZMod p) K) {d : ZMod p}
    (hb0_sq : (b_K 0) ^ 2 = algebraMap (ZMod p) K d) (hb1 : b_K 1 = 1) (x : K) :
    LinearMap.toMatrix b_K b_K (LinearMap.mulLeft (ZMod p) x) =
      !![b_K.repr x 1, b_K.repr x 0; d * b_K.repr x 0, b_K.repr x 1] := by
  let a := b_K.repr x 1
  let b := b_K.repr x 0
  have hx_eq : x = b • b_K 0 + a • b_K 1 := by
    have h := (b_K.sum_repr x).symm
    rwa [Fin.sum_univ_two] at h
  have hx0 : x * b_K 0 = a • b_K 0 + (d * b) • b_K 1 := by
    rw [hx_eq, hb1, Algebra.smul_def, Algebra.smul_def, mul_one]
    simp only [add_mul, mul_assoc, ← sq, hb0_sq, Algebra.smul_def, mul_one, map_mul]
    ring
  have hx1 : x * b_K 1 = b • b_K 0 + a • b_K 1 := by
    rw [hb1, mul_one, ← hb1]
    exact hx_eq
  ext i j
  rw [LinearMap.toMatrix_apply]
  fin_cases j
  · change (b_K.repr (x * b_K 0)) i = _
    rw [hx0, map_add, map_smul, map_smul, b_K.repr_self, b_K.repr_self]
    fin_cases i <;> simp [a, b]
  · change (b_K.repr (x * b_K 1)) i = _
    rw [hx1, map_add, map_smul, map_smul, b_K.repr_self, b_K.repr_self]
    fin_cases i <;> simp [a, b]

private lemma nonSplitCartan_matrix_of_mul {p : ℕ} [hp : Fact p.Prime] (hp3 : 3 ≤ p)
    (K : Type*) [Field K] [CharP K p] (hcard : Nat.card K = p ^ 2)
    (d : ZMod p) (hd : ¬ IsSquare d) :
    letI : Algebra (ZMod p) K := (ZMod.castHom (dvd_refl p) K).toAlgebra
    ∃ (b_K : Module.Basis (Fin 2) (ZMod p) K) (φ : K →+* Matrix (Fin 2) (Fin 2) (ZMod p)),
      (∀ x, φ x = LinearMap.toMatrix b_K b_K (LinearMap.mulLeft (ZMod p) x)) ∧
      Function.Injective φ ∧
      (∀ u : Kˣ, ∃ M ∈ nonSplitCartan p d hd, M.val = φ u.1) ∧
      (∀ M ∈ nonSplitCartan p d hd, ∃ u : Kˣ, M.val = φ u.1) := by
  let : Algebra (ZMod p) K := (ZMod.castHom (dvd_refl p) K).toAlgebra
  have : Finite K := Nat.finite_of_card_ne_zero (by rw [hcard]; exact pow_ne_zero 2 hp.out.ne_zero)
  have : Fintype K := Fintype.ofFinite K
  have hd0 : d ≠ 0 := fun h0 ↦ hd ⟨0, by simp [h0]⟩
  have hdp : d ^ (p - 1) = 1 :=
    congrArg Units.val (ZMod.card_units p ▸ pow_card_eq_one (x := Units.mk0 d hd0))
  have hcard_units : Nat.card Kˣ = p ^ 2 - 1 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_units, ← Nat.card_eq_fintype_card, hcard]
  obtain ⟨γ, hγ⟩ := IsCyclic.exists_generator (α := Kˣ)
  let u_d : Kˣ := Units.mk0 (algebraMap (ZMod p) K d)
    ((map_ne_zero_iff (algebraMap (ZMod p) K) (RingHom.injective _)).mpr hd0)
  obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp (hγ u_d)
  have hγ_pow : γ ^ (k * (p - 1 : ℕ)) = 1 := by
    rw [zpow_mul, hk, zpow_natCast]
    exact Units.ext (by simpa [u_d, ← map_pow] using congrArg (algebraMap (ZMod p) K) hdp)
  have hord_γ : orderOf γ = p ^ 2 - 1 := by
    rw [← hcard_units, orderOf_eq_card_of_forall_mem_zpowers hγ]
  have hdvd_ord : ((p ^ 2 - 1 : ℕ) : ℤ) ∣ k * (p - 1 : ℕ) :=
    hord_γ ▸ orderOf_dvd_iff_zpow_eq_one.mpr hγ_pow
  have hfact : ((p ^ 2 - 1 : ℕ) : ℤ) = ((p + 1 : ℕ) : ℤ) * ((p - 1 : ℕ) : ℤ) := by
    zify [Nat.one_le_pow 2 p hp.out.pos, hp.out.one_lt.le]; ring
  rw [hfact] at hdvd_ord
  have hdvd_p1 : ((p + 1 : ℕ) : ℤ) ∣ k :=
    (mul_dvd_mul_iff_right (by omega : (0 : ℤ) < (p - 1 : ℕ)).ne').mp hdvd_ord
  have h2_dvd_p1 : 2 ∣ p + 1 := by
    have hodd := hp.out.eq_two_or_odd.resolve_left (by omega)
    omega
  obtain ⟨m, hm⟩ := dvd_trans (Int.natCast_dvd_natCast.mpr h2_dvd_p1) hdvd_p1
  let δ : K := ((γ ^ m : Kˣ) : K)
  have hδ : δ ^ 2 = algebraMap (ZMod p) K d := by
    have h1 : ((γ ^ m : Kˣ) ^ 2 : Kˣ) = u_d := by
      rw [← zpow_natCast, ← zpow_mul, mul_comm m _, ← hm, hk]
    simpa [δ, u_d] using congrArg Units.val h1
  have hli : LinearIndependent (ZMod p) ![δ, (1 : K)] := by
    rw [Fintype.linearIndependent_iff]
    intro c hc i
    rw [Fin.sum_univ_two] at hc
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Algebra.smul_def, mul_one] at hc
    have hc0 : c 0 = 0 := by
      by_contra h0
      have hδ_eq : δ = algebraMap (ZMod p) K (-c 1 / c 0) := by
        apply mul_left_cancel₀ ((map_ne_zero_iff _ (RingHom.injective _)).mpr h0)
        rw [← map_mul, mul_div_cancel₀ _ h0, map_neg]
        linear_combination hc
      have hd_sq : d = (-c 1 / c 0) ^ 2 := (RingHom.injective (algebraMap (ZMod p) K)) <| by
        rw [← hδ, hδ_eq, map_pow]
      exact hd ⟨-c 1 / c 0, by rw [hd_sq, sq]⟩
    have hc1 : c 1 = 0 := (RingHom.injective (algebraMap (ZMod p) K)) <| by
      rw [hc0, map_zero, zero_mul, zero_add] at hc
      simpa using hc
    fin_cases i <;> assumption
  let b_K : Module.Basis (Fin 2) (ZMod p) K := Module.Basis.mk hli <| by
    rw [top_le_iff]
    let S := Submodule.span (ZMod p) (Set.range ![δ, (1 : K)])
    have hS_card : Nat.card S = p ^ 2 := by
      let bs := Module.Basis.span hli
      rw [Nat.card_congr (bs.repr.toEquiv.trans Finsupp.equivFunOnFinite),
        Nat.card_eq_fintype_card, Fintype.card_fun, ZMod.card, Fintype.card_fin]
    have := Fintype.ofFinite K
    have := Fintype.ofFinite S
    have hsurj := ((Fintype.bijective_iff_injective_and_card S.subtype).mpr
      ⟨Subtype.val_injective, by simp only [← Nat.card_eq_fintype_card, hS_card, hcard]⟩).2
    exact eq_top_iff.mpr fun x _ ↦ let ⟨y, hy⟩ := hsurj x; hy ▸ y.2
  have hb0 : b_K 0 = δ := by simp [b_K]
  have hb1 : b_K 1 = 1 := by simp [b_K]
  let φ : K →+* Matrix (Fin 2) (Fin 2) (ZMod p) :=
    (LinearMap.toMatrixAlgEquiv b_K).toRingHom.comp (Algebra.lmul (ZMod p) K).toRingHom
  have hφ_def : ∀ x, φ x = LinearMap.toMatrix b_K b_K (LinearMap.mulLeft (ZMod p) x) := fun _ ↦ rfl
  have hφ_inj : Function.Injective φ :=
    (LinearMap.toMatrixAlgEquiv b_K).injective.comp fun x y hxy ↦ by
      simpa using LinearMap.congr_fun hxy 1
  have hφ_formula : ∀ a b : ZMod p,
      φ (algebraMap (ZMod p) K a + algebraMap (ZMod p) K b * δ) = !![a, b; d * b, a] := by
    intro a b
    have hx : algebraMap (ZMod p) K a + algebraMap (ZMod p) K b * δ = b • b_K 0 + a • b_K 1 := by
      rw [hb0, hb1, Algebra.smul_def, Algebra.smul_def, mul_one, add_comm]
    rw [hφ_def, toMatrix_lmul_sq_eq b_K (hb0 ▸ hδ) hb1, hx, map_add, map_smul, map_smul,
      b_K.repr_self, b_K.repr_self]
    simp
  have hφ_mem : ∀ x : K, (φ x) 0 0 = (φ x) 1 1 ∧ (φ x) 1 0 = d * (φ x) 0 1 := fun x ↦ by
    rw [hφ_def, toMatrix_lmul_sq_eq b_K (hb0 ▸ hδ) hb1]
    simp
  refine ⟨b_K, φ, hφ_def, hφ_inj, fun u ↦ ?_, fun M hM ↦ ?_⟩
  · let M := Matrix.GeneralLinearGroup.mkOfDetNeZero (φ u.1) <| by
      rw [← isUnit_iff_ne_zero, ← Matrix.isUnit_iff_isUnit_det]
      exact u.isUnit.map φ
    refine ⟨M, (mem_nonSplitCartan_iff).mpr (hφ_mem u.1), rfl⟩
  · rw [mem_nonSplitCartan_iff] at hM
    let x : K := algebraMap (ZMod p) K (M.val 0 0) + algebraMap (ZMod p) K (M.val 0 1) * δ
    have hM_eq : M.val = φ x := by
      rw [hφ_formula]
      ext i j
      fin_cases i <;> fin_cases j <;> simp [hM.1, hM.2]
    have hx0 : x ≠ 0 := fun h0 ↦ by
      rw [h0, map_zero] at hM_eq
      exact M.det.ne_zero (by simpa using congrArg Matrix.det hM_eq)
    exact ⟨Units.mk0 x hx0, hM_eq⟩

end NonSplitCartanMatrix

section AdicResidueHom

private lemma inclusion_mem_adicCompletionIntegers {p : ℕ} [Fact p.Prime]
    (K₂ L : IntermediateField ℚ_[p] (AlgebraicClosure ℚ_[p]))
    [ValuativeRel K₂] [ValuativeExtension ℚ_[p] K₂]
    [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L]
    [ValuativeExtension ℚ_[p] L] (hKL : K₂ ≤ L) (x : 𝒪[K₂]) :
    ((IntermediateField.inclusion hKL (x : K₂) : L) :
      (TauCeti.maximalPrime L).adicCompletion L) ∈
      (TauCeti.maximalPrime L).adicCompletionIntegers L := by
  let u := TauCeti.maximalPrime L
  let f_alg : K₂ →ₐ[ℚ_[p]] L := IntermediateField.inclusion hKL
  let : Algebra K₂ L := f_alg.toAlgebra
  have hExt : ValuativeExtension K₂ L := f_alg.valuativeExtension
  rw [u.mem_adicCompletionIntegers (K := L), u.valuedAdicCompletion_eq_valuation',
    (TauCeti.isEquiv_valuation_maximalPrime L).le_one_iff_le_one,
    ← map_one (ValuativeRel.valuation L), ← (ValuativeRel.valuation L).vle_iff_le,
    ← map_one (algebraMap K₂ L)]
  exact hExt.vle_iff_vle.mpr <| by
    rw [(ValuativeRel.valuation K₂).vle_iff_le, map_one]
    exact (Valuation.mem_integer_iff _ _).mp x.2

private noncomputable def localFieldEmbeddedResHom {p : ℕ} [Fact p.Prime]
    (K₂ L : IntermediateField ℚ_[p] (AlgebraicClosure ℚ_[p]))
    [ValuativeRel K₂] [ValuativeExtension ℚ_[p] K₂]
    [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L]
    [ValuativeExtension ℚ_[p] L] (hKL : K₂ ≤ L) :
    𝓀[K₂] →+* ResidueField ((TauCeti.maximalPrime L).adicCompletionIntegers L) :=
  let u := TauCeti.maximalPrime L
  let F_u := u.adicCompletion L
  let O_u := u.adicCompletionIntegers L
  let f_alg : K₂ →ₐ[ℚ_[p]] L := IntermediateField.inclusion hKL
  letI : Algebra K₂ L := f_alg.toAlgebra
  have hExt : ValuativeExtension K₂ L := f_alg.valuativeExtension
  let f_ring : 𝒪[K₂] →+* O_u :=
    (((algebraMap L F_u).comp f_alg.toRingHom).comp (algebraMap 𝒪[K₂] K₂)).codRestrict O_u
      (inclusion_mem_adicCompletionIntegers K₂ L hKL)
  have : IsLocalHom f_ring := {
    map_nonunit := fun a ha ↦ by
      rw [HeightOneSpectrum.adicCompletionIntegers.isUnit_iff_valued_eq_one] at ha
      change Valued.v ((f_alg (a : K₂) : L) : u.adicCompletion L) = 1 at ha
      rw [u.valuedAdicCompletion_eq_valuation',
        (TauCeti.isEquiv_valuation_maximalPrime L).eq_one_iff_eq_one] at ha
      by_contra hnu
      rw [← mem_nonunits_iff, ← IsLocalRing.mem_maximalIdeal] at hnu
      have hlt_K2 : (a : K₂) <ᵥ (1 : K₂) := by
        have hv := (ValuativeRel.valuation K₂).mem_maximalIdeal_iff.mp hnu
        rwa [← map_one (ValuativeRel.valuation K₂), ← (ValuativeRel.valuation K₂).vlt_iff_lt] at hv
      have hlt_L : ValuativeRel.valuation L (f_alg (a : K₂)) < 1 := by
        rw [← map_one (ValuativeRel.valuation L), ← (ValuativeRel.valuation L).vlt_iff_lt,
          ← map_one (algebraMap K₂ L)]
        exact hExt.vlt_iff_vlt.mpr hlt_K2
      exact hlt_L.ne ha }
  IsLocalRing.ResidueField.map f_ring

private lemma localFieldEmbeddedResHom_residue {p : ℕ} [Fact p.Prime]
    (K₂ L : IntermediateField ℚ_[p] (AlgebraicClosure ℚ_[p]))
    [ValuativeRel K₂] [ValuativeExtension ℚ_[p] K₂]
    [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L]
    [ValuativeExtension ℚ_[p] L] (hKL : K₂ ≤ L) (z : 𝒪[K₂])
    (hz : algebraMap L ((TauCeti.maximalPrime L).adicCompletion L)
        (IntermediateField.inclusion hKL (z : K₂)) ∈
      (TauCeti.maximalPrime L).adicCompletionIntegers L) :
    localFieldEmbeddedResHom K₂ L hKL (residue 𝒪[K₂] z) =
      residue ((TauCeti.maximalPrime L).adicCompletionIntegers L) ⟨_, hz⟩ := by
  rw [localFieldEmbeddedResHom, IsLocalRing.ResidueField.map_residue]
  rfl

end AdicResidueHom

section UnramifiedQuadratic

/-- The residue field of `unramifiedExtension ℚ_[p] (AlgebraicClosure ℚ_[p]) 2` has cardinality `p^2`. -/
lemma natCard_residueField_unramified2 (p : ℕ) [Fact p.Prime]
    [ValuativeRel (TauCeti.unramifiedExtension ℚ_[p] (AlgebraicClosure ℚ_[p]) 2)]
    [TopologicalSpace (TauCeti.unramifiedExtension ℚ_[p] (AlgebraicClosure ℚ_[p]) 2)]
    [IsNonarchimedeanLocalField (TauCeti.unramifiedExtension ℚ_[p] (AlgebraicClosure ℚ_[p]) 2)]
    [ValuativeExtension ℚ_[p] (TauCeti.unramifiedExtension ℚ_[p] (AlgebraicClosure ℚ_[p]) 2)] :
    Nat.card 𝓀[TauCeti.unramifiedExtension ℚ_[p] (AlgebraicClosure ℚ_[p]) 2] = p ^ 2 := by
  let K₂ := TauCeti.unramifiedExtension ℚ_[p] (AlgebraicClosure ℚ_[p]) 2
  have : TauCeti.IsUnramified ℚ_[p] K₂ := TauCeti.isUnramified_unramifiedExtension
  rw [TauCeti.natCard_residueField ℚ_[p] K₂, _root_.Padic.natCard_residueField,
    TauCeti.IsUnramified.inertiaDegree_eq_finrank, TauCeti.finrank_unramifiedExtension (by decide)]

/-- For any field `k` of prime characteristic `p`, `p^2 - 1` is coprime to `ringChar k`. -/
lemma coprime_sq_sub_one_ringChar_padic (p : ℕ) [hp : Fact p.Prime] (k : Type*) [Field k] [CharP k p] :
    (p ^ 2 - 1).Coprime (ringChar k) := by
  rw [ringChar.eq k p, Nat.coprime_comm, hp.out.coprime_iff_not_dvd]
  intro hdvd
  have h1 : p ∣ 1 := (Nat.dvd_add_right hdvd).mp
    (by rw [Nat.sub_add_cancel (Nat.one_le_pow 2 p hp.out.pos)]; exact dvd_pow_self p two_ne_zero)
  exact hp.out.not_dvd_one h1

private def rootOfUnityUnramified2Int {p : ℕ} [hp : Fact p.Prime]
    [ValuativeRel (TauCeti.unramifiedExtension ℚ_[p] (AlgebraicClosure ℚ_[p]) 2)]
    (ζ : rootsOfUnity (p ^ 2 - 1) (AlgebraicClosure ℚ_[p])) :
    𝒪[TauCeti.unramifiedExtension ℚ_[p] (AlgebraicClosure ℚ_[p]) 2] :=
  let K₂ := TauCeti.unramifiedExtension ℚ_[p] (AlgebraicClosure ℚ_[p]) 2
  have hmem : ((ζ : (AlgebraicClosure ℚ_[p])ˣ) : AlgebraicClosure ℚ_[p]) ∈ K₂ := by
    dsimp only [K₂]
    rw [TauCeti.unramifiedExtension_eq_adjoin_setOf_pow_eq_one (by decide),
      _root_.Padic.natCard_residueField]
    exact IntermediateField.subset_adjoin _ _
      (congrArg Units.val ((mem_rootsOfUnity (p ^ 2 - 1) _).mp ζ.2))
  let zK : K₂ := ⟨_, hmem⟩
  have hint : zK ∈ 𝒪[K₂] := by
    rw [Valuation.mem_integer_iff]
    have hz_pow : zK ^ (p ^ 2 - 1) = 1 := Subtype.ext <| by
      simpa [zK] using congrArg Units.val ((mem_rootsOfUnity (p ^ 2 - 1) _).mp ζ.2)
    have hv_pow : ValuativeRel.valuation K₂ zK ^ (p ^ 2 - 1) = 1 := by
      rw [← map_pow, hz_pow, map_one]
    exact (pow_le_one_iff_of_nonneg (zero_le (a := ValuativeRel.valuation K₂ zK))
      (Nat.sub_ne_zero_of_lt (by nlinarith [hp.out.two_le]))).mp hv_pow.le
  ⟨zK, hint⟩

private def redRootUnramified2 {p : ℕ} [hp : Fact p.Prime]
    [ValuativeRel (TauCeti.unramifiedExtension ℚ_[p] (AlgebraicClosure ℚ_[p]) 2)]
    (ζ : rootsOfUnity (p ^ 2 - 1) (AlgebraicClosure ℚ_[p])) :
    𝓀[TauCeti.unramifiedExtension ℚ_[p] (AlgebraicClosure ℚ_[p]) 2]ˣ :=
  let K₂ := TauCeti.unramifiedExtension ℚ_[p] (AlgebraicClosure ℚ_[p]) 2
  let z := rootOfUnityUnramified2Int ζ
  Units.mk0 (residue 𝒪[K₂] z) <| by
    intro h0
    have hz_pow : z ^ (p ^ 2 - 1) = 1 := Subtype.ext <| Subtype.ext <| by
      simpa [z, rootOfUnityUnramified2Int] using
        congrArg Units.val ((mem_rootsOfUnity (p ^ 2 - 1) _).mp ζ.2)
    have h1 : (residue 𝒪[K₂] z) ^ (p ^ 2 - 1) = 1 := by rw [← map_pow, hz_pow, map_one]
    rw [h0, zero_pow (Nat.sub_ne_zero_of_lt (by nlinarith [hp.out.two_le]))] at h1
    exact zero_ne_one h1

private lemma redRootUnramified2_injective {p : ℕ} [hp : Fact p.Prime]
    [ValuativeRel (TauCeti.unramifiedExtension ℚ_[p] (AlgebraicClosure ℚ_[p]) 2)]
    [ValuativeExtension ℚ_[p] (TauCeti.unramifiedExtension ℚ_[p] (AlgebraicClosure ℚ_[p]) 2)] :
    Function.Injective (redRootUnramified2 (p := p)) := by
  let K₂ := TauCeti.unramifiedExtension ℚ_[p] (AlgebraicClosure ℚ_[p]) 2
  have : CharP 𝓀[K₂] p := charP_residueField_of_valuativeExtension K₂
  intro ζ₁ ζ₂ hζ
  have hres1 : residue 𝒪[K₂] (rootOfUnityUnramified2Int ζ₁) =
      residue 𝒪[K₂] (rootOfUnityUnramified2Int ζ₂) := congrArg Units.val hζ
  let η : 𝒪[K₂] := rootOfUnityUnramified2Int (ζ₁ / ζ₂)
  have hη_pow : η ^ (p ^ 2 - 1) = 1 := Subtype.ext <| Subtype.ext <| by
    simpa [η, rootOfUnityUnramified2Int] using
      congrArg Units.val ((mem_rootsOfUnity (p ^ 2 - 1) _).mp (ζ₁ / ζ₂).2)
  have hη_res1 : residue 𝒪[K₂] η = 1 := by
    apply mul_right_cancel₀ (redRootUnramified2 ζ₂).ne_zero
    dsimp only [redRootUnramified2]
    rw [Units.val_mk0, one_mul, ← map_mul]
    have hmul_eq : η * rootOfUnityUnramified2Int ζ₂ = rootOfUnityUnramified2Int ζ₁ := by
      apply Subtype.ext; apply Subtype.ext
      change (((ζ₁ / ζ₂ : rootsOfUnity (p ^ 2 - 1) (AlgebraicClosure ℚ_[p])) :
          (AlgebraicClosure ℚ_[p])ˣ) : AlgebraicClosure ℚ_[p]) *
        ((ζ₂ : (AlgebraicClosure ℚ_[p])ˣ) : AlgebraicClosure ℚ_[p]) = _
      dsimp only [rootOfUnityUnramified2Int]
      simp [div_mul_cancel₀ _ (Units.ne_zero _)]
    rw [hmul_eq, hres1]
  have hη1 : η = 1 := by
    by_contra hne1
    have hgeom : (η - 1) * (∑ i ∈ Finset.range (p ^ 2 - 1), η ^ i) = 0 := by
      rw [mul_geom_sum η (p ^ 2 - 1), hη_pow, sub_self]
    have hsum0 := (mul_eq_zero.mp hgeom).resolve_left (sub_ne_zero.mpr hne1)
    have hres_sum := congrArg (residue 𝒪[K₂]) hsum0
    simp only [map_sum, map_pow, hη_res1, one_pow, Finset.sum_const, Finset.card_range,
      nsmul_eq_mul, mul_one, map_zero, CharP.cast_eq_zero_iff 𝓀[K₂] p] at hres_sum
    have h1 : p ∣ 1 := (Nat.dvd_add_right hres_sum).mp
      (by rw [Nat.sub_add_cancel (Nat.one_le_pow 2 p hp.out.pos)]; exact dvd_pow_self p (by decide))
    exact hp.out.not_dvd_one h1
  have hdiv1 : ((ζ₁ : (AlgebraicClosure ℚ_[p])ˣ) : AlgebraicClosure ℚ_[p]) /
      ((ζ₂ : (AlgebraicClosure ℚ_[p])ˣ) : AlgebraicClosure ℚ_[p]) = 1 := by
    simpa [η, rootOfUnityUnramified2Int] using
      congrArg (fun x : 𝒪[K₂] ↦ ((x : K₂) : AlgebraicClosure ℚ_[p])) hη1
  exact Subtype.ext (Units.ext ((div_eq_one_iff_eq (Units.ne_zero _)).mp hdiv1))

end UnramifiedQuadratic

section SupersingularResidueBridge

private lemma supersingular_reduction_valuationSubring
    {p : ℕ} [hp : Fact p.Prime]
    (W_min : WeierstrassCurve ℚ_[p])
    (hss : W_min.HasGoodSupersingularReduction 𝒪[ℚ_[p]] p)
    (L : IntermediateField ℚ_[p] (AlgebraicClosure ℚ_[p]))
    [ValuativeRel L] [Algebra ℚ_[p] L] [ValuativeExtension ℚ_[p] L]
    [IsIntegral (ValuativeRel.valuation L).valuationSubring (W_min ⁄ L).toAffine]
    (hI_L : integralModel (ValuativeRel.valuation L).valuationSubring (W_min ⁄ L) =
      (integralModel 𝒪[ℚ_[p]] W_min).map (padicToValuationSubring L))
    (hΔ_unit : IsUnit (integralModel (ValuativeRel.valuation L).valuationSubring
      (W_min ⁄ L).toAffine).Δ) :
    ((integralModel (ValuativeRel.valuation L).valuationSubring (W_min ⁄ L).toAffine).map
      (residue (ValuativeRel.valuation L).valuationSubring)).IsSupersingular p := by
  have : IsMinimal 𝒪[ℚ_[p]] W_min := hss.toIsMinimal
  have hgood := hss.toHasGoodReduction
  let v_L := ValuativeRel.valuation L
  let φ_vL := padicToValuationSubring L
  have : IsLocalHom φ_vL := padicToValuationSubring_isLocalHom L
  let W_red_L := (integralModel v_L.valuationSubring (W_min ⁄ L).toAffine).map
    (residue v_L.valuationSubring)
  have : W_red_L.IsElliptic := W_red_L.isElliptic_iff.mpr <| by
    rw [WeierstrassCurve.map_Δ]
    exact hΔ_unit.map (residue v_L.valuationSubring)
  let _ : Algebra 𝓀[ℚ_[p]] (ResidueField v_L.valuationSubring) :=
    (IsLocalRing.ResidueField.map φ_vL).toAlgebra
  have : (W_min.reduction 𝒪[ℚ_[p]]).IsElliptic :=
    (hasGoodReduction_iff_isElliptic_reduction (R := 𝒪[ℚ_[p]])).mp hgood
  have hW_red_eq : W_red_L =
      (W_min.reduction 𝒪[ℚ_[p]]).baseChange (ResidueField v_L.valuationSubring) := by
    change (integralModel v_L.valuationSubring (W_min ⁄ L)).map (residue v_L.valuationSubring) = _
    rw [hI_L, WeierstrassCurve.map_map, WeierstrassCurve.baseChange, WeierstrassCurve.reduction,
      WeierstrassCurve.map_map]
    congr 1
  change W_red_L.IsSupersingular p
  rw [hW_red_eq, WeierstrassCurve.isSupersingular_baseChange_iff]
  exact hss.isSupersingular_reduction

private lemma torsion_eq_zero_of_isSupersingular {k : Type*} [Field k] [DecidableEq k]
    {p : ℕ} (W_k : WeierstrassCurve k) (hss_k : W_k.IsSupersingular p)
    (Q : W_k.toAffine.Point) (hQ : p • Q = 0) : Q = 0 := by
  let f_alg := Algebra.ofId k (AlgebraicClosure k)
  have hbase : W_k = W_k ⁄ k := by
    rw [WeierstrassCurve.baseChange, Algebra.algebraMap_self, WeierstrassCurve.map_id]
  let Q' : (W_k ⁄ k).toAffine.Point := pointCastEquiv hbase Q
  have hQ' : p • Q' = 0 := by
    change p • pointCastEquiv hbase Q = 0
    rw [← map_nsmul, hQ, map_zero]
  have hmapQ : Affine.Point.map (W' := W_k) f_alg Q' = 0 :=
    (WeierstrassCurve.isSupersingular_iff_forall.mp hss_k) _ <| by
      rw [← map_nsmul, hQ', map_zero]
  have hQ0 : Q' = 0 := Affine.Point.map_injective (W' := W_k) f_alg (hmapQ.trans (map_zero _).symm)
  exact (pointCastEquiv hbase).injective (hQ0.trans (map_zero _).symm)

private lemma supersingular_all_torsion_mem_kerReduction
    {p : ℕ} [hp : Fact p.Prime]
    (W_min : WeierstrassCurve ℚ_[p])
    (hss : W_min.HasGoodSupersingularReduction 𝒪[ℚ_[p]] p)
    (L : IntermediateField ℚ_[p] (AlgebraicClosure ℚ_[p]))
    [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L] [ValuativeExtension ℚ_[p] L]
    (h_cu_eq : ((integralModel 𝒪[ℚ_[p]] W_min).map (padicToCompletionInt L)) ⁄
        ((TauCeti.maximalPrime L).adicCompletion L) =
      ((W_min ⁄ L) ⁄ ((TauCeti.maximalPrime L).adicCompletion L)))
    [(((integralModel 𝒪[ℚ_[p]] W_min).map (padicToCompletionInt L)) ⁄
        ((TauCeti.maximalPrime L).adicCompletion L)).IsElliptic] :
    ∀ P : AddSubgroup.torsionBy (W_min ⁄ L).toAffine.Point (p : ℤ),
      pointCastEquiv h_cu_eq.symm (pointToCompletion W_min L P.1) ∈
        ((integralModel 𝒪[ℚ_[p]] W_min).map (padicToCompletionInt L)).kerReduction
          (TauCeti.maximalPrime L) := by
  have : W_min.IsElliptic := hss.isElliptic
  have : IsMinimal 𝒪[ℚ_[p]] W_min := hss.toIsMinimal
  have hgood := hss.toHasGoodReduction
  let v_L := ValuativeRel.valuation L
  have : IsIntegral v_L.valuationSubring (W_min ⁄ L).toAffine :=
    isIntegral_baseChange_valuationSubring W_min hgood L
  have : FaithfulSMul v_L.valuationSubring L := ⟨fun h ↦ Subtype.ext <| by
    have h1 := h 1
    rw [Algebra.smul_def, Algebra.smul_def, mul_one, mul_one] at h1
    exact h1⟩
  obtain ⟨hI_L, hΔ_unit⟩ := integralModel_valuationSubring_baseChange W_min hgood L
  have : (integralModel v_L.valuationSubring (W_min ⁄ L).toAffine).IsElliptic := ⟨hΔ_unit⟩
  let W_red_L := (integralModel v_L.valuationSubring (W_min ⁄ L).toAffine).map
    (residue v_L.valuationSubring)
  have : W_red_L.IsElliptic := W_red_L.isElliptic_iff.mpr <| by
    rw [WeierstrassCurve.map_Δ]
    exact hΔ_unit.map (residue v_L.valuationSubring)
  have hW_red_ss : W_red_L.IsSupersingular p :=
    supersingular_reduction_valuationSubring W_min hss L hI_L hΔ_unit
  intro P
  have hred0 : Affine.Point.reductionHom v_L P.1 = 0 :=
    torsion_eq_zero_of_isSupersingular W_red_L hW_red_ss (Affine.Point.reductionHom v_L P.1) <| by
      rw [← natCast_zsmul, ← map_zsmul, show (p : ℤ) • P.1 = 0 from P.2, map_zero]
  rw [Affine.Point.reductionHom_eq_zero_iff] at hred0
  exact point_mem_kerReduction_of_eq_zero_or_valuation_lt_one W_min L inferInstance h_cu_eq P.1 hred0

private lemma finiteField_pow_natCard {k : Type*} [Field k] [Finite k] (x : k) :
    x ^ Nat.card k = x := by
  let := Fintype.ofFinite k
  rw [Nat.card_eq_fintype_card]
  exact FiniteField.pow_card x

private lemma addMonoidHom_bijective_of_card_eq {A B : Type*}
    [AddCommGroup A] [AddCommGroup B] [Finite A] [Finite B]
    (f : A →+ B) (hf : Function.Injective f) (hcard : Nat.card A = Nat.card B) :
    Function.Bijective f := by
  let := Fintype.ofFinite A
  let := Fintype.ofFinite B
  exact (Fintype.bijective_iff_injective_and_card f).mpr
    ⟨hf, by simp only [← Nat.card_eq_fintype_card, hcard]⟩

private lemma surj_of_pow_card_eq_le {k₁ k₂ : Type*} [Field k₁] [Field k₂] [Finite k₁]
    (f : k₁ →+* k₂) {q : ℕ} (hq2 : 2 ≤ q) (hk₁ : Nat.card k₁ = q) :
    ∀ z : k₂, z ^ q = z → ∃ y : k₁, f y = z := by
  intro z hz
  classical
  let := Fintype.ofFinite k₁
  let P : Polynomial k₂ := Polynomial.X ^ q - Polynomial.X
  have hP0 : P ≠ 0 := Polynomial.X_pow_sub_X_ne_zero (by omega)
  have hdeg : P.natDegree ≤ q := by
    refine (Polynomial.natDegree_sub_le _ _).trans ?_
    simp [Polynomial.natDegree_X]
    omega
  let s : Finset k₂ := (Finset.univ : Finset k₁).image f
  have hs_sub : s ⊆ P.roots.toFinset := by
    intro w hw
    obtain ⟨y, _, rfl⟩ := Finset.mem_image.mp hw
    have hy : (f y) ^ q = f y := by rw [← map_pow, ← hk₁, finiteField_pow_natCard y]
    simp [P, hP0, hy]
  have hs_card : s.card = q := by
    rw [Finset.card_image_of_injective _ f.injective, Finset.card_univ,
      ← Nat.card_eq_fintype_card, hk₁]
  have hroots_card : P.roots.toFinset.card ≤ s.card := by
    rw [hs_card]
    exact (Multiset.toFinset_card_le _).trans ((Polynomial.card_roots' P).trans hdeg)
  have heq : s = P.roots.toFinset := Finset.eq_of_subset_of_card_le hs_sub hroots_card
  have hz_mem : z ∈ s := by
    rw [heq]
    simp [P, hP0, hz]
  obtain ⟨y, _, hy⟩ := Finset.mem_image.mp hz_mem
  exact ⟨y, hy⟩

private lemma factor_addMonoidHom_through_K2
    {k₁ k₂ T_L : Type*} [Field k₁] [Finite k₁] [Field k₂]
    [AddCommGroup T_L] [Finite T_L]
    (embedK2 : k₁ →+* k₂) {q : ℕ} (hq2 : 2 ≤ q)
    (hcard_k1 : Nat.card k₁ = q) (hT_L_card : Nat.card T_L = q)
    (fRes_T : T_L →+ k₂)
    (hfRes_inj : Function.Injective fRes_T)
    (hfRes_pow : ∀ P : T_L, fRes_T P ^ q = fRes_T P) :
    ∃ e_res : T_L ≃+ k₁,
      ∀ P : T_L, embedK2 (e_res P) = fRes_T P := by
  have hembed_inj : Function.Injective embedK2 := embedK2.injective
  have hfRes_in_range : ∀ P : T_L, ∃ y : k₁, embedK2 y = fRes_T P := fun P ↦
    surj_of_pow_card_eq_le embedK2 hq2 hcard_k1 (fRes_T P) (hfRes_pow P)
  let ψ_K2_add : T_L →+ k₁ :=
    { toFun := fun P ↦ (hfRes_in_range P).choose
      map_zero' := hembed_inj <| by
        rw [(hfRes_in_range 0).choose_spec, map_zero, map_zero]
      map_add' := fun P Q ↦ hembed_inj <| by
        have hPQ := (hfRes_in_range (P + Q)).choose_spec
        have hP := (hfRes_in_range P).choose_spec
        have hQ := (hfRes_in_range Q).choose_spec
        rw [hPQ, map_add, map_add, hP, hQ] }
  have hψ_inj : Function.Injective ψ_K2_add := fun P Q hPQ ↦
    hfRes_inj ((hfRes_in_range P).choose_spec.symm.trans
      ((congrArg embedK2 hPQ).trans (hfRes_in_range Q).choose_spec))
  have hψ_bij : Function.Bijective ψ_K2_add :=
    addMonoidHom_bijective_of_card_eq ψ_K2_add hψ_inj (hT_L_card.trans hcard_k1.symm)
  exact ⟨AddEquiv.ofBijective ψ_K2_add hψ_bij, fun P ↦ (hfRes_in_range P).choose_spec⟩

private lemma residue_eq_of_eq {F : Type*} [Field F] (O : ValuationSubring F)
    {a b : F} (ha : a ∈ O) (hb : b ∈ O) (h : a = b) :
    residue O ⟨a, ha⟩ = residue O ⟨b, hb⟩ :=
  congrArg (residue O) (Subtype.ext h)

private lemma residue_eq_mul_of_eq {F : Type*} [Field F] (O : ValuationSubring F)
    {a b c : F} (ha : a ∈ O) (hb : b ∈ O) (hc : c ∈ O) (h : a = b * c) :
    residue O ⟨a, ha⟩ = residue O ⟨b, hb⟩ * residue O ⟨c, hc⟩ := by
  rw [← map_mul]
  exact congrArg (residue O) (Subtype.ext h)

private lemma supersingular_varpi_ratio
    {p : ℕ} [hp : Fact p.Prime]
    (K₂ L : IntermediateField ℚ_[p] (AlgebraicClosure ℚ_[p]))
    [Normal ℚ_[p] L] [ValuativeRel K₂] (hKL : K₂ ≤ L)
    (a_q : 𝒪[ℚ_[p]]) (ha_unit : IsUnit a_q)
    (ϖ₀ : AlgebraicClosure ℚ_[p])
    (hϖ₀ : ϖ₀ ^ (p ^ 2 - 1) = algebraMap ℚ_[p] (AlgebraicClosure ℚ_[p]) (-(p : ℚ_[p]) / (a_q : ℚ_[p])))
    (hϖ₀L : ϖ₀ ∈ L)
    (σ : Field.absoluteGaloisGroup ℚ_[p]) (hσ : σ ∈ TauCeti.inertiaSubgroup ℚ_[p])
    (z : 𝒪[K₂]) (hcop : (p ^ 2 - 1).Coprime (ringChar 𝓀[ℚ_[p]]))
    (hz : (z : AlgebraicClosure ℚ_[p]) =
      ((TauCeti.inertiaKummerCharacter ℚ_[p] (p ^ 2 - 1) hcop
        (Units.mk0 (p : ℚ_[p]) (Nat.cast_ne_zero.mpr hp.out.ne_zero))
        ⟨σ, hσ⟩ : (AlgebraicClosure ℚ_[p])ˣ) : AlgebraicClosure ℚ_[p])) :
    ((σ : Gal(AlgebraicClosure ℚ_[p] / ℚ_[p])).restrictNormal L) ⟨ϖ₀, hϖ₀L⟩ / ⟨ϖ₀, hϖ₀L⟩ =
      IntermediateField.inclusion hKL (z : K₂) := by
  have : CharP 𝓀[ℚ_[p]] p := charP_residueField_of_valuativeExtension ℚ_[p]
  have ha0 : (a_q : ℚ_[p]) ≠ 0 :=
    (FaithfulSMul.algebraMap_injective 𝒪[ℚ_[p]] ℚ_[p]).ne ha_unit.ne_zero
  have hp0_q : (p : ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr hp.out.ne_zero
  let r₀_u : ℚ_[p]ˣ := Units.mk0 (-(p : ℚ_[p]) / (a_q : ℚ_[p]))
    (div_ne_zero (neg_ne_zero.mpr hp0_q) ha0)
  have hr₀_unif : TauCeti.IsUniformizer ℚ_[p] r₀_u := isUniformizer_padic_div_unit a_q ha_unit
  have hp_unif : TauCeti.IsUniformizer ℚ_[p] (Units.mk0 (p : ℚ_[p]) hp0_q) :=
    TauCeti.Padic.isUniformizer_natCast_self p
  have hχ_eq : TauCeti.inertiaKummerCharacter ℚ_[p] (p ^ 2 - 1) hcop r₀_u ⟨σ, hσ⟩ =
      TauCeti.inertiaKummerCharacter ℚ_[p] (p ^ 2 - 1) hcop (Units.mk0 (p : ℚ_[p]) hp0_q) ⟨σ, hσ⟩ := by
    rw [TauCeti.inertiaKummerCharacter_eq_of_isUniformizer hr₀_unif hp_unif]
  apply L.val.injective
  let σg : Gal(AlgebraicClosure ℚ_[p] / ℚ_[p]) := σ
  have h1 := AlgEquiv.restrictNormal_commutes σg L ⟨ϖ₀, hϖ₀L⟩
  change (algebraMap L (AlgebraicClosure ℚ_[p])) ((σg.restrictNormal L) ⟨ϖ₀, hϖ₀L⟩) / ϖ₀ =
    (z : AlgebraicClosure ℚ_[p])
  rw [h1, hz, ← hχ_eq]
  exact (TauCeti.coe_inertiaKummerCharacter_apply (K := ℚ_[p]) (m := p ^ 2 - 1)
    (hm := hcop) (a := r₀_u) hσ hϖ₀).symm

private lemma supersingular_residue_mul_eq
    {F : Type*} [Field F] (O : ValuationSubring F) {k : Type*} [Field k]
    (embed : k →+* ResidueField O)
    (r_z r_P r_σP : k) (z_u t_u t_σu w_u : F)
    (hz_mem : z_u ∈ O) (ht_mem : t_u ∈ O) (htσ_mem : t_σu ∈ O) (hw_mem : w_u ∈ O)
    (hembed_z : embed r_z = residue O ⟨z_u, hz_mem⟩)
    (hres_P : embed r_P = residue O ⟨t_u, ht_mem⟩)
    (hres_σP : embed r_σP = residue O ⟨t_σu, htσ_mem⟩)
    (htσ_eq : t_σu = z_u * w_u)
    (hw_res : residue O ⟨w_u, hw_mem⟩ = residue O ⟨t_u, ht_mem⟩) :
    r_σP = r_z * r_P := by
  apply embed.injective
  rw [map_mul, hres_σP, hembed_z, hres_P, ← hw_res]
  exact residue_eq_mul_of_eq O htσ_mem hz_mem hw_mem htσ_eq

private lemma supersingular_galois_action_on_res
    {p : ℕ} [hp : Fact p.Prime]
    (W_min : WeierstrassCurve ℚ_[p])
    (K₂ L : IntermediateField ℚ_[p] (AlgebraicClosure ℚ_[p]))
    [FiniteDimensional ℚ_[p] L] [Normal ℚ_[p] L]
    [ValuativeRel K₂] [TopologicalSpace K₂] [IsNonarchimedeanLocalField K₂]
    [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L] [ValuativeExtension ℚ_[p] L]
    (hKL : K₂ ≤ L)
    (ϖ₀ : AlgebraicClosure ℚ_[p]) (hϖ₀L : ϖ₀ ∈ L)
    (hϖ_u_ne : algebraMap L ((TauCeti.maximalPrime L).adicCompletion L) ⟨ϖ₀, hϖ₀L⟩ ≠ 0)
    (σ : Field.absoluteGaloisGroup ℚ_[p]) (hσ : σ ∈ TauCeti.inertiaSubgroup ℚ_[p])
    (z : 𝒪[K₂])
    (hratio_L : ((σ : Gal(AlgebraicClosure ℚ_[p] / ℚ_[p])).restrictNormal L) ⟨ϖ₀, hϖ₀L⟩ /
        ⟨ϖ₀, hϖ₀L⟩ = IntermediateField.inclusion hKL (z : K₂))
    (embedK2 : 𝓀[K₂] →+* ResidueField ((TauCeti.maximalPrime L).adicCompletionIntegers L))
    (hembed_z : ∀ hmem : algebraMap L ((TauCeti.maximalPrime L).adicCompletion L)
        (IntermediateField.inclusion hKL (z : K₂)) ∈
      (TauCeti.maximalPrime L).adicCompletionIntegers L,
      embedK2 (residue 𝒪[K₂] z) =
        residue ((TauCeti.maximalPrime L).adicCompletionIntegers L) ⟨_, hmem⟩)
    (hz_mem : algebraMap L ((TauCeti.maximalPrime L).adicCompletion L)
      (IntermediateField.inclusion hKL (z : K₂)) ∈
      (TauCeti.maximalPrime L).adicCompletionIntegers L)
    (e_res : AddSubgroup.torsionBy (W_min ⁄ L).toAffine.Point (p : ℤ) ≃+ 𝓀[K₂])
    (he_res_val : ∀ P : AddSubgroup.torsionBy (W_min ⁄ L).toAffine.Point (p : ℤ), P ≠ 0 →
      ∃ hle, embedK2 (e_res P) =
        residue ((TauCeti.maximalPrime L).adicCompletionIntegers L)
          ⟨algebraMap L ((TauCeti.maximalPrime L).adicCompletion L) (-P.1.xCoord / P.1.yCoord) /
            algebraMap L ((TauCeti.maximalPrime L).adicCompletion L) ⟨ϖ₀, hϖ₀L⟩, hle⟩)
    (P : AddSubgroup.torsionBy (W_min ⁄ L).toAffine.Point (p : ℤ)) :
    e_res (torsionLinearEquivOfAlgEquiv W_min p
      ((σ : Gal(AlgebraicClosure ℚ_[p] / ℚ_[p])).restrictNormal L) P) =
      residue 𝒪[K₂] z * e_res P := by
  let σg : Gal(AlgebraicClosure ℚ_[p] / ℚ_[p]) := σ
  by_cases hP0 : P = 0
  · subst hP0
    rw [map_zero, map_zero, mul_zero]
  let σP := torsionLinearEquivOfAlgEquiv W_min p (σg.restrictNormal L) P
  have hσP_ne : σP ≠ 0 := fun h0 ↦
    hP0 ((torsionLinearEquivOfAlgEquiv W_min p (σg.restrictNormal L)).injective (h0.trans (map_zero _).symm))
  obtain ⟨hle_P, hres_P⟩ := he_res_val P hP0
  obtain ⟨hle_σP, hres_σP⟩ := he_res_val σP hσP_ne
  let u := TauCeti.maximalPrime L
  let F_u := u.adicCompletion L
  let O_u := u.adicCompletionIntegers L
  let ϖ_L : L := ⟨ϖ₀, hϖ₀L⟩
  let t_L : L := -P.1.xCoord / P.1.yCoord
  have hx : σP.1.xCoord = (σg.restrictNormal L) P.1.xCoord := by
    change (Affine.Point.map (σg.restrictNormal L).toAlgHom P.1).xCoord = _
    rw [Affine.Point.xCoord_map]; rfl
  have hy : σP.1.yCoord = (σg.restrictNormal L) P.1.yCoord := by
    change (Affine.Point.map (σg.restrictNormal L).toAlgHom P.1).yCoord = _
    rw [Affine.Point.yCoord_map]; rfl
  have hσP_t : -σP.1.xCoord / σP.1.yCoord = (σg.restrictNormal L) t_L := by
    dsimp only [t_L]
    rw [hx, hy, ← map_neg, ← map_div₀]
  have hdiv_le : ValuativeRel.valuation L (t_L / ϖ_L) ≤ 1 := by
    rw [← (TauCeti.isEquiv_valuation_maximalPrime L).le_one_iff_le_one]
    change u.valuation L (t_L / ϖ_L) ≤ 1
    rw [← u.valuedAdicCompletion_eq_valuation']
    change Valued.v (algebraMap L F_u (t_L / ϖ_L)) ≤ 1
    rw [map_div₀]
    exact (u.mem_adicCompletionIntegers (K := L)).mp hle_P
  have hdiv_eq_L : (σg.restrictNormal L) t_L / ϖ_L =
      IntermediateField.inclusion hKL (z : K₂) * (σg.restrictNormal L) (t_L / ϖ_L) := by
    have hϖ_ne_L : ϖ_L ≠ 0 := fun h0 ↦ hϖ_u_ne (by change algebraMap L F_u ϖ_L = 0; rw [h0, map_zero])
    have hσϖ_ne_L : (σg.restrictNormal L) ϖ_L ≠ 0 := fun h0 ↦
      hϖ_ne_L ((σg.restrictNormal L).injective (h0.trans (map_zero _).symm))
    have hσ_div : (σg.restrictNormal L) (t_L / ϖ_L) =
        (σg.restrictNormal L) t_L / (σg.restrictNormal L) ϖ_L := map_div₀ _ t_L ϖ_L
    rw [← hratio_L, hσ_div, div_mul_div_comm, mul_comm ((σg.restrictNormal L) ϖ_L),
      mul_div_mul_right _ _ hσϖ_ne_L]
  have hw_mem : algebraMap L F_u ((σg.restrictNormal L) (t_L / ϖ_L)) ∈ O_u := by
    rw [u.mem_adicCompletionIntegers (K := L)]
    change Valued.v ((((σg.restrictNormal L) (t_L / ϖ_L) : L) : F_u)) ≤ 1
    rw [u.valuedAdicCompletion_eq_valuation',
      (TauCeti.isEquiv_valuation_maximalPrime L).le_one_iff_le_one,
      valuation_restrictNormal_eq]
    exact hdiv_le
  have hdiv_mem_t : algebraMap L F_u (t_L / ϖ_L) ∈ O_u := by
    rw [u.mem_adicCompletionIntegers (K := L)]
    change Valued.v (((t_L / ϖ_L : L) : F_u)) ≤ 1
    rw [u.valuedAdicCompletion_eq_valuation',
      (TauCeti.isEquiv_valuation_maximalPrime L).le_one_iff_le_one]
    exact hdiv_le
  have htσ_eq : algebraMap L F_u (-σP.1.xCoord / σP.1.yCoord) / algebraMap L F_u ϖ_L =
      algebraMap L F_u (IntermediateField.inclusion hKL (z : K₂)) *
        algebraMap L F_u ((σg.restrictNormal L) (t_L / ϖ_L)) := by
    rw [hσP_t, ← map_div₀ (algebraMap L F_u), ← map_mul, hdiv_eq_L]
  have hw_res : residue O_u ⟨algebraMap L F_u ((σg.restrictNormal L) (t_L / ϖ_L)), hw_mem⟩ =
      residue O_u ⟨algebraMap L F_u (-P.1.xCoord / P.1.yCoord) / algebraMap L F_u ϖ_L, hle_P⟩ :=
    (ringEquiv_adicCompletion_isLocal_residue L hσ hdiv_le).trans
      (residue_eq_of_eq O_u hdiv_mem_t hle_P (map_div₀ (algebraMap L F_u) t_L ϖ_L))
  exact supersingular_residue_mul_eq O_u embedK2 (residue 𝒪[K₂] z) (e_res P) (e_res σP)
    _ _ _ _ hz_mem hle_P hle_σP hw_mem (hembed_z hz_mem) hres_P hres_σP htσ_eq hw_res

private lemma supersingular_res_equiv_abstract
    {A : Type*} [CommRing A] [IsDedekindDomain A]
    {F : Type*} [Field F] [Algebra A F] [IsFractionRing A F] [DecidableEq F]
    (u : HeightOneSpectrum A) [CharZero (u.adicCompletion F)] {p : ℕ} [hp : Fact p.Prime]
    (W_F : WeierstrassCurve F)
    (C_u : WeierstrassCurve (u.adicCompletionIntegers F))
    [(C_u ⁄ (u.adicCompletion F)).IsElliptic]
    (h_cu_eq : C_u ⁄ (u.adicCompletion F) = W_F ⁄ (u.adicCompletion F))
    (f_comp : W_F.toAffine.Point →+ (W_F ⁄ (u.adicCompletion F)).toAffine.Point)
    (hf_inj : Function.Injective f_comp)
    (hf_x : ∀ P, (f_comp P).xCoord = algebraMap F (u.adicCompletion F) P.xCoord)
    (hf_y : ∀ P, (f_comp P).yCoord = algebraMap F (u.adicCompletion F) P.yCoord)
    (hT_ker : ∀ P : AddSubgroup.torsionBy W_F.toAffine.Point (p : ℤ),
      pointCastEquiv h_cu_eq.symm (f_comp P.1) ∈ C_u.kerReduction u)
    (hT_card : Nat.card (AddSubgroup.torsionBy W_F.toAffine.Point (p : ℤ)) = p ^ 2)
    (hdvd_u : ∀ k < p ^ 2, (p : u.adicCompletionIntegers F) ∣
      PowerSeries.coeff k ((formalGroup C_u).nsmulSeries p))
    (a_u : u.adicCompletionIntegers F) (ha_unit : IsUnit a_u)
    (ha_eq_u : PowerSeries.coeff (p ^ 2) ((formalGroup C_u).nsmulSeries p) = a_u)
    (ϖ_u : u.adicCompletion F) (hϖ_ne : ϖ_u ≠ 0) (hϖ_lt : Valued.v ϖ_u < 1)
    (hϖ_eq : ϖ_u ^ (p ^ 2 - 1) = -(p : u.adicCompletion F) / (a_u : u.adicCompletion F))
    {k : Type*} [Field k] (embedK2 : k →+* ResidueField (u.adicCompletionIntegers F))
    (hcard_k : Nat.card k = p ^ 2) :
    ∃ e_res_add : AddSubgroup.torsionBy W_F.toAffine.Point (p : ℤ) ≃+ k,
      ∀ P : AddSubgroup.torsionBy W_F.toAffine.Point (p : ℤ), P ≠ 0 →
        ∃ hle, embedK2 (e_res_add P) =
          residue (u.adicCompletionIntegers F)
            ⟨algebraMap F (u.adicCompletion F) (-P.1.xCoord / P.1.yCoord) / ϖ_u, hle⟩ := by
  have hq2 : 2 ≤ p ^ 2 := by have := hp.out.two_le; nlinarith
  let F_u := u.adicCompletion F
  let O_u := u.adicCompletionIntegers F
  let T_L := AddSubgroup.torsionBy W_F.toAffine.Point (p : ℤ)
  have : Finite T_L :=
    Nat.finite_of_card_ne_zero (by rw [hT_card]; exact pow_ne_zero 2 hp.out.ne_zero)
  let toKer : T_L →+ C_u.kerReduction u :=
    (((pointCastEquiv h_cu_eq.symm).toAddMonoidHom.comp f_comp).comp
      T_L.subtype).codRestrict (C_u.kerReduction u) hT_ker
  let toFG : T_L →+ C_u.FormalGroupPoint (maximalIdeal O_u) :=
    (C_u.formalPointAddEquivKerReduction u).symm.toAddMonoidHom.comp toKer
  have htoFG_inj : Function.Injective toFG := by
    intro P Q hPQ
    apply Subtype.ext
    apply hf_inj
    apply (pointCastEquiv h_cu_eq.symm).injective
    exact congrArg Subtype.val ((C_u.formalPointAddEquivKerReduction u).symm.injective hPQ)
  have hH_tor : ∀ P ∈ toFG.range, p • P = 0 := by
    rintro _ ⟨Q, rfl⟩
    have hQ0 : p • Q = 0 := Subtype.ext <| by
      rw [AddSubgroup.coe_nsmul, AddSubgroup.coe_zero, ← natCast_zsmul]
      exact Q.2
    exact (map_nsmul toFG p Q).symm.trans ((congrArg toFG hQ0).trans (map_zero toFG))
  obtain ⟨hH_le, hfRes_inj, hfRes_pow⟩ := formalGroup_torsion_param_residue_props u C_u hq2
    (Nat.cast_ne_zero.mpr hp.out.ne_zero) hdvd_u ha_unit ha_eq_u
    ϖ_u hϖ_ne hϖ_lt hϖ_eq toFG.range hH_tor
  let fRes := formalParamResidueHom u C_u ϖ_u hϖ_ne hϖ_lt toFG.range hH_le
  let fRes_T : T_L →+ ResidueField O_u := fRes.comp toFG.rangeRestrict
  have hfRes_T_inj : Function.Injective fRes_T := fun P Q hPQ ↦
    htoFG_inj (congrArg Subtype.val (hfRes_inj hPQ))
  have hfRes_T_pow : ∀ P : T_L, fRes_T P ^ (p ^ 2) = fRes_T P := fun P ↦
    hfRes_pow (toFG.rangeRestrict P)
  have : Finite k := Nat.finite_of_card_ne_zero (by rw [hcard_k]; exact pow_ne_zero 2 hp.out.ne_zero)
  obtain ⟨e_res_add, he_res⟩ := factor_addMonoidHom_through_K2 embedK2 hq2 hcard_k hT_card fRes_T
    hfRes_T_inj hfRes_T_pow
  refine ⟨e_res_add, fun P _ ↦ ?_⟩
  have ht_P : ((toFG P : O_u) : F_u) = algebraMap F F_u (-P.1.xCoord / P.1.yCoord) := by
    have h1 := coe_formalPointAddEquivKerReduction_symm_eq_neg_xCoord_div_yCoord u C_u
      ⟨pointCastEquiv h_cu_eq.symm (f_comp P.1), hT_ker P⟩
    have hx : (pointCastEquiv h_cu_eq.symm (f_comp P.1)).xCoord = algebraMap F F_u P.1.xCoord := by
      rw [xCoord_pointCastEquiv, hf_x]
    have hy : (pointCastEquiv h_cu_eq.symm (f_comp P.1)).yCoord = algebraMap F F_u P.1.yCoord := by
      rw [yCoord_pointCastEquiv, hf_y]
    have hfg_P : toFG P = (C_u.formalPointAddEquivKerReduction u).symm
        ⟨pointCastEquiv h_cu_eq.symm (f_comp P.1), hT_ker P⟩ := rfl
    rw [hfg_P, h1, hx, hy, ← map_neg, ← map_div₀]
  have hle : algebraMap F F_u (-P.1.xCoord / P.1.yCoord) / ϖ_u ∈ O_u := by
    rw [u.mem_adicCompletionIntegers (K := F), map_div₀, ← ht_P]
    exact div_le_one_of_le₀ (hH_le (toFG P) ⟨P, rfl⟩) (zero_le (a := Valued.v ϖ_u))
  refine ⟨hle, ?_⟩
  change embedK2 (e_res_add P) = _
  rw [he_res P]
  change formalParamResidueHom u C_u ϖ_u hϖ_ne hϖ_lt toFG.range hH_le (toFG.rangeRestrict P) = _
  rw [formalParamResidueHom_apply]
  exact residue_eq_of_eq O_u _ hle (by rw [show (toFG.rangeRestrict P).1 = toFG P from rfl, ht_P])

private lemma supersingular_inertia_res_equiv_of_minimal
    {p : ℕ} [hp : Fact p.Prime]
    (W_min : WeierstrassCurve ℚ_[p])
    (hss : W_min.HasGoodSupersingularReduction 𝒪[ℚ_[p]] p)
    (L : IntermediateField ℚ_[p] (AlgebraicClosure ℚ_[p]))
    [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L] [ValuativeExtension ℚ_[p] L]
    {k : Type*} [Field k]
    (embedK2 : k →+* ResidueField ((TauCeti.maximalPrime L).adicCompletionIntegers L))
    (hcard_k : Nat.card k = p ^ 2)
    (hT_L_card : Nat.card (AddSubgroup.torsionBy (W_min ⁄ L).toAffine.Point (p : ℤ)) = p ^ 2)
    (a_q : 𝒪[ℚ_[p]]) (ha_unit : IsUnit a_q)
    (ha_eq : PowerSeries.coeff (p ^ 2)
      ((formalGroup (W_min.integralModel 𝒪[ℚ_[p]])).nsmulSeries p) = a_q)
    (hh : (formalGroup ((W_min.integralModel 𝒪[ℚ_[p]]).map (residue 𝒪[ℚ_[p]]))).height p = 2)
    (ϖ₀ : AlgebraicClosure ℚ_[p])
    (hϖ₀ : ϖ₀ ^ (p ^ 2 - 1) = algebraMap ℚ_[p] (AlgebraicClosure ℚ_[p]) (-(p : ℚ_[p]) / (a_q : ℚ_[p])))
    (hϖ₀L : ϖ₀ ∈ L) :
    ∃ e_res_add : AddSubgroup.torsionBy (W_min ⁄ L).toAffine.Point (p : ℤ) ≃+ k,
      algebraMap L ((TauCeti.maximalPrime L).adicCompletion L) ⟨ϖ₀, hϖ₀L⟩ ≠ 0 ∧
      ∀ P : AddSubgroup.torsionBy (W_min ⁄ L).toAffine.Point (p : ℤ), P ≠ 0 →
        ∃ hle, embedK2 (e_res_add P) =
          residue ((TauCeti.maximalPrime L).adicCompletionIntegers L)
            ⟨algebraMap L ((TauCeti.maximalPrime L).adicCompletion L) (-P.1.xCoord / P.1.yCoord) /
              algebraMap L ((TauCeti.maximalPrime L).adicCompletion L) ⟨ϖ₀, hϖ₀L⟩, hle⟩ := by
  let C_min := integralModel 𝒪[ℚ_[p]] W_min
  have : W_min.IsElliptic := hss.isElliptic
  have : IsMinimal 𝒪[ℚ_[p]] W_min := hss.toIsMinimal
  have hgood := hss.toHasGoodReduction
  have : (C_min.map (residue 𝒪[ℚ_[p]])).IsElliptic :=
    (hasGoodReduction_iff_isElliptic_reduction (R := 𝒪[ℚ_[p]])).mp hgood
  let u := TauCeti.maximalPrime L
  let F_u := u.adicCompletion L
  let φ_u := padicToCompletionInt L
  let C_u := C_min.map φ_u
  have h_cu_eq := padicToCompletionInt_baseChange_eq W_min L
  have : (W_min ⁄ L).IsElliptic := by rw [baseChange]; infer_instance
  have : (C_u ⁄ F_u).IsElliptic := by rw [h_cu_eq, baseChange]; infer_instance
  have hT_L_ker := supersingular_all_torsion_mem_kerReduction W_min hss L h_cu_eq
  let ϖ_u : F_u := algebraMap L F_u ⟨ϖ₀, hϖ₀L⟩
  have hϖ_props := padic_uniformizer_root_props L
    (Nat.sub_pos_of_lt (Nat.one_lt_pow two_ne_zero hp.out.one_lt)) a_q ha_unit ϖ₀ hϖ₀ hϖ₀L
  have hdvd_u := (coeff_nsmulSeries_props_of_height_eq_ringHom φ_u C_min hh).1
  have ha_eq_u : PowerSeries.coeff (p ^ 2) ((formalGroup C_u).nsmulSeries p) = φ_u a_q :=
    coeff_nsmulSeries_map_eq φ_u C_min (p ^ 2) p a_q ha_eq
  have hres := supersingular_res_equiv_abstract u (W_min ⁄ L) C_u h_cu_eq
    (pointToCompletion W_min L) (pointToCompletion_injective W_min L)
    (fun P ↦ xCoord_pointToCompletion W_min L P) (fun P ↦ yCoord_pointToCompletion W_min L P)
    hT_L_ker hT_L_card hdvd_u (φ_u a_q) (ha_unit.map φ_u) ha_eq_u
    ϖ_u hϖ_props.2.1 hϖ_props.2.2 hϖ_props.1 embedK2 hcard_k
  exact ⟨hres.choose, hϖ_props.2.1, hres.choose_spec⟩

private lemma supersingular_inertia_res_equiv
    (W : WeierstrassCurve ℚ) [W.IsElliptic]
    {p : ℕ} [hp : Fact p.Prime]
    (ι : AlgebraicClosure ℚ →ₐ[ℚ] AlgebraicClosure ℚ_[p])
    (hss : ((W.baseChange ℚ_[p]).minimal 𝒪[ℚ_[p]]).HasGoodSupersingularReduction 𝒪[ℚ_[p]] p)
    (K₂ L : IntermediateField ℚ_[p] (AlgebraicClosure ℚ_[p]))
    [ValuativeRel K₂] [TopologicalSpace K₂] [IsNonarchimedeanLocalField K₂] [ValuativeExtension ℚ_[p] K₂]
    [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L] [ValuativeExtension ℚ_[p] L]
    (hKL : K₂ ≤ L) (hcard_K2 : Nat.card 𝓀[K₂] = p ^ 2)
    (a_q : 𝒪[ℚ_[p]]) (ha_unit : IsUnit a_q)
    (ha_eq : PowerSeries.coeff (p ^ 2)
      ((formalGroup ((W.baseChange ℚ_[p]).minimal 𝒪[ℚ_[p]] |>.integralModel 𝒪[ℚ_[p]])).nsmulSeries p) = a_q)
    (hh : (formalGroup (((W.baseChange ℚ_[p]).minimal 𝒪[ℚ_[p]] |>.integralModel 𝒪[ℚ_[p]]).map
      (residue 𝒪[ℚ_[p]]))).height p = 2)
    (ϖ₀ : AlgebraicClosure ℚ_[p])
    (hϖ₀ : ϖ₀ ^ (p ^ 2 - 1) = algebraMap ℚ_[p] (AlgebraicClosure ℚ_[p]) (-(p : ℚ_[p]) / (a_q : ℚ_[p])))
    (hϖ₀L : ϖ₀ ∈ L)
    (hsplit : TorsionSplits ((W.baseChange ℚ_[p]).minimal 𝒪[ℚ_[p]]) L) :
    let W_min := (W.baseChange ℚ_[p]).minimal 𝒪[ℚ_[p]]
    ∃ e_res_add : AddSubgroup.torsionBy (W_min ⁄ L).toAffine.Point (p : ℤ) ≃+ 𝓀[K₂],
      algebraMap L ((TauCeti.maximalPrime L).adicCompletion L) ⟨ϖ₀, hϖ₀L⟩ ≠ 0 ∧
      ∀ P : AddSubgroup.torsionBy (W_min ⁄ L).toAffine.Point (p : ℤ), P ≠ 0 →
        ∃ hle, localFieldEmbeddedResHom K₂ L hKL (e_res_add P) =
          residue ((TauCeti.maximalPrime L).adicCompletionIntegers L)
            ⟨algebraMap L ((TauCeti.maximalPrime L).adicCompletion L) (-P.1.xCoord / P.1.yCoord) /
              algebraMap L ((TauCeti.maximalPrime L).adicCompletion L) ⟨ϖ₀, hϖ₀L⟩, hle⟩ := by
  let W_min := (W.baseChange ℚ_[p]).minimal 𝒪[ℚ_[p]]
  have : W_min.IsElliptic := hss.isElliptic
  have hT_L_card : Nat.card (AddSubgroup.torsionBy (W_min ⁄ L).toAffine.Point (p : ℤ)) = p ^ 2 := by
    have : (W_min ⁄ L).IsElliptic := by rw [baseChange]; infer_instance
    rw [Nat.card_congr (localTorsionEquiv W p ι L hsplit).toEquiv.symm]
    simpa [Int.natAbs_natCast] using (W ⁄ (AlgebraicClosure ℚ)).natCard_torsionBy (n := (p : ℤ))
      (mod_cast hp.out.ne_zero)
  exact supersingular_inertia_res_equiv_of_minimal W_min hss L
    (localFieldEmbeddedResHom K₂ L hKL) hcard_K2 hT_L_card
    a_q ha_unit ha_eq hh ϖ₀ hϖ₀ hϖ₀L

private lemma isUnit_residue_of_pow_sub_one_eq_one {p : ℕ} [hp : Fact p.Prime]
    (K₂ : IntermediateField ℚ_[p] (AlgebraicClosure ℚ_[p]))
    [ValuativeRel K₂] [TopologicalSpace K₂] [IsNonarchimedeanLocalField K₂]
    (z : 𝒪[K₂]) (hz_pow1 : ((z : K₂) : AlgebraicClosure ℚ_[p]) ^ (p ^ 2 - 1) = 1) :
    IsUnit (residue 𝒪[K₂] z) := by
  by_contra h0
  have hz_eq0 : residue 𝒪[K₂] z = 0 := by
    rwa [isUnit_iff_ne_zero, not_not] at h0
  have hz_in_m : z ∈ maximalIdeal 𝒪[K₂] := (residue_eq_zero_iff z).mp hz_eq0
  have hlt : ValuativeRel.valuation K₂ (z : K₂) < 1 := by
    rw [← map_one (ValuativeRel.valuation K₂), ← (ValuativeRel.valuation K₂).vlt_iff_lt]
    have hv := (ValuativeRel.valuation K₂).mem_maximalIdeal_iff.mp hz_in_m
    rwa [← map_one (ValuativeRel.valuation K₂), ← (ValuativeRel.valuation K₂).vlt_iff_lt] at hv
  have hz_pow1_K2 : (z : K₂) ^ (p ^ 2 - 1) = 1 :=
    K₂.val.injective (by simpa [map_pow, map_one] using hz_pow1)
  have hlt_pow : ValuativeRel.valuation K₂ ((z : K₂) ^ (p ^ 2 - 1)) < 1 := by
    rw [map_pow]
    exact pow_lt_one₀ (zero_le (a := ValuativeRel.valuation K₂ (z : K₂))) hlt
      (Nat.sub_ne_zero_of_lt (Nat.one_lt_pow two_ne_zero hp.out.one_lt))
  rw [hz_pow1_K2, map_one] at hlt_pow
  exact lt_irrefl 1 hlt_pow

end SupersingularResidueBridge

section SupersingularInertiaMain

private lemma toMatrix_map_conj {R V₁ V₂ : Type*} [CommRing R]
    [AddCommGroup V₁] [Module R V₁] [AddCommGroup V₂] [Module R V₂]
    (e : V₁ ≃ₗ[R] V₂) (b₂ : Module.Basis (Fin 2) R V₂)
    (f : V₁ →ₗ[R] V₁) (g : V₂ →ₗ[R] V₂)
    (hfg : ∀ x, e (f x) = g (e x)) :
    LinearMap.toMatrix (b₂.map e.symm) (b₂.map e.symm) f = LinearMap.toMatrix b₂ b₂ g := by
  ext i j
  rw [LinearMap.toMatrix_apply, LinearMap.toMatrix_apply, Module.Basis.map_repr,
    LinearEquiv.trans_apply, LinearEquiv.symm_symm, Module.Basis.map_apply, hfg,
    e.apply_symm_apply]

private lemma supersingular_inertia_level2_char_of_splitting (W : WeierstrassCurve ℚ) [W.IsElliptic]
    (p : ℕ) [hp : Fact p.Prime] (hp3 : 3 ≤ p)
    (d : ZMod p) (hd : ¬ IsSquare d)
    (ι : AlgebraicClosure ℚ →ₐ[ℚ] AlgebraicClosure ℚ_[p])
    (hss : ((W.baseChange ℚ_[p]).minimal 𝒪[ℚ_[p]]).HasGoodSupersingularReduction 𝒪[ℚ_[p]] p)
    (b : Module.Basis (Fin 2) (ZMod p)
      (AddSubgroup.torsionBy (W ⁄ (AlgebraicClosure ℚ)).toAffine.Point (p : ℤ)))
    (K₂ : IntermediateField ℚ_[p] (AlgebraicClosure ℚ_[p]))
    [ValuativeRel K₂] [TopologicalSpace K₂] [IsNonarchimedeanLocalField K₂] [ValuativeExtension ℚ_[p] K₂]
    (hcard_K2 : Nat.card 𝓀[K₂] = p ^ 2)
    (a_q : 𝒪[ℚ_[p]]) (ha_unit : IsUnit a_q)
    (ha_eq : PowerSeries.coeff (p ^ 2)
      ((formalGroup ((W.baseChange ℚ_[p]).minimal 𝒪[ℚ_[p]] |>.integralModel 𝒪[ℚ_[p]])).nsmulSeries p) = a_q)
    (_hdvd_min : ∀ k < p ^ 2, (p : 𝒪[ℚ_[p]]) ∣
      PowerSeries.coeff k
        ((formalGroup ((W.baseChange ℚ_[p]).minimal 𝒪[ℚ_[p]] |>.integralModel 𝒪[ℚ_[p]])).nsmulSeries p))
    (hh : (formalGroup (((W.baseChange ℚ_[p]).minimal 𝒪[ℚ_[p]] |>.integralModel 𝒪[ℚ_[p]]).map
      (residue 𝒪[ℚ_[p]]))).height p = 2)
    (ϖ₀ : AlgebraicClosure ℚ_[p])
    (hϖ₀ : ϖ₀ ^ (p ^ 2 - 1) = algebraMap ℚ_[p] (AlgebraicClosure ℚ_[p]) (-(p : ℚ_[p]) / (a_q : ℚ_[p])))
    (L : IntermediateField ℚ_[p] (AlgebraicClosure ℚ_[p]))
    [hfin : FiniteDimensional ℚ_[p] L] [hnorm : Normal ℚ_[p] L]
    [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L] [ValuativeExtension ℚ_[p] L]
    (hϖ₀L : ϖ₀ ∈ L)
    (hKL : K₂ ≤ L)
    (hsplit : TorsionSplits ((W.baseChange ℚ_[p]).minimal 𝒪[ℚ_[p]]) L) :
    ∃ (g : GL (Fin 2) (ZMod p)) (φ : 𝓀[K₂] →+* Matrix (Fin 2) (Fin 2) (ZMod p)),
      Function.Injective φ ∧
      (∀ u : 𝓀[K₂]ˣ, ∃ M ∈ nonSplitCartan p d hd, M.val = φ u.1) ∧
      (∀ M ∈ nonSplitCartan p d hd, ∃ u : 𝓀[K₂]ˣ, M.val = φ u.1) ∧
      (∀ (σ : Field.absoluteGaloisGroup ℚ_[p]) (hσ : σ ∈ TauCeti.inertiaSubgroup ℚ_[p])
        (z : 𝒪[K₂]) (hcop : (p ^ 2 - 1).Coprime (ringChar 𝓀[ℚ_[p]])),
        (z : AlgebraicClosure ℚ_[p]) =
          ((TauCeti.inertiaKummerCharacter ℚ_[p] (p ^ 2 - 1) hcop
            (Units.mk0 (p : ℚ_[p]) (Nat.cast_ne_zero.mpr hp.out.ne_zero))
            ⟨σ, hσ⟩ : (AlgebraicClosure ℚ_[p])ˣ) : AlgebraicClosure ℚ_[p]) →
        g * localGalRepGL W p b ι σ * g⁻¹ ∈ nonSplitCartan p d hd ∧
        (g * localGalRepGL W p b ι σ * g⁻¹).val = φ (residue 𝒪[K₂] z)) := by
  have : CharP 𝓀[K₂] p := charP_residueField_of_valuativeExtension K₂
  have : Finite 𝓀[K₂] :=
    Nat.finite_of_card_ne_zero (by rw [hcard_K2]; exact pow_ne_zero 2 hp.out.ne_zero)
  let W_min := (W.baseChange ℚ_[p]).minimal 𝒪[ℚ_[p]]
  have : W_min.IsElliptic := hss.isElliptic
  let T_L := AddSubgroup.torsionBy (W_min ⁄ L).toAffine.Point (p : ℤ)
  obtain ⟨e_res_add, hϖ_u_ne, he_res_val⟩ :=
    supersingular_inertia_res_equiv W ι hss K₂ L hKL hcard_K2 a_q ha_unit ha_eq hh ϖ₀ hϖ₀ hϖ₀L hsplit
  let : Algebra (ZMod p) 𝓀[K₂] := (ZMod.castHom (dvd_refl p) 𝓀[K₂]).toAlgebra
  let e_res : T_L ≃ₗ[ZMod p] 𝓀[K₂] := addEquivToZModLinearEquiv e_res_add
  obtain ⟨b_K2, φ_mat, hφ_def, hφ_inj, hφ_units, hφ_surj⟩ :=
    nonSplitCartan_matrix_of_mul hp3 𝓀[K₂] hcard_K2 d hd
  let b_L : Module.Basis (Fin 2) (ZMod p) T_L := b_K2.map e_res.symm
  obtain ⟨g, hg⟩ := localGalRepGL_eq_conj_toMatrix (ι := ι) L hsplit b b_L
  refine ⟨g, φ_mat, hφ_inj, hφ_units, hφ_surj, fun σ hσ z hcop hz ↦ ?_⟩
  have hratio_L := supersingular_varpi_ratio K₂ L hKL a_q ha_unit ϖ₀ hϖ₀ hϖ₀L σ hσ z hcop hz
  have hσ_res : ∀ P : T_L,
      e_res (torsionLinearEquivOfAlgEquiv W_min p
        ((σ : Gal(AlgebraicClosure ℚ_[p] / ℚ_[p])).restrictNormal L) P) =
        residue 𝒪[K₂] z * e_res P :=
    supersingular_galois_action_on_res W_min K₂ L hKL ϖ₀ hϖ₀L hϖ_u_ne σ hσ z hratio_L
      (localFieldEmbeddedResHom K₂ L hKL) (localFieldEmbeddedResHom_residue K₂ L hKL z)
      (inclusion_mem_adicCompletionIntegers K₂ L hKL z) e_res.toAddEquiv he_res_val
  have hmat : LinearMap.toMatrix b_L b_L
      (torsionLinearEquivOfAlgEquiv W_min p ((σ : Gal(AlgebraicClosure ℚ_[p] / ℚ_[p])).restrictNormal L)).toLinearMap =
      φ_mat (residue 𝒪[K₂] z) := by
    rw [hφ_def]
    exact toMatrix_map_conj e_res b_K2 _ _ hσ_res
  have hconj := (hg σ).trans hmat
  have hz_pow1 : ((z : K₂) : AlgebraicClosure ℚ_[p]) ^ (p ^ 2 - 1) = 1 := by
    rw [hz]
    exact congrArg Units.val ((mem_rootsOfUnity (p ^ 2 - 1) _).mp
      (TauCeti.inertiaKummerCharacter ℚ_[p] (p ^ 2 - 1) hcop
        (Units.mk0 (p : ℚ_[p]) (Nat.cast_ne_zero.mpr hp.out.ne_zero)) ⟨σ, hσ⟩).2)
  have hu_mem : IsUnit (residue 𝒪[K₂] z) :=
    isUnit_residue_of_pow_sub_one_eq_one K₂ z hz_pow1
  obtain ⟨M, hM_nsc, hM_eq⟩ := hφ_units hu_mem.unit
  have hGL_eq : g * localGalRepGL W p b ι σ * g⁻¹ = M := Units.ext (hconj.trans hM_eq.symm)
  exact ⟨hGL_eq ▸ hM_nsc, hconj⟩

theorem supersingular_inertia_level2_char (W : WeierstrassCurve ℚ) [W.IsElliptic]
    (p : ℕ) [hp : Fact p.Prime] (hp3 : 3 ≤ p)
    (d : ZMod p) (hd : ¬ IsSquare d)
    (ι : AlgebraicClosure ℚ →ₐ[ℚ] AlgebraicClosure ℚ_[p])
    (hss : ((W.baseChange ℚ_[p]).minimal 𝒪[ℚ_[p]]).HasGoodSupersingularReduction 𝒪[ℚ_[p]] p)
    (b : Module.Basis (Fin 2) (ZMod p)
      (AddSubgroup.torsionBy (W ⁄ (AlgebraicClosure ℚ)).toAffine.Point (p : ℤ)))
    [ValuativeRel (TauCeti.unramifiedExtension ℚ_[p] (AlgebraicClosure ℚ_[p]) 2)]
    [TopologicalSpace (TauCeti.unramifiedExtension ℚ_[p] (AlgebraicClosure ℚ_[p]) 2)]
    [IsNonarchimedeanLocalField (TauCeti.unramifiedExtension ℚ_[p] (AlgebraicClosure ℚ_[p]) 2)]
    [ValuativeExtension ℚ_[p] (TauCeti.unramifiedExtension ℚ_[p] (AlgebraicClosure ℚ_[p]) 2)] :
    let K₂ := TauCeti.unramifiedExtension ℚ_[p] (AlgebraicClosure ℚ_[p]) 2
    ∃ (g : GL (Fin 2) (ZMod p)) (φ : 𝓀[K₂] →+* Matrix (Fin 2) (Fin 2) (ZMod p)),
      Function.Injective φ ∧
      (∀ u : 𝓀[K₂]ˣ, ∃ M ∈ nonSplitCartan p d hd, M.val = φ u.1) ∧
      (∀ M ∈ nonSplitCartan p d hd, ∃ u : 𝓀[K₂]ˣ, M.val = φ u.1) ∧
      (∀ (σ : Field.absoluteGaloisGroup ℚ_[p]) (hσ : σ ∈ TauCeti.inertiaSubgroup ℚ_[p])
        (z : 𝒪[K₂]) (hcop : (p ^ 2 - 1).Coprime (ringChar 𝓀[ℚ_[p]])),
        (z : AlgebraicClosure ℚ_[p]) =
          ((TauCeti.inertiaKummerCharacter ℚ_[p] (p ^ 2 - 1) hcop
            (Units.mk0 (p : ℚ_[p]) (Nat.cast_ne_zero.mpr hp.out.ne_zero))
            ⟨σ, hσ⟩ : (AlgebraicClosure ℚ_[p])ˣ) : AlgebraicClosure ℚ_[p]) →
        g * localGalRepGL W p b ι σ * g⁻¹ ∈ nonSplitCartan p d hd ∧
        (g * localGalRepGL W p b ι σ * g⁻¹).val = φ (residue 𝒪[K₂] z)) := by
  let K₂ := TauCeti.unramifiedExtension ℚ_[p] (AlgebraicClosure ℚ_[p]) 2
  have hcard_K2 : Nat.card 𝓀[K₂] = p ^ 2 := natCard_residueField_unramified2 p
  obtain ⟨ζ₂, hζ₂⟩ := TauCeti.exists_isPrimitiveRoot_natCard_pow_sub_one
    (K := ℚ_[p]) (Ω := AlgebraicClosure ℚ_[p]) (f := 2) (by decide)
  have hK2_eq : K₂ = ℚ_[p]⟮ζ₂⟯ := TauCeti.unramifiedExtension_eq_adjoin_simple (by decide) hζ₂
  let W_min := (W.baseChange ℚ_[p]).minimal 𝒪[ℚ_[p]]
  let C_min := integralModel 𝒪[ℚ_[p]] W_min
  have : W_min.IsElliptic := hss.isElliptic
  have : IsMinimal 𝒪[ℚ_[p]] W_min := hss.toIsMinimal
  have hgood := hss.toHasGoodReduction
  have : (C_min.map (residue 𝒪[ℚ_[p]])).IsElliptic :=
    (hasGoodReduction_iff_isElliptic_reduction (R := 𝒪[ℚ_[p]])).mp hgood
  have : (W_min.reduction 𝒪[ℚ_[p]]).IsElliptic :=
    (hasGoodReduction_iff_isElliptic_reduction (R := 𝒪[ℚ_[p]])).mp hgood
  have : CharP 𝓀[ℚ_[p]] p := charP_residueField_of_valuativeExtension ℚ_[p]
  have hh : (formalGroup (C_min.map (residue 𝒪[ℚ_[p]]))).height p = 2 := by
    change (formalGroup (W_min.reduction 𝒪[ℚ_[p]])).height p = 2
    rw [← WeierstrassCurve.isSupersingular_iff_height_formalGroup_eq_two]
    exact hss.isSupersingular_reduction
  obtain ⟨hdvd_min, ha_unit⟩ := coeff_nsmulSeries_props_of_height_eq C_min hh
  set a_q : 𝒪[ℚ_[p]] := PowerSeries.coeff (p ^ 2) ((formalGroup C_min).nsmulSeries p)
  obtain ⟨ϖ₀, hϖ₀⟩ := IsAlgClosed.exists_pow_nat_eq
    (algebraMap ℚ_[p] (AlgebraicClosure ℚ_[p]) (-(p : ℚ_[p]) / (a_q : ℚ_[p])))
    (Nat.sub_pos_of_lt (Nat.one_lt_pow two_ne_zero hp.out.one_lt))
  obtain ⟨L, hfin, hnorm, hS_mem, hsplit⟩ := exists_normal_finiteDimensional_splitting W_min {ϖ₀, ζ₂}
  have hϖ₀L : ϖ₀ ∈ L := hS_mem ϖ₀ (Finset.mem_insert_self _ _)
  have hKL : K₂ ≤ L := by
    rw [hK2_eq, IntermediateField.adjoin_simple_le_iff]
    exact hS_mem ζ₂ (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
  have _ := hfin
  have _ := hnorm
  let _ := TauCeti.finiteIntermediateFieldValuativeRel ℚ_[p] (AlgebraicClosure ℚ_[p]) L
  let _ := TauCeti.finiteIntermediateFieldTopology ℚ_[p] (AlgebraicClosure ℚ_[p]) L
  have := TauCeti.finiteIntermediateField_valuativeExtension ℚ_[p] (AlgebraicClosure ℚ_[p]) L
  have := TauCeti.finiteIntermediateField_isNonarchimedeanLocalField ℚ_[p] (AlgebraicClosure ℚ_[p]) L
  exact supersingular_inertia_level2_char_of_splitting W p hp3 d hd ι hss b K₂ hcard_K2 a_q
    (by simpa [a_q] using ha_unit) rfl (by simpa using hdvd_min) hh ϖ₀ hϖ₀ L hϖ₀L hKL hsplit

theorem supersingular_inertia_nonSplitCartan (W : WeierstrassCurve ℚ) [W.IsElliptic]
    (p : ℕ) [hp : Fact p.Prime] (hp3 : 3 ≤ p)
    (d : ZMod p) (hd : ¬ IsSquare d)
    (ι : AlgebraicClosure ℚ →ₐ[ℚ] AlgebraicClosure ℚ_[p])
    (hss : ((W.baseChange ℚ_[p]).minimal 𝒪[ℚ_[p]]).HasGoodSupersingularReduction 𝒪[ℚ_[p]] p)
    (b : Module.Basis (Fin 2) (ZMod p)
      (AddSubgroup.torsionBy (W ⁄ (AlgebraicClosure ℚ)).toAffine.Point (p : ℤ))) :
    ∃ g : GL (Fin 2) (ZMod p),
      (∀ σ ∈ TauCeti.inertiaSubgroup ℚ_[p],
        g * localGalRepGL W p b ι σ * g⁻¹ ∈ nonSplitCartan p d hd) ∧
      (∀ M ∈ nonSplitCartan p d hd,
        ∃ σ ∈ TauCeti.inertiaSubgroup ℚ_[p], g * localGalRepGL W p b ι σ * g⁻¹ = M) := by
  let K₂ := TauCeti.unramifiedExtension ℚ_[p] (AlgebraicClosure ℚ_[p]) 2
  let := TauCeti.finiteIntermediateFieldValuativeRel ℚ_[p] (AlgebraicClosure ℚ_[p]) K₂
  let := TauCeti.finiteIntermediateFieldTopology ℚ_[p] (AlgebraicClosure ℚ_[p]) K₂
  have := TauCeti.finiteIntermediateField_valuativeExtension ℚ_[p] (AlgebraicClosure ℚ_[p]) K₂
  have := TauCeti.finiteIntermediateField_isNonarchimedeanLocalField ℚ_[p] (AlgebraicClosure ℚ_[p]) K₂
  have hcard_K2 : Nat.card 𝓀[K₂] = p ^ 2 := natCard_residueField_unramified2 p
  have : CharP 𝓀[ℚ_[p]] p := charP_residueField_of_valuativeExtension ℚ_[p]
  have hcop : (p ^ 2 - 1).Coprime (ringChar 𝓀[ℚ_[p]]) :=
    coprime_sq_sub_one_ringChar_padic p 𝓀[ℚ_[p]]
  let π_p : ℚ_[p]ˣ := Units.mk0 (p : ℚ_[p]) (Nat.cast_ne_zero.mpr hp.out.ne_zero)
  obtain ⟨g, _, _, _, hφ_surj, hchar⟩ := supersingular_inertia_level2_char W p hp3 d hd ι hss b
  refine ⟨g, fun σ hσ ↦ (hchar σ hσ
    (rootOfUnityUnramified2Int (TauCeti.inertiaKummerCharacter ℚ_[p] (p ^ 2 - 1) hcop π_p ⟨σ, hσ⟩))
    hcop rfl).1, fun M hM ↦ ?_⟩
  obtain ⟨u, huM⟩ := hφ_surj M hM
  obtain ⟨ζ₂, hζ₂⟩ := TauCeti.exists_isPrimitiveRoot_natCard_pow_sub_one
    (K := ℚ_[p]) (Ω := AlgebraicClosure ℚ_[p]) (f := 2) (by decide)
  have hζ₂' : IsPrimitiveRoot ζ₂ (p ^ 2 - 1) := by
    simpa [_root_.Padic.natCard_residueField] using hζ₂
  have : NeZero (p ^ 2 - 1) := ⟨Nat.sub_ne_zero_of_lt (by nlinarith [hp.out.two_le])⟩
  have hcard_roots : Nat.card (rootsOfUnity (p ^ 2 - 1) (AlgebraicClosure ℚ_[p])) = p ^ 2 - 1 :=
    hζ₂'.card_rootsOfUnity
  have : Finite 𝓀[K₂] := Nat.finite_of_card_ne_zero (by rw [hcard_K2]; exact pow_ne_zero 2 hp.out.ne_zero)
  have : Fintype 𝓀[K₂] := Fintype.ofFinite 𝓀[K₂]
  have hcard_K2_units : Nat.card 𝓀[K₂]ˣ = p ^ 2 - 1 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_units, ← Nat.card_eq_fintype_card, hcard_K2]
  have := Fintype.ofFinite (rootsOfUnity (p ^ 2 - 1) (AlgebraicClosure ℚ_[p]))
  have := Fintype.ofFinite 𝓀[K₂]ˣ
  have hred_surj : Function.Surjective (redRootUnramified2 (p := p)) :=
    ((Fintype.bijective_iff_injective_and_card (redRootUnramified2 (p := p))).mpr
      ⟨redRootUnramified2_injective,
        by rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card, hcard_roots, hcard_K2_units]⟩).2
  obtain ⟨ζ, hζ⟩ := hred_surj u
  obtain ⟨⟨σ, hσ⟩, hσζ⟩ := TauCeti.inertiaKummerCharacter_surjective (K := ℚ_[p])
    (TauCeti.Padic.isUniformizer_natCast_self p) (p ^ 2 - 1) hcop ζ
  let z := rootOfUnityUnramified2Int ζ
  have hz_eq : (z : AlgebraicClosure ℚ_[p]) =
      ((TauCeti.inertiaKummerCharacter ℚ_[p] (p ^ 2 - 1) hcop π_p ⟨σ, hσ⟩ :
        (AlgebraicClosure ℚ_[p])ˣ) : AlgebraicClosure ℚ_[p]) := by
    simpa [z, rootOfUnityUnramified2Int] using congrArg
      (fun x : rootsOfUnity (p ^ 2 - 1) (AlgebraicClosure ℚ_[p]) ↦
        ((x : (AlgebraicClosure ℚ_[p])ˣ) : AlgebraicClosure ℚ_[p])) hσζ.symm
  have hres_z_eq : residue 𝒪[K₂] z = u.1 := congrArg Units.val hζ
  refine ⟨σ, hσ, Units.ext ?_⟩
  rw [(hchar σ hσ z hcop hz_eq).2, hres_z_eq, ← huM]

end SupersingularInertiaMain

end Kummer.Serre
