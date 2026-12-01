/-
Copyright (c) 2026 Kummer Formalisation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Kummer contributors
-/
module

public import Kummer.Serre.Dickson
public import Kummer.Serre.LocalInertia.GalRep
public import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.BaseChange
public import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Point.GoodReduction
public import TauCeti.AlgebraicGeometry.EllipticCurve.FormalGroup.Height.Supersingular
public import TauCeti.AlgebraicGeometry.EllipticCurve.FormalGroup.Point.KerReduction
public import TauCeti.AlgebraicGeometry.EllipticCurve.FormalGroup.Point.Torsion.Free
public import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Kernel
public import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.MulByInt.Kernel
public import TauCeti.AlgebraicGeometry.EllipticCurve.MinimalModel.OrdinaryReduction
public import TauCeti.NumberTheory.LocalField.AdicCompletion
public import TauCeti.NumberTheory.LocalField.Padic
public import TauCeti.NumberTheory.LocalField.Tame.Character
public import TauCeti.NumberTheory.LocalField.Unramified.Existence
public import TauCeti.NumberTheory.Padics.AlgebraicClosure
import Mathlib.FieldTheory.Finite.Basic
import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Point.Inertia
import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Point.VariableChange
import TauCeti.AlgebraicGeometry.EllipticCurve.IntegralModel
import TauCeti.NumberTheory.LocalField.AlgebraicExtension.Basic
import TauCeti.RingTheory.PowerSeries.Evaluation
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.RelativeFrobenius.Supersingular

/-!
# Formal-group torsion and inertia action at good primes

Let `W / ℚ` be an elliptic curve and `p` a prime of good reduction for `W` (meaning
`W_min := (W.baseChange ℚ_[p]).minimal 𝒪[ℚ_[p]]` has good reduction over `𝒪[ℚ_[p]]`).

This module establishes the local inertia representation results on `W[p]` over `ℚ_[p]`:
* `ordinary_inertia_upper_triangular`: if `W_min` has good ordinary reduction at `p`, there is a
  `ZMod p`-basis of `W[p]` in which every `σ ∈ inertiaSubgroup ℚ_[p]` acts by an upper-triangular
  matrix `[[χ_p(σ), *], [0, 1]]`.
* `supersingular_inertia_level2_char`: if `W_min` has good supersingular reduction at `p` (`p ≥ 3`),
  there are a uniformizer `π` of `ℚ_[p]` and a `ZMod p`-linear isomorphism
  `W[p] ≃ₗ[ZMod p] 𝓀[K₂]` (where `K₂ = unramifiedExtension ℚ_[p] (AlgebraicClosure ℚ_[p]) 2`)
  identifying the action of `σ ∈ inertiaSubgroup ℚ_[p]` with multiplication by the residue of
  `inertiaKummerCharacter ℚ_[p] (p^2 - 1) hm π ⟨σ, hσ⟩` (in particular, its image is `𝓀[K₂]ˣ`).
* `supersingular_inertia_nonSplitCartan`: for any non-square `d : ZMod p`, there is a `ZMod p`-basis
  of `W[p]` in which the image of `inertiaSubgroup ℚ_[p]` equals `nonSplitCartan p d hd`.
-/

public section

noncomputable section

namespace Kummer.Serre

open WeierstrassCurve IntermediateField ValuativeRel IsLocalRing IsDedekindDomain
open scoped Classical Pointwise

/-! ### Power series truncation and formal-group `nsmulSeries` coefficients -/

section PowerSeriesProps

variable {p : ℕ} [hp : Fact p.Prime]

lemma natCast_p_dvd_of_residue_eq_zero {a : 𝒪[ℚ_[p]]} (ha : residue 𝒪[ℚ_[p]] a = 0) :
    (p : 𝒪[ℚ_[p]]) ∣ a := by
  have ham : a ∈ maximalIdeal 𝒪[ℚ_[p]] := (residue_eq_zero_iff a).mp ha
  rw [(TauCeti.Padic.irreducible_natCast_self p).maximalIdeal_eq] at ham
  exact Ideal.mem_span_singleton.mp ham

lemma coeff_nsmulSeries_props_of_height_eq
    (C_min : WeierstrassCurve 𝒪[ℚ_[p]])
    {h : ℕ} (hh : (formalGroup (C_min.map (residue 𝒪[ℚ_[p]]))).height p = h) :
    (∀ k, k < p ^ h → (p : 𝒪[ℚ_[p]]) ∣ PowerSeries.coeff k ((formalGroup C_min).nsmulSeries p)) ∧
      IsUnit (PowerSeries.coeff (p ^ h) ((formalGroup C_min).nsmulSeries p)) := by
  have : CharP 𝓀[ℚ_[p]] p := (CharP.charP_iff_prime_eq_zero hp.out).mpr <| by
    rw [← map_natCast (residue 𝒪[ℚ_[p]]), residue_eq_zero_iff,
      (TauCeti.Padic.irreducible_natCast_self p).maximalIdeal_eq]
    exact Ideal.subset_span rfl
  set W_red := C_min.map (residue 𝒪[ℚ_[p]])
  have hord : ((formalGroup W_red).nsmulSeries p).order = (p ^ h : ℕ) :=
    ((formalGroup W_red).height_eq_natCast_iff (p := p) (h := h)).mp hh
  constructor
  · intro k hk
    apply natCast_p_dvd_of_residue_eq_zero
    rw [← FormalGroup.coeff_nsmulSeries_map (formalGroup C_min) (residue 𝒪[ℚ_[p]]) p k,
      ← map_formalGroup]
    exact PowerSeries.coeff_of_lt_order k (hord ▸ Nat.cast_lt.mpr hk)
  · rw [← residue_ne_zero_iff_isUnit,
      ← FormalGroup.coeff_nsmulSeries_map (formalGroup C_min) (residue 𝒪[ℚ_[p]]) p (p ^ h),
      ← map_formalGroup]
    exact (formalGroup W_red).coeff_nsmulSeries_ne_zero_of_height_eq hh

lemma isUniformizer_padic_div_unit (a_q : 𝒪[ℚ_[p]]) (haq : IsUnit a_q) :
    TauCeti.IsUniformizer ℚ_[p]
      (Units.mk0 (-(p : ℚ_[p]) / (a_q : ℚ_[p])) (by
        refine div_ne_zero (neg_ne_zero.mpr (Nat.cast_ne_zero.2 hp.out.ne_zero)) ?_
        exact fun h0 ↦ haq.ne_zero (Subtype.ext h0))) := by
  have hp0 : (p : ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.2 hp.out.ne_zero
  have haq0 : (a_q : ℚ_[p]) ≠ 0 := fun h0 ↦ haq.ne_zero (Subtype.ext h0)
  let u_neg : 𝒪[ℚ_[p]]ˣ := -haq.unit⁻¹
  have hπ_eq : Units.mk0 (-(p : ℚ_[p]) / (a_q : ℚ_[p])) (div_ne_zero (neg_ne_zero.mpr hp0) haq0) =
      Units.map (algebraMap 𝒪[ℚ_[p]] ℚ_[p] : 𝒪[ℚ_[p]] →* ℚ_[p]) u_neg *
        Units.mk0 (p : ℚ_[p]) hp0 := by
    apply Units.ext
    simp [u_neg, Algebra.algebraMap_ofSubsemiring_apply]
    ring
  rw [TauCeti.isUniformizer_def, hπ_eq, map_mul]
  have hu1 : TauCeti.normalizedValuation ℚ_[p]
      (Units.map (algebraMap 𝒪[ℚ_[p]] ℚ_[p] : 𝒪[ℚ_[p]] →* ℚ_[p]) u_neg) = 1 := by
    rw [TauCeti.normalizedValuation_eq_one_iff]
    exact (Valuation.valuationSubring.integers (ValuativeRel.valuation ℚ_[p])).one_of_isUnit
      u_neg.isUnit
  have hpuni := TauCeti.Padic.isUniformizer_natCast_self (p := p)
  rw [TauCeti.isUniformizer_def] at hpuni
  rw [hu1, one_mul, hpuni]

end PowerSeriesProps

/-! ### Local-field valuation transport on finite Galois subfields `L / ℚ_[p]` -/

section LocalSubfield

variable {p : ℕ} [hp : Fact p.Prime]

private lemma natCast_p_mem_maximalIdeal_padic : (p : 𝒪[ℚ_[p]]) ∈ maximalIdeal 𝒪[ℚ_[p]] := by
  rw [(TauCeti.Padic.irreducible_natCast_self p).maximalIdeal_eq]
  exact Ideal.subset_span rfl

private lemma valuation_algebraMap_padic_lt_one_of_mem_maximalIdeal
    (L : Type*) [Field L] [ValuativeRel L] [Algebra ℚ_[p] L] [ValuativeExtension ℚ_[p] L]
    {a : 𝒪[ℚ_[p]]} (ha : a ∈ maximalIdeal 𝒪[ℚ_[p]]) :
    ValuativeRel.valuation L (algebraMap ℚ_[p] L (a : ℚ_[p])) < 1 := by
  have hlt_q : (a : ℚ_[p]) <ᵥ (1 : ℚ_[p]) := by
    have hv := (ValuativeRel.valuation ℚ_[p]).mem_maximalIdeal_iff.mp ha
    rwa [← map_one (ValuativeRel.valuation ℚ_[p]), ← (ValuativeRel.valuation ℚ_[p]).vlt_iff_lt] at hv
  have hlt_L : algebraMap ℚ_[p] L (a : ℚ_[p]) <ᵥ (1 : L) := by
    rw [← map_one (algebraMap ℚ_[p] L)]
    exact ValuativeExtension.vlt_iff_vlt.mpr hlt_q
  rw [← map_one (ValuativeRel.valuation L), ← (ValuativeRel.valuation L).vlt_iff_lt]
  exact hlt_L

lemma valuation_restrictNormal_eq
    (L : IntermediateField ℚ_[p] (AlgebraicClosure ℚ_[p]))
    [ValuativeRel L] [ValuativeExtension ℚ_[p] L]
    (σ : AlgebraicClosure ℚ_[p] ≃ₐ[ℚ_[p]] AlgebraicClosure ℚ_[p]) (_hL : Normal ℚ_[p] L) (x : L) :
    ValuativeRel.valuation L (σ.restrictNormal L x) = ValuativeRel.valuation L x :=
  (σ.restrictNormal L).valuation_eq x

/-- For `σ ∈ inertiaSubgroup ℚ_[p]` and `x ∈ 𝒪[L]`, `(σ.restrictNormal L x - x) ∈ 𝓂[L]`. -/
lemma restrictNormal_integer_sub_mem_maximalIdeal
    (L : IntermediateField ℚ_[p] (AlgebraicClosure ℚ_[p])) [FiniteDimensional ℚ_[p] L]
    [Normal ℚ_[p] L]
    [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L] [ValuativeExtension ℚ_[p] L]
    {σ : Gal(AlgebraicClosure ℚ_[p] / ℚ_[p])} (hσ : σ ∈ TauCeti.inertiaSubgroup ℚ_[p])
    (x : 𝒪[L]) :
    (σ.restrictNormal L) • x - x ∈ maximalIdeal 𝒪[L] := by
  have hram := TauCeti.restrictNormal_mem_lowerRamificationGroup_zero L hσ
  rw [TauCeti.LocalFieldsRamification.mem_lowerRamificationGroup_iff] at hram
  simpa using hram x

lemma ringEquiv_adicCompletion_isLocal_residue
    (L : IntermediateField ℚ_[p] (AlgebraicClosure ℚ_[p])) [FiniteDimensional ℚ_[p] L]
    [Normal ℚ_[p] L]
    [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L] [ValuativeExtension ℚ_[p] L]
    {σ : Gal(AlgebraicClosure ℚ_[p] / ℚ_[p])} (hσ : σ ∈ TauCeti.inertiaSubgroup ℚ_[p])
    {x : L} (hx : ValuativeRel.valuation L x ≤ 1) :
    let u := TauCeti.maximalPrime L
    let F_u := u.adicCompletion L
    let O_u := u.adicCompletionIntegers L
    residue O_u ⟨algebraMap L F_u (σ.restrictNormal L x),
        (u.mem_adicCompletionIntegers (K := L)).mpr (by
          change Valued.v (((σ.restrictNormal L x : L) : F_u)) ≤ 1
          rw [u.valuedAdicCompletion_eq_valuation',
            (TauCeti.isEquiv_valuation_maximalPrime L).le_one_iff_le_one,
            valuation_restrictNormal_eq L σ inferInstance x]
          exact hx)⟩ =
      residue O_u ⟨algebraMap L F_u x,
        (u.mem_adicCompletionIntegers (K := L)).mpr (by
          change Valued.v ((x : L) : F_u) ≤ 1
          rw [u.valuedAdicCompletion_eq_valuation',
            (TauCeti.isEquiv_valuation_maximalPrime L).le_one_iff_le_one]
          exact hx)⟩ := by
  intro u F_u O_u
  rw [← sub_eq_zero, ← map_sub, residue_eq_zero_iff, IsLocalRing.mem_maximalIdeal,
    mem_nonunits_iff, HeightOneSpectrum.adicCompletionIntegers.isUnit_iff_valued_eq_one.not]
  apply ne_of_lt
  rw [AddSubgroupClass.coe_sub, ← map_sub]
  change Valued.v (((σ.restrictNormal L x - x : L) : F_u)) < 1
  rw [u.valuedAdicCompletion_eq_valuation',
    (TauCeti.isEquiv_valuation_maximalPrime L).lt_one_iff_lt_one]
  exact ((ValuativeRel.valuation L).mem_maximalIdeal_iff).mp
    (restrictNormal_integer_sub_mem_maximalIdeal L hσ ⟨x, hx⟩)

end LocalSubfield

/-! ### Kernel of reduction vs `p`-torsion parameters over `L` -/

section KerReductionParam

variable {p : ℕ} [hp : Fact p.Prime]

/-- The canonical local ring homomorphism `𝒪[ℚ_[p]] →+* O_u` into the completion integers of `L / ℚ_[p]`. -/
@[expose]
def padicToCompletionInt (L : IntermediateField ℚ_[p] (AlgebraicClosure ℚ_[p]))
    [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L] [ValuativeExtension ℚ_[p] L] :
    𝒪[ℚ_[p]] →+* (TauCeti.maximalPrime L).adicCompletionIntegers L :=
  let u := TauCeti.maximalPrime L
  (((algebraMap L (u.adicCompletion L)).comp (algebraMap ℚ_[p] L)).comp
      (algebraMap 𝒪[ℚ_[p]] ℚ_[p])).codRestrict
    (u.adicCompletionIntegers L) fun x ↦ by
      rw [RingHom.comp_apply, RingHom.comp_apply, u.mem_adicCompletionIntegers (K := L)]
      change Valued.v ((algebraMap ℚ_[p] L (algebraMap 𝒪[ℚ_[p]] ℚ_[p] x) : L) : u.adicCompletion L) ≤ 1
      rw [u.valuedAdicCompletion_eq_valuation',
        (TauCeti.isEquiv_valuation_maximalPrime L).le_one_iff_le_one]
      exact (algebraMap 𝒪[ℚ_[p]] 𝒪[L] x).2

omit hp in
/-- Core parameter-level lemma for height `h ∈ {1, 2}`:
For a nonzero `p`-torsion formal-group point `P_param` of `C_min.map (padicToCompletionInt L)`
whose parameter `t_u` satisfies `[p](t_u) = 0`, we have `Valued.v (t_u : F_u) = Valued.v (ϖ_u : F_u)`
and `Valued.v (((t_u : F_u) / ϖ_u) ^ (p^h - 1) - 1) < 1`. -/
lemma param_valuation_and_pow_eq_one_aux
    {A : Type*} [CommRing A] [IsDedekindDomain A] {F : Type*} [Field F] [Algebra A F]
    [IsFractionRing A F] (u : HeightOneSpectrum A)
    (C_u : WeierstrassCurve (u.adicCompletionIntegers F))
    {q : ℕ} (hq2 : 2 ≤ q) (hp_ne : (p : u.adicCompletion F) ≠ 0)
    (hdvd : ∀ k, k < q → (p : u.adicCompletionIntegers F) ∣
      PowerSeries.coeff k ((formalGroup C_u).nsmulSeries p))
    {a_q : u.adicCompletionIntegers F} (haq_unit : IsUnit a_q)
    (haq_eq : PowerSeries.coeff q ((formalGroup C_u).nsmulSeries p) = a_q)
    (ϖ_u : u.adicCompletion F)
    (hϖ : ϖ_u ^ (q - 1) = -(p : u.adicCompletion F) / (a_q : u.adicCompletion F))
    (P_param : FormalGroupPoint C_u (maximalIdeal (u.adicCompletionIntegers F)))
    (hP_ne : P_param ≠ 0)
    (hP_tor : p • P_param = 0) :
    Valued.v ((P_param : u.adicCompletionIntegers F) : u.adicCompletion F) = Valued.v ϖ_u ∧
      Valued.v (((((P_param : u.adicCompletionIntegers F) :
        u.adicCompletion F) / ϖ_u) ^ (q - 1)) - 1) < 1 := by
  classical
  let F_u := u.adicCompletion F
  let O_u := u.adicCompletionIntegers F
  let t_u : O_u := P_param.val
  have ht_ne : (t_u : F_u) ≠ 0 := fun h0 ↦
    hP_ne (FormalGroupPoint.ext (Subtype.ext h0))
  have hvt_pos : (0 : WithZero (Multiplicative ℤ)) < Valued.v (t_u : F_u) :=
    WithZero.pos_iff_ne_zero.mpr ((_root_.map_eq_zero (Valued.v : Valuation F_u _)).not.mpr ht_ne)
  have hvt_lt : Valued.v (t_u : F_u) < 1 := by
    have hm := P_param.property
    rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff,
      HeightOneSpectrum.adicCompletionIntegers.isUnit_iff_valued_eq_one.not] at hm
    exact lt_of_le_of_ne P_param.val.property hm
  set m := q - 1
  have hm_pos : 0 < m := by omega
  let f := (formalGroup C_u).nsmulSeries p
  have hf_trunc := f.eq_X_pow_mul_shift_add_trunc (q + 1)
  let g := PowerSeries.mk (fun k ↦ PowerSeries.coeff (k + (q + 1)) f)
  -- Evaluate `f(t_u) = 0` in `O_u`:
  have heval0 : PowerSeries.aeval (R := O_u) P_param.hasEval f = 0 := by
    have hns := FormalGroupPoint.coe_nsmul p P_param
    rw [hP_tor, FormalGroupPoint.coe_zero] at hns
    rw [PowerSeries.coe_aeval, Algebra.algebraMap_self]
    exact hns.symm
  have heval_split : (∑ k ∈ Finset.range (q + 1),
      ((PowerSeries.coeff k f : O_u) : F_u) * (t_u : F_u) ^ k) +
      (t_u : F_u) ^ (q + 1) *
        ((PowerSeries.aeval (R := O_u) P_param.hasEval g : O_u) : F_u) = 0 := by
    have h1 := congrArg (PowerSeries.aeval (R := O_u) P_param.hasEval) hf_trunc
    rw [heval0, map_add, map_mul, map_pow, PowerSeries.aeval_X, PowerSeries.aeval_coe] at h1
    have h2 := congrArg (algebraMap O_u F_u) h1
    dsimp only [O_u, F_u] at h2 ⊢
    rw [map_zero, map_add, map_mul, map_pow, Polynomial.aeval_def, Polynomial.hom_eval₂,
      Algebra.algebraMap_self, RingHom.comp_id, PowerSeries.eval₂_trunc_eq_sum_range, add_comm] at h2
    change (∑ k ∈ Finset.range (q + 1),
        ((PowerSeries.coeff k f : O_u) : F_u) * (t_u : F_u) ^ k) +
      (t_u : F_u) ^ (q + 1) *
        ((PowerSeries.aeval (R := O_u) P_param.hasEval g : O_u) : F_u) = 0
    simpa [t_u, g, Algebra.algebraMap_ofSubsemiring_apply] using h2.symm
  have hf0 : PowerSeries.coeff 0 f = 0 := by
    rw [PowerSeries.coeff_zero_eq_constantCoeff]
    exact (formalGroup C_u).constantCoeff_nsmulSeries p
  have hf1 : PowerSeries.coeff 1 f = (p : O_u) := (formalGroup C_u).coeff_one_nsmulSeries p
  have hsum_split : (∑ k ∈ Finset.range (q + 1),
      ((PowerSeries.coeff k f : O_u) : F_u) * (t_u : F_u) ^ k) =
      (p : F_u) * (t_u : F_u) + (a_q : F_u) * (t_u : F_u) ^ q +
        ∑ k ∈ Finset.Ico 2 q, ((PowerSeries.coeff k f : O_u) : F_u) * (t_u : F_u) ^ k := by
    rw [Finset.sum_range_succ, Finset.range_eq_Ico, ← Finset.sum_Ico_consecutive _
      (by omega : 0 ≤ 2) (by omega : 2 ≤ q),
      show Finset.Ico 0 2 = {0, 1} by decide, Finset.sum_pair (by decide)]
    simp only [hf0, ZeroMemClass.coe_zero, zero_mul, pow_zero, zero_add, hf1,
      pow_one, f, haq_eq]
    push_cast
    ring
  rw [hsum_split] at heval_split
  let r_u : O_u := PowerSeries.aeval (R := O_u) P_param.hasEval g
  let mid : F_u := ∑ k ∈ Finset.Ico 2 q, ((PowerSeries.coeff k f : O_u) : F_u) * (t_u : F_u) ^ k
  let tail : F_u := (t_u : F_u) ^ (q + 1) * (r_u : F_u)
  let R_err : F_u := mid + tail
  have hmain_eq : (p : F_u) * (t_u : F_u) + (a_q : F_u) * (t_u : F_u) ^ q + R_err = 0 := by
    simpa [R_err, mid, tail, add_assoc] using heval_split
  have hv_aq : Valued.v (a_q : F_u) = 1 :=
    (Valuation.valuationSubring.integers (Valued.v : Valuation F_u _)).one_of_isUnit haq_unit
  have hv_p_pos : (0 : WithZero (Multiplicative ℤ)) < Valued.v (p : F_u) := by
    apply WithZero.pos_iff_ne_zero.mpr
    exact (_root_.map_eq_zero (Valued.v : Valuation F_u _)).not.mpr hp_ne
  have hv_mid : Valued.v mid < Valued.v ((p : F_u) * (t_u : F_u)) := by
    have hpt_pos : (0 : WithZero (Multiplicative ℤ)) < Valued.v ((p : F_u) * (t_u : F_u)) := by
      rw [map_mul]; exact mul_pos hv_p_pos hvt_pos
    apply Valuation.map_sum_lt' _ hpt_pos
    intro k hk
    rw [Finset.mem_Ico] at hk
    obtain ⟨c, hc⟩ := hdvd k hk.2
    have hfk : ((PowerSeries.coeff k f : O_u) : F_u) = (p : F_u) * (c : F_u) := by
      rw [hc]
      push_cast
      rfl
    rw [hfk, map_mul, map_mul, map_mul, map_pow]
    have hvc : Valued.v (c : F_u) ≤ 1 := c.property
    have hvtk : Valued.v (t_u : F_u) ^ k < Valued.v (t_u : F_u) := by
      have hk1 : 1 < k := by omega
      exact pow_lt_self_of_lt_one₀ hvt_pos hvt_lt hk1
    calc Valued.v (p : F_u) * Valued.v (c : F_u) * Valued.v (t_u : F_u) ^ k
        ≤ Valued.v (p : F_u) * 1 * Valued.v (t_u : F_u) ^ k :=
          mul_le_mul' (mul_le_mul' le_rfl hvc) le_rfl
      _ = Valued.v (p : F_u) * Valued.v (t_u : F_u) ^ k := by rw [mul_one]
      _ < Valued.v (p : F_u) * Valued.v (t_u : F_u) := mul_lt_mul_of_pos_left hvtk hv_p_pos
  have hv_tail : Valued.v tail < Valued.v ((a_q : F_u) * (t_u : F_u) ^ q) := by
    rw [map_mul, map_mul, hv_aq, one_mul, map_pow, map_pow]
    have hvr : Valued.v (r_u : F_u) ≤ 1 := r_u.property
    have hpow_lt : Valued.v (t_u : F_u) ^ (q + 1) < Valued.v (t_u : F_u) ^ q := by
      rw [pow_succ]
      exact mul_lt_of_lt_one_right (pow_pos hvt_pos q) hvt_lt
    calc Valued.v (t_u : F_u) ^ (q + 1) * Valued.v (r_u : F_u)
        ≤ Valued.v (t_u : F_u) ^ (q + 1) * 1 := mul_le_mul' le_rfl hvr
      _ = Valued.v (t_u : F_u) ^ (q + 1) := mul_one _
      _ < Valued.v (t_u : F_u) ^ q := hpow_lt
  have hv_R_lt : Valued.v R_err <
      max (Valued.v ((p : F_u) * (t_u : F_u))) (Valued.v ((a_q : F_u) * (t_u : F_u) ^ q)) :=
    (Valuation.map_add (Valued.v : Valuation F_u _) mid tail).trans_lt
      (max_lt (lt_of_lt_of_le hv_mid (le_max_left _ _))
        (lt_of_lt_of_le hv_tail (le_max_right _ _)))
  have hv_dom : Valued.v ((p : F_u) * (t_u : F_u)) =
      Valued.v ((a_q : F_u) * (t_u : F_u) ^ q) := by
    by_contra hne
    have hsum_v : Valued.v ((p : F_u) * (t_u : F_u) + (a_q : F_u) * (t_u : F_u) ^ q) =
        max (Valued.v ((p : F_u) * (t_u : F_u))) (Valued.v ((a_q : F_u) * (t_u : F_u) ^ q)) := by
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · rw [Valuation.map_add_eq_of_lt_right _ hlt, max_eq_right hlt.le]
      · rw [Valuation.map_add_eq_of_lt_left _ hgt, max_eq_left hgt.le]
    have hzero_v : Valued.v ((p : F_u) * (t_u : F_u) +
        (a_q : F_u) * (t_u : F_u) ^ q + R_err) =
        max (Valued.v ((p : F_u) * (t_u : F_u))) (Valued.v ((a_q : F_u) * (t_u : F_u) ^ q)) := by
      rw [Valuation.map_add_eq_of_lt_left _ (hsum_v.symm ▸ hv_R_lt), hsum_v]
    rw [hmain_eq, map_zero] at hzero_v
    exact (lt_max_iff.mpr (Or.inl (by rw [map_mul]; exact mul_pos hv_p_pos hvt_pos))).ne hzero_v
  have haq_u0 : (a_q : F_u) ≠ 0 := by
    intro h0; rw [h0, map_zero] at hv_aq; exact zero_ne_one hv_aq
  have hϖ_u0 : ϖ_u ≠ 0 := by
    intro h0
    rw [h0, zero_pow hm_pos.ne', eq_comm, div_eq_zero_iff, neg_eq_zero] at hϖ
    rcases hϖ with h | h
    · exact hp_ne h
    · exact haq_u0 h
  have hv_pow_eq : Valued.v (t_u : F_u) ^ m = Valued.v ϖ_u ^ m := by
    have h2 : Valued.v (ϖ_u ^ m) = Valued.v (p : F_u) := by
      rw [hϖ, map_div₀, Valuation.map_neg, hv_aq, div_one]
    rw [← map_pow (Valued.v : Valuation F_u _) ϖ_u m, h2]
    have h3 := hv_dom
    rw [map_mul, map_mul, hv_aq, one_mul, map_pow,
      show q = 1 + m by omega, pow_add, pow_one, mul_comm (Valued.v (t_u : F_u)),
      mul_eq_mul_right_iff] at h3
    rcases h3 with h3 | h3
    · exact h3.symm
    · exact False.elim (hvt_pos.ne' h3)
  have hvt_eq_vϖ : Valued.v (t_u : F_u) = Valued.v ϖ_u := by
    have hle_t := pow_le_pow_iff_left₀ (by simp) (by simp) hm_pos.ne' |>.mp hv_pow_eq.le
    have hge_t := pow_le_pow_iff_left₀ (by simp) (by simp) hm_pos.ne' |>.mp hv_pow_eq.ge
    exact le_antisymm hle_t hge_t
  refine ⟨hvt_eq_vϖ, ?_⟩
  have hR_lt_dom : Valued.v R_err < Valued.v ((p : F_u) * (t_u : F_u)) := by
    simpa [hv_dom] using hv_R_lt
  have hsum_neg : (p : F_u) * (t_u : F_u) + (a_q : F_u) * (t_u : F_u) ^ q = -R_err :=
    eq_neg_of_add_eq_zero_left hmain_eq
  have hfac : (p : F_u) * (t_u : F_u) + (a_q : F_u) * (t_u : F_u) ^ q =
      (a_q : F_u) * (t_u : F_u) * ϖ_u ^ m * (((t_u : F_u) / ϖ_u) ^ m - 1) := by
    have hp_eq : (p : F_u) = -(a_q : F_u) * ϖ_u ^ m := by
      rw [hϖ]; field_simp [haq_u0]
    have hq_eq : (t_u : F_u) ^ q = (t_u : F_u) * (t_u : F_u) ^ m := by
      rw [← pow_succ', show m + 1 = q by omega]
    rw [hp_eq, hq_eq, div_pow]
    field_simp [hϖ_u0]
    ring
  rw [← Valuation.map_neg (Valued.v : Valuation F_u _) R_err, ← hsum_neg, hfac] at hR_lt_dom
  have hden_eq : Valued.v ((a_q : F_u) * (t_u : F_u) * ϖ_u ^ m) =
      Valued.v ((p : F_u) * (t_u : F_u)) := by
    rw [map_mul, map_mul, hv_aq, one_mul, map_pow, ← hvt_eq_vϖ,
      ← pow_succ', show m + 1 = q by omega,
      ← map_pow (Valued.v : Valuation F_u _) (t_u : F_u) q,
      ← one_mul (Valued.v ((t_u : F_u) ^ q)), ← hv_aq, ← map_mul, ← hv_dom]
  have hv_fac := hR_lt_dom
  rw [map_mul] at hv_fac
  by_contra hge
  rw [not_lt] at hge
  have hmul := mul_le_mul_of_nonneg_left hge (zero_le (a := Valued.v ((a_q : F_u) * (t_u : F_u) * ϖ_u ^ m)))
  rw [mul_one] at hmul
  exact not_le_of_gt hv_fac (hden_eq.ge.trans hmul)

/-- Given a formal-group subgroup `H` whose parameters all satisfy `v(t(P)) ≤ v(ϖ_u)`,
the normalized residue `P ↦ residue O_u (t(P) / ϖ_u)` is an additive homomorphism into `k_u`.
It is injective if every nonzero `P ∈ H` attains equality `v(t(P)) = v(ϖ_u)`. -/
@[expose]
def formalParamResidueHom
    {A : Type*} [CommRing A] [IsDedekindDomain A] {F : Type*} [Field F] [Algebra A F]
    [IsFractionRing A F] (u : HeightOneSpectrum A)
    (C_u : WeierstrassCurve (u.adicCompletionIntegers F))
    (ϖ_u : u.adicCompletion F) (hϖ0 : ϖ_u ≠ 0) (hϖ_lt : Valued.v ϖ_u < 1)
    (H : AddSubgroup (C_u.FormalGroupPoint (maximalIdeal (u.adicCompletionIntegers F))))
    (hH : ∀ P ∈ H, Valued.v ((P : u.adicCompletionIntegers F) : u.adicCompletion F) ≤ Valued.v ϖ_u) :
    H →+ ResidueField (u.adicCompletionIntegers F) where
  toFun P :=
    let F_u := u.adicCompletion F
    let O_u := u.adicCompletionIntegers F
    residue O_u ⟨((P.1 : O_u) : F_u) / ϖ_u, by
      rw [u.mem_adicCompletionIntegers (K := F), map_div₀]
      exact div_le_one_of_le₀ (hH P.1 P.2) (zero_le (a := Valued.v ϖ_u))⟩
  map_zero' := by
    convert map_zero (residue (u.adicCompletionIntegers F))
    ext
    simp [FormalGroupPoint.coe_zero]
  map_add' P Q := by
    let F_u := u.adicCompletion F
    let O_u := u.adicCompletionIntegers F
    dsimp only
    rw [← sub_eq_zero, ← map_add, ← map_sub, residue_eq_zero_iff, IsLocalRing.mem_maximalIdeal,
      mem_nonunits_iff, HeightOneSpectrum.adicCompletionIntegers.isUnit_iff_valued_eq_one.not]
    apply ne_of_lt
    have hvϖ0 : Valued.v ϖ_u ≠ 0 := mt (_root_.map_eq_zero (Valued.v : Valuation F_u _)).mp hϖ0
    have hlog_neg : WithZero.log (Valued.v ϖ_u) < 0 := by
      rw [← WithZero.exp_lt_exp, WithZero.exp_log hvϖ0, WithZero.exp_zero]
      exact hϖ_lt
    let k : ℕ := (-WithZero.log (Valued.v ϖ_u)).toNat
    have hk_pos : 1 ≤ k := by omega
    have hk_eq : WithZero.exp (-(k : ℤ)) = Valued.v ϖ_u := by
      rw [show -(k : ℤ) = WithZero.log (Valued.v ϖ_u) by omega, WithZero.exp_log hvϖ0]
    have hPm : P.1.val ∈ maximalIdeal O_u ^ k := by
      rw [u.mem_maximalIdeal_pow_iff, hk_eq]; exact hH P.1 P.2
    have hQm : Q.1.val ∈ maximalIdeal O_u ^ k := by
      rw [u.mem_maximalIdeal_pow_iff, hk_eq]; exact hH Q.1 Q.2
    have hdiff_m : (P.1 + Q.1).val - (P.1.val + Q.1.val) ∈ maximalIdeal O_u ^ (2 * k) := by
      simpa only [FormalGroupPoint.coe_add] using
        C_u.formalAddEval_sub_add_mem (u.isAdic_maximalIdeal_adicCompletionIntegers (K := F)) hPm hQm
    have hdiff_v : Valued.v (((P.1 + Q.1).val - (P.1.val + Q.1.val) : O_u) : F_u) < Valued.v ϖ_u := by
      have hle := u.mem_maximalIdeal_pow_iff.mp hdiff_m
      refine hle.trans_lt ?_
      rw [← hk_eq, WithZero.exp_lt_exp]
      omega
    have hcoe_eq : (⟨((((P + Q).1 : C_u.FormalGroupPoint (maximalIdeal O_u)) : O_u) : F_u) / ϖ_u,
          by rw [u.mem_adicCompletionIntegers (K := F), map_div₀]
             exact div_le_one_of_le₀ (hH _ (H.add_mem P.2 Q.2)) (zero_le (a := Valued.v ϖ_u))⟩ -
        (⟨((P.1 : O_u) : F_u) / ϖ_u,
          by rw [u.mem_adicCompletionIntegers (K := F), map_div₀]
             exact div_le_one_of_le₀ (hH P.1 P.2) (zero_le (a := Valued.v ϖ_u))⟩ +
        ⟨((Q.1 : O_u) : F_u) / ϖ_u,
          by rw [u.mem_adicCompletionIntegers (K := F), map_div₀]
             exact div_le_one_of_le₀ (hH Q.1 Q.2) (zero_le (a := Valued.v ϖ_u))⟩) : O_u) =
        ⟨(((P.1 + Q.1).val - (P.1.val + Q.1.val) : O_u) : F_u) / ϖ_u, by
          rw [u.mem_adicCompletionIntegers (K := F), map_div₀]
          exact div_le_one_of_le₀ hdiff_v.le (zero_le (a := Valued.v ϖ_u))⟩ := by
      refine Subtype.ext ?_
      simp only [AddSubgroupClass.coe_sub, AddSubgroup.coe_add]
      push_cast
      ring
    change Valued.v ((_ : O_u) : F_u) < 1
    rw [hcoe_eq]
    change Valued.v ((((P.1 + Q.1).val - (P.1.val + Q.1.val) : O_u) : F_u) / ϖ_u) < 1
    rw [map_div₀]
    exact (div_lt_one₀ (WithZero.pos_iff_ne_zero.mpr hvϖ0)).mpr hdiff_v

@[simp]
lemma formalParamResidueHom_apply
    {A : Type*} [CommRing A] [IsDedekindDomain A] {F : Type*} [Field F] [Algebra A F]
    [IsFractionRing A F] (u : HeightOneSpectrum A)
    (C_u : WeierstrassCurve (u.adicCompletionIntegers F))
    (ϖ_u : u.adicCompletion F) (hϖ0 : ϖ_u ≠ 0) (hϖ_lt : Valued.v ϖ_u < 1)
    (H : AddSubgroup (C_u.FormalGroupPoint (maximalIdeal (u.adicCompletionIntegers F))))
    (hH : ∀ P ∈ H, Valued.v ((P : u.adicCompletionIntegers F) : u.adicCompletion F) ≤ Valued.v ϖ_u)
    (P : H) :
    formalParamResidueHom u C_u ϖ_u hϖ0 hϖ_lt H hH P =
      residue (u.adicCompletionIntegers F)
        ⟨((P.1 : u.adicCompletionIntegers F) : u.adicCompletion F) / ϖ_u, by
          rw [u.mem_adicCompletionIntegers (K := F), map_div₀]
          exact div_le_one_of_le₀ (hH P.1 P.2) (zero_le (a := Valued.v ϖ_u))⟩ := rfl

omit hp in
lemma formalParamResidueHom_injective
    {A : Type*} [CommRing A] [IsDedekindDomain A] {F : Type*} [Field F] [Algebra A F]
    [IsFractionRing A F] (u : HeightOneSpectrum A)
    (C_u : WeierstrassCurve (u.adicCompletionIntegers F))
    (ϖ_u : u.adicCompletion F) (hϖ0 : ϖ_u ≠ 0) (hϖ_lt : Valued.v ϖ_u < 1)
    (H : AddSubgroup (C_u.FormalGroupPoint (maximalIdeal (u.adicCompletionIntegers F))))
    (hH : ∀ P ∈ H, Valued.v ((P : u.adicCompletionIntegers F) : u.adicCompletion F) ≤ Valued.v ϖ_u)
    (hH_eq : ∀ P ∈ H, P ≠ 0 →
      Valued.v ((P : u.adicCompletionIntegers F) : u.adicCompletion F) = Valued.v ϖ_u) :
    Function.Injective (formalParamResidueHom u C_u ϖ_u hϖ0 hϖ_lt H hH) := by
  rw [injective_iff_map_eq_zero]
  intro P hP
  by_contra hP0
  have hP0' : P.1 ≠ 0 := fun h ↦ hP0 (Subtype.ext h)
  have hv_eq := hH_eq P.1 P.2 hP0'
  have hvϖ0 : Valued.v ϖ_u ≠ 0 :=
    mt (_root_.map_eq_zero (Valued.v : Valuation (u.adicCompletion F) _)).mp hϖ0
  change residue _ _ = 0 at hP
  rw [residue_eq_zero_iff, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff,
    HeightOneSpectrum.adicCompletionIntegers.isUnit_iff_valued_eq_one.not] at hP
  apply hP
  change Valued.v (((P.1 : u.adicCompletionIntegers F) : u.adicCompletion F) / ϖ_u) = 1
  rw [map_div₀, hv_eq, div_self hvϖ0]

omit hp in
/-- Over the adic completion `F_u`, the formal-group parameter of a point `P ∈ E₁(F_u)`
in the kernel of reduction is `-x(P) / y(P)`. -/
lemma coe_formalPointAddEquivKerReduction_symm_eq_neg_xCoord_div_yCoord
    {A : Type*} [CommRing A] [IsDedekindDomain A] {F : Type*} [Field F] [Algebra A F]
    [IsFractionRing A F] (u : HeightOneSpectrum A)
    (C_u : WeierstrassCurve (u.adicCompletionIntegers F))
    [(C_u.baseChange (u.adicCompletion F)).IsElliptic]
    (P : C_u.kerReduction u) :
    (((C_u.formalPointAddEquivKerReduction u).symm P : u.adicCompletionIntegers F) :
      u.adicCompletion F) = -P.1.xCoord / P.1.yCoord := by
  let t := (C_u.formalPointAddEquivKerReduction u).symm P
  have ht : (C_u.formalPointAddEquivKerReduction u t :
      (C_u.baseChange (u.adicCompletion F)).toAffine.Point) = P.1 := by
    rw [AddEquiv.apply_symm_apply]
  rw [← ht, coe_formalPointAddEquivKerReduction_apply, formalPointHomAdicCompletion_apply,
    neg_xCoord_div_yCoord_formalPoint]
  rfl

end KerReductionParam

/-! ### Minimal-model transport and splitting over a finite Galois local subfield -/

section MinimalTransport

lemma localGalRepGL_conj_basis (W : WeierstrassCurve ℚ) (M : ℕ)
    {p : ℕ} [Fact p.Prime] (ι : AlgebraicClosure ℚ →ₐ[ℚ] AlgebraicClosure ℚ_[p])
    (b b' : Module.Basis (Fin 2) (ZMod M)
      (AddSubgroup.torsionBy (W ⁄ (AlgebraicClosure ℚ)).toAffine.Point (M : ℤ))) :
    ∃ g : GL (Fin 2) (ZMod M), ∀ σ,
      localGalRepGL W M b' ι σ = g * localGalRepGL W M b ι σ * g⁻¹ := by
  obtain ⟨g, hg⟩ := galRepGL_conj_basis W M b b'
  exact ⟨g, fun σ ↦ by simpa only [localGalRepGL_apply] using hg (restrictAlgEquivFromLocal ι σ)⟩

lemma padicToCompletionInt_isLocalHom {p : ℕ} [Fact p.Prime]
    (L : IntermediateField ℚ_[p] (AlgebraicClosure ℚ_[p]))
    [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L]
    [ValuativeExtension ℚ_[p] L] :
    IsLocalHom (padicToCompletionInt L) where
  map_nonunit a ha := by
    let u := TauCeti.maximalPrime L
    rw [HeightOneSpectrum.adicCompletionIntegers.isUnit_iff_valued_eq_one] at ha
    change Valued.v (((algebraMap ℚ_[p] L (algebraMap 𝒪[ℚ_[p]] ℚ_[p] a) : L) : u.adicCompletion L)) = 1 at ha
    rw [u.valuedAdicCompletion_eq_valuation',
      (TauCeti.isEquiv_valuation_maximalPrime L).eq_one_iff_eq_one] at ha
    by_contra hnu
    rw [← mem_nonunits_iff, ← IsLocalRing.mem_maximalIdeal] at hnu
    exact (valuation_algebraMap_padic_lt_one_of_mem_maximalIdeal L hnu).ne ha

lemma charP_residueField_of_valuativeExtension {p : ℕ} [hp : Fact p.Prime]
    (L : Type*) [Field L] [ValuativeRel L] [Algebra ℚ_[p] L] [ValuativeExtension ℚ_[p] L] :
    CharP 𝓀[L] p := by
  refine (CharP.charP_iff_prime_eq_zero hp.out).mpr ?_
  rw [← map_natCast (residue 𝒪[L]), residue_eq_zero_iff, IsLocalRing.mem_maximalIdeal,
    mem_nonunits_iff]
  have hp_vlt : ValuativeRel.valuation L (p : L) < 1 := by
    simpa [map_natCast] using
      valuation_algebraMap_padic_lt_one_of_mem_maximalIdeal L (natCast_p_mem_maximalIdeal_padic (p := p))
  intro hu
  have h1 := (Valuation.valuationSubring.integers (ValuativeRel.valuation L)).one_of_isUnit hu
  exact hp_vlt.ne (by simpa using h1)

/-- Transport affine points along an equality `W₁ = W₂` of Weierstrass curves. -/
@[expose]
noncomputable def pointCastEquiv {K : Type*} [Field K] [DecidableEq K]
    {W₁ W₂ : WeierstrassCurve K} (h : W₁ = W₂) :
    W₁.toAffine.Point ≃+ W₂.toAffine.Point := by
  subst h
  exact AddEquiv.refl _

@[simp]
lemma xCoord_pointCastEquiv {K : Type*} [Field K] [DecidableEq K]
    {W₁ W₂ : WeierstrassCurve K} (h : W₁ = W₂) (P : W₁.toAffine.Point) :
    (pointCastEquiv h P).xCoord = P.xCoord := by
  subst h; rfl

@[simp]
lemma yCoord_pointCastEquiv {K : Type*} [Field K] [DecidableEq K]
    {W₁ W₂ : WeierstrassCurve K} (h : W₁ = W₂) (P : W₁.toAffine.Point) :
    (pointCastEquiv h P).yCoord = P.yCoord := by
  subst h; rfl

@[simp]
lemma pointCastEquiv_some {K : Type*} [Field K] [DecidableEq K]
    {W₁ W₂ : WeierstrassCurve K} (h : W₁ = W₂) (x y : K) (hns : W₁.toAffine.Nonsingular x y) :
    pointCastEquiv h (Affine.Point.some x y hns) = Affine.Point.some x y (h ▸ hns) := by
  subst h; rfl

@[simp]
lemma pointCastEquiv_symm_some {K : Type*} [Field K] [DecidableEq K]
    {W₁ W₂ : WeierstrassCurve K} (h : W₁ = W₂) (x y : K) (hns : W₂.toAffine.Nonsingular x y) :
    (pointCastEquiv h).symm (Affine.Point.some x y hns) = Affine.Point.some x y (h ▸ hns) := by
  subst h; rfl

lemma coeff_nsmulSeries_props_of_height_eq_ringHom {p : ℕ} [hp : Fact p.Prime]
    {R : Type*} [CommRing R] (φ : 𝒪[ℚ_[p]] →+* R)
    (C_min : WeierstrassCurve 𝒪[ℚ_[p]])
    {h : ℕ} (hh : (formalGroup (C_min.map (residue 𝒪[ℚ_[p]]))).height p = h) :
    (∀ k, k < p ^ h → (p : R) ∣ PowerSeries.coeff k ((formalGroup (C_min.map φ)).nsmulSeries p)) ∧
      IsUnit (PowerSeries.coeff (p ^ h) ((formalGroup (C_min.map φ)).nsmulSeries p)) := by
  obtain ⟨hdvd, hunit⟩ := coeff_nsmulSeries_props_of_height_eq C_min hh
  constructor
  · intro k hk
    rw [map_formalGroup, FormalGroup.coeff_nsmulSeries_map]
    simpa [map_natCast] using map_dvd φ (hdvd k hk)
  · rw [map_formalGroup, FormalGroup.coeff_nsmulSeries_map]
    exact hunit.map φ

private lemma isElliptic_minimal_baseChange (W : WeierstrassCurve ℚ) [W.IsElliptic]
    (p : ℕ) [Fact p.Prime] :
    (((W.baseChange ℚ_[p]).minimal 𝒪[ℚ_[p]]) ⁄ (AlgebraicClosure ℚ_[p])).IsElliptic := by
  have : ((W.baseChange ℚ_[p]).minimal 𝒪[ℚ_[p]]).IsElliptic := inferInstance
  rw [baseChange]
  infer_instance

private lemma baseChange_minimal_smul_eq (W : WeierstrassCurve ℚ) (p : ℕ) [Fact p.Prime] :
    let W_p := W.baseChange ℚ_[p]
    let C_v := (W_p.exists_smul_eq_minimal 𝒪[ℚ_[p]]).choose
    (C_v.baseChange (AlgebraicClosure ℚ_[p])) • (W_p ⁄ (AlgebraicClosure ℚ_[p])) =
      ((W_p.minimal 𝒪[ℚ_[p]]) ⁄ (AlgebraicClosure ℚ_[p])) := by
  intro W_p C_v
  have hC_v : C_v • W_p = W_p.minimal 𝒪[ℚ_[p]] :=
    (W_p.exists_smul_eq_minimal 𝒪[ℚ_[p]]).choose_spec
  rw [baseChange_smul_baseChange, hC_v]

private lemma pointCastEquiv_map {K L : Type*} [Field K] [Field L] [DecidableEq L]
    [Algebra K L] {W₁ W₂ : WeierstrassCurve K} (h : W₁ = W₂)
    (σ : L →ₐ[K] L) (P : (W₁ ⁄ L).toAffine.Point) :
    pointCastEquiv (congrArg (fun V : WeierstrassCurve K ↦ V ⁄ L) h)
        (Affine.Point.map σ P) =
      Affine.Point.map σ
        (pointCastEquiv (congrArg (fun V : WeierstrassCurve K ↦ V ⁄ L) h) P) := by
  subst h; rfl

private lemma pointCastEquiv_self_symm {F : Type*} [Field F] [DecidableEq F]
    {V₁ V₂ : WeierstrassCurve F} (h₁ : V₁ = V₂) (h₂ : V₂ = V₁) (P : V₂.toAffine.Point) :
    pointCastEquiv h₁ (pointCastEquiv h₂ P) = P := by
  subst h₁; rfl

private lemma addEquivVariableChange_symm_map_baseChange
    {K L : Type*} [Field K] [Field L] [DecidableEq L] [Algebra K L]
    (W : WeierstrassCurve K) (C : VariableChange K) (σ : L →ₐ[K] L)
    (P : (W ⁄ L).toAffine.Point) :
    pointCastEquiv (baseChange_smul_baseChange (L := L) C W)
        ((Affine.Point.addEquivVariableChange (W ⁄ L) (C.baseChange L)).symm
          (Affine.Point.map σ P)) =
      Affine.Point.map (W' := C • W) σ
        (pointCastEquiv (baseChange_smul_baseChange (L := L) C W)
          ((Affine.Point.addEquivVariableChange (W ⁄ L) (C.baseChange L)).symm P)) := by
  set Q := (Affine.Point.addEquivVariableChange (W ⁄ L) (C.baseChange L)).symm P
  have hP : P = Affine.Point.addEquivVariableChange (W ⁄ L) (C.baseChange L) Q :=
    (AddEquiv.apply_symm_apply _ P).symm
  rw [hP]
  clear hP
  have hsymm : (Affine.Point.addEquivVariableChange (W ⁄ L) (C.baseChange L)).symm
      (Affine.Point.map σ (Affine.Point.addEquivVariableChange (W ⁄ L) (C.baseChange L) Q)) =
      pointCastEquiv (baseChange_smul_baseChange (L := L) C W).symm
        (Affine.Point.map (W' := C • W) σ
          (pointCastEquiv (baseChange_smul_baseChange (L := L) C W) Q)) := by
    rw [AddEquiv.symm_apply_eq]
    rcases Q with _ | ⟨x', y', hns'⟩
    · change Affine.Point.map σ (Affine.Point.addEquivVariableChange (W ⁄ L) (C.baseChange L) 0) =
        Affine.Point.addEquivVariableChange (W ⁄ L) (C.baseChange L)
          (pointCastEquiv _ (Affine.Point.map (W' := C • W) σ (pointCastEquiv _ 0)))
      simp only [map_zero]
    · simp only [pointCastEquiv_some, Affine.Point.map_some,
        Affine.Point.coe_addEquivVariableChange, Affine.Point.equivVariableChange_some,
        Affine.Point.some.injEq]
      have hC_u : algebraMap K L C.u = (C.baseChange L).u := rfl
      have hC_r : algebraMap K L C.r = (C.baseChange L).r := rfl
      have hC_s : algebraMap K L C.s = (C.baseChange L).s := rfl
      have hC_t : algebraMap K L C.t = (C.baseChange L).t := rfl
      refine ⟨?_, ?_⟩ <;>
      · simp only [map_add, map_mul, map_pow, ← hC_u, ← hC_r, ← hC_s, ← hC_t, σ.commutes]
  rw [hsymm]
  exact pointCastEquiv_self_symm (F := L) _ _ _

private noncomputable def minimalPointHomAlg (W : WeierstrassCurve ℚ) [W.IsElliptic]
    (p : ℕ) [Fact p.Prime] (ι : AlgebraicClosure ℚ →ₐ[ℚ] AlgebraicClosure ℚ_[p]) :
    (W ⁄ (AlgebraicClosure ℚ)).toAffine.Point →+
      (((W.baseChange ℚ_[p]).minimal 𝒪[ℚ_[p]]) ⁄ (AlgebraicClosure ℚ_[p])).toAffine.Point :=
  let W_p := W.baseChange ℚ_[p]
  let W_min := W_p.minimal 𝒪[ℚ_[p]]
  let C_v := (W_p.exists_smul_eq_minimal 𝒪[ℚ_[p]]).choose
  have h1 : W ⁄ (AlgebraicClosure ℚ_[p]) = W_p ⁄ (AlgebraicClosure ℚ_[p]) := by
    dsimp only [W_p]
    exact (map_baseChange W (IsScalarTower.toAlgHom ℚ ℚ_[p] (AlgebraicClosure ℚ_[p]))).symm
  have h2 : (C_v.baseChange (AlgebraicClosure ℚ_[p])) • (W_p ⁄ (AlgebraicClosure ℚ_[p])) =
      W_min ⁄ (AlgebraicClosure ℚ_[p]) :=
    baseChange_minimal_smul_eq W p
  have _ : (W ⁄ (AlgebraicClosure ℚ_[p])).IsElliptic := by rw [baseChange]; infer_instance
  have _ : (W_p ⁄ (AlgebraicClosure ℚ_[p])).IsElliptic := by rw [baseChange]; infer_instance
  have _ := isElliptic_minimal_baseChange W p
  (pointCastEquiv h2).toAddMonoidHom.comp <|
    (Affine.Point.addEquivVariableChange (W_p ⁄ (AlgebraicClosure ℚ_[p]))
      (C_v.baseChange (AlgebraicClosure ℚ_[p]))).symm.toAddMonoidHom.comp <|
    (pointCastEquiv h1).toAddMonoidHom.comp (Affine.Point.map (W' := W) ι)

private lemma minimalPointHomAlg_injective (W : WeierstrassCurve ℚ) [W.IsElliptic]
    (p : ℕ) [Fact p.Prime] (ι : AlgebraicClosure ℚ →ₐ[ℚ] AlgebraicClosure ℚ_[p]) :
    Function.Injective (minimalPointHomAlg W p ι) := by
  dsimp only [minimalPointHomAlg]
  simp only [AddMonoidHom.coe_comp, AddEquiv.coe_toAddMonoidHom]
  exact (pointCastEquiv _).injective.comp <|
    (Affine.Point.addEquivVariableChange _ _).symm.injective.comp <|
    (pointCastEquiv _).injective.comp (Affine.Point.map_injective (W' := W) ι)

private lemma minimalPointHomAlg_equivariant (W : WeierstrassCurve ℚ) [W.IsElliptic]
    (p : ℕ) [Fact p.Prime] (ι : AlgebraicClosure ℚ →ₐ[ℚ] AlgebraicClosure ℚ_[p])
    (σ : Field.absoluteGaloisGroup ℚ_[p]) (P : (W ⁄ (AlgebraicClosure ℚ)).toAffine.Point) :
    minimalPointHomAlg W p ι
        (Affine.Point.map (restrictAlgEquivFromLocal ι σ).toAlgHom P) =
      Affine.Point.map (σ : Gal(AlgebraicClosure ℚ_[p] / ℚ_[p])).toAlgHom
        (minimalPointHomAlg W p ι P) := by
  let σg : Gal(AlgebraicClosure ℚ_[p] / ℚ_[p]) := σ
  have hmap_ι : Affine.Point.map (W' := W) ι
      (Affine.Point.map (restrictAlgEquivFromLocal ι σ).toAlgHom P) =
      Affine.Point.map (W' := W) σg.toAlgHom (Affine.Point.map (W' := W) ι P) := by
    rcases P with _ | ⟨x, y, hns⟩
    · rfl
    · simp only [Affine.Point.map_some, Affine.Point.some.injEq]
      exact ⟨restrictAlgEquivFromLocal_apply ι σ x, restrictAlgEquivFromLocal_apply ι σ y⟩
  dsimp only [minimalPointHomAlg]
  simp only [AddMonoidHom.comp_apply, AddEquiv.coe_toAddMonoidHom]
  rw [hmap_ι]
  let W_p := W.baseChange ℚ_[p]
  have h1 : W ⁄ (AlgebraicClosure ℚ_[p]) = W_p ⁄ (AlgebraicClosure ℚ_[p]) :=
    (map_baseChange W (IsScalarTower.toAlgHom ℚ ℚ_[p] (AlgebraicClosure ℚ_[p]))).symm
  have hp1 : pointCastEquiv h1
      (Affine.Point.map (W' := W) σg.toAlgHom (Affine.Point.map (W' := W) ι P)) =
      Affine.Point.map (W' := W_p) σg.toAlgHom
        (pointCastEquiv h1 (Affine.Point.map (W' := W) ι P)) := by
    rcases Affine.Point.map (W' := W) ι P with _ | ⟨x, y, hns⟩
    · change pointCastEquiv h1 (Affine.Point.map (W' := W) σg.toAlgHom 0) =
        Affine.Point.map (W' := W_p) σg.toAlgHom (pointCastEquiv h1 0)
      simp only [map_zero]
    · simp only [pointCastEquiv_some, Affine.Point.map_some]
  rw [hp1]
  let C_v := (W_p.exists_smul_eq_minimal 𝒪[ℚ_[p]]).choose
  have hC_v : C_v • W_p = W_p.minimal 𝒪[ℚ_[p]] :=
    (W_p.exists_smul_eq_minimal 𝒪[ℚ_[p]]).choose_spec
  have hsm := addEquivVariableChange_symm_map_baseChange W_p C_v σg.toAlgHom
    (pointCastEquiv h1 (Affine.Point.map (W' := W) ι P))
  have hcast_eq : ∀ {V₁ V₂ : WeierstrassCurve ℚ_[p]}
      (h : V₁ = V₂) {V₀ : WeierstrassCurve (AlgebraicClosure ℚ_[p])}
      (h1' : V₀ = V₁ ⁄ (AlgebraicClosure ℚ_[p])) (h2' : V₀ = V₂ ⁄ (AlgebraicClosure ℚ_[p]))
      (Q : V₀.toAffine.Point),
      pointCastEquiv h2' Q =
        pointCastEquiv (congrArg (fun V : WeierstrassCurve ℚ_[p] ↦ V ⁄ (AlgebraicClosure ℚ_[p])) h)
          (pointCastEquiv h1' Q) := by
    intro V₁ V₂ h V₀ h1' h2' Q
    subst h h1'
    rfl
  rw [hcast_eq hC_v (baseChange_smul_baseChange (L := AlgebraicClosure ℚ_[p]) C_v W_p) _,
    hcast_eq hC_v (baseChange_smul_baseChange (L := AlgebraicClosure ℚ_[p]) C_v W_p) _,
    hsm, pointCastEquiv_map hC_v]

/-- The `ZMod p`-linear isomorphism `W(ℚ̄)[p] ≃ₗ[ZMod p] W_min(ℚ̄_p)[p]` induced by `ι` and the minimal-model variable change. -/
noncomputable def minimalTorsionEquivAlg (W : WeierstrassCurve ℚ) [W.IsElliptic]
    (p : ℕ) [hp : Fact p.Prime] (ι : AlgebraicClosure ℚ →ₐ[ℚ] AlgebraicClosure ℚ_[p]) :
    AddSubgroup.torsionBy (W ⁄ (AlgebraicClosure ℚ)).toAffine.Point (p : ℤ) ≃ₗ[ZMod p]
      AddSubgroup.torsionBy
        (((W.baseChange ℚ_[p]).minimal 𝒪[ℚ_[p]]) ⁄ (AlgebraicClosure ℚ_[p])).toAffine.Point (p : ℤ) :=
  let W_min := (W.baseChange ℚ_[p]).minimal 𝒪[ℚ_[p]]
  have _ : (W_min ⁄ (AlgebraicClosure ℚ_[p])).IsElliptic := isElliptic_minimal_baseChange W p
  let f_tor : AddSubgroup.torsionBy (W ⁄ (AlgebraicClosure ℚ)).toAffine.Point (p : ℤ) →+
      AddSubgroup.torsionBy (W_min ⁄ (AlgebraicClosure ℚ_[p])).toAffine.Point (p : ℤ) :=
    { toFun := fun P ↦ ⟨minimalPointHomAlg W p ι P.1, by
        change (p : ℤ) • minimalPointHomAlg W p ι P.1 = 0
        rw [← map_zsmul, show (p : ℤ) • P.1 = 0 from P.2, map_zero]⟩
      map_zero' := Subtype.ext (map_zero (minimalPointHomAlg W p ι))
      map_add' := fun P Q ↦ Subtype.ext (map_add (minimalPointHomAlg W p ι) P.1 Q.1) }
  have hf_inj : Function.Injective f_tor := fun P Q hPQ ↦ Subtype.ext <|
    minimalPointHomAlg_injective W p ι (congrArg Subtype.val hPQ)
  have hcard1 : Nat.card (AddSubgroup.torsionBy (W ⁄ (AlgebraicClosure ℚ)).toAffine.Point (p : ℤ)) =
      p ^ 2 := by
    simpa [Int.natAbs_natCast] using
      (W ⁄ (AlgebraicClosure ℚ)).natCard_torsionBy (n := (p : ℤ))
        (by exact_mod_cast hp.out.ne_zero)
  have hcard2 : Nat.card (AddSubgroup.torsionBy (W_min ⁄ (AlgebraicClosure ℚ_[p])).toAffine.Point (p : ℤ)) =
      p ^ 2 := by
    simpa [Int.natAbs_natCast] using
      (W_min ⁄ (AlgebraicClosure ℚ_[p])).natCard_torsionBy (n := (p : ℤ))
        (by exact_mod_cast hp.out.ne_zero)
  have : Finite (AddSubgroup.torsionBy (W ⁄ (AlgebraicClosure ℚ)).toAffine.Point (p : ℤ)) :=
    (W ⁄ (AlgebraicClosure ℚ)).finite_torsionBy (by exact_mod_cast hp.out.ne_zero)
  have : Finite (AddSubgroup.torsionBy (W_min ⁄ (AlgebraicClosure ℚ_[p])).toAffine.Point (p : ℤ)) :=
    (W_min ⁄ (AlgebraicClosure ℚ_[p])).finite_torsionBy (by exact_mod_cast hp.out.ne_zero)
  let _ := Fintype.ofFinite (AddSubgroup.torsionBy (W ⁄ (AlgebraicClosure ℚ)).toAffine.Point (p : ℤ))
  let _ := Fintype.ofFinite
    (AddSubgroup.torsionBy (W_min ⁄ (AlgebraicClosure ℚ_[p])).toAffine.Point (p : ℤ))
  have hf_bij : Function.Bijective f_tor :=
    (Fintype.bijective_iff_injective_and_card f_tor).mpr ⟨hf_inj, by
      simp only [← Nat.card_eq_fintype_card, hcard1, hcard2]⟩
  addEquivToZModLinearEquiv (AddEquiv.ofBijective f_tor hf_bij)

@[simp]
private lemma minimalTorsionEquivAlg_apply (W : WeierstrassCurve ℚ) [W.IsElliptic]
    (p : ℕ) [Fact p.Prime] (ι : AlgebraicClosure ℚ →ₐ[ℚ] AlgebraicClosure ℚ_[p])
    (P : AddSubgroup.torsionBy (W ⁄ (AlgebraicClosure ℚ)).toAffine.Point (p : ℤ)) :
    (minimalTorsionEquivAlg W p ι P :
        (((W.baseChange ℚ_[p]).minimal 𝒪[ℚ_[p]]) ⁄ (AlgebraicClosure ℚ_[p])).toAffine.Point) =
      minimalPointHomAlg W p ι P.1 := rfl

lemma minimalTorsionEquivAlg_equivariant (W : WeierstrassCurve ℚ) [W.IsElliptic]
    (p : ℕ) [hp : Fact p.Prime] (ι : AlgebraicClosure ℚ →ₐ[ℚ] AlgebraicClosure ℚ_[p])
    (σ : Field.absoluteGaloisGroup ℚ_[p])
    (P : AddSubgroup.torsionBy (W ⁄ (AlgebraicClosure ℚ)).toAffine.Point (p : ℤ)) :
    (minimalTorsionEquivAlg W p ι (torsionLinearEquivOfAlgEquiv W p (restrictAlgEquivFromLocal ι σ) P) :
        (((W.baseChange ℚ_[p]).minimal 𝒪[ℚ_[p]]) ⁄ (AlgebraicClosure ℚ_[p])).toAffine.Point) =
      Affine.Point.map (σ : Gal(AlgebraicClosure ℚ_[p] / ℚ_[p])).toAlgHom
        ((minimalTorsionEquivAlg W p ι P :
          (((W.baseChange ℚ_[p]).minimal 𝒪[ℚ_[p]]) ⁄ (AlgebraicClosure ℚ_[p])).toAffine.Point)) := by
  simp only [minimalTorsionEquivAlg_apply, coe_torsionLinearEquivOfAlgEquiv_apply,
    minimalPointHomAlg_equivariant]

lemma exists_normal_finiteDimensional_splitting {p : ℕ} [hp : Fact p.Prime]
    (W_min : WeierstrassCurve ℚ_[p]) [W_min.IsElliptic]
    (S_extra : Finset (AlgebraicClosure ℚ_[p])) :
    ∃ L : IntermediateField ℚ_[p] (AlgebraicClosure ℚ_[p]),
      FiniteDimensional ℚ_[p] L ∧ Normal ℚ_[p] L ∧
      (∀ z ∈ S_extra, z ∈ L) ∧
      ∀ P : AddSubgroup.torsionBy (W_min ⁄ (AlgebraicClosure ℚ_[p])).toAffine.Point (p : ℤ),
        ∃ P_L : AddSubgroup.torsionBy (W_min ⁄ L).toAffine.Point (p : ℤ),
          Affine.Point.map L.val P_L.1 = P.1 := by
  have : (W_min ⁄ (AlgebraicClosure ℚ_[p])).IsElliptic := by rw [baseChange]; infer_instance
  have : Finite (AddSubgroup.torsionBy (W_min ⁄ (AlgebraicClosure ℚ_[p])).toAffine.Point (p : ℤ)) :=
    (W_min ⁄ (AlgebraicClosure ℚ_[p])).finite_torsionBy (by exact_mod_cast hp.out.ne_zero)
  let _ := Fintype.ofFinite
    (AddSubgroup.torsionBy (W_min ⁄ (AlgebraicClosure ℚ_[p])).toAffine.Point (p : ℤ))
  let S_pts : Finset (AlgebraicClosure ℚ_[p]) :=
    S_extra ∪
      Finset.univ.image (fun P : AddSubgroup.torsionBy (W_min ⁄ (AlgebraicClosure ℚ_[p])).toAffine.Point (p : ℤ) ↦
        P.1.xCoord) ∪
      Finset.univ.image (fun P : AddSubgroup.torsionBy (W_min ⁄ (AlgebraicClosure ℚ_[p])).toAffine.Point (p : ℤ) ↦
        P.1.yCoord)
  let L₀ := IntermediateField.adjoin ℚ_[p] (S_pts : Set (AlgebraicClosure ℚ_[p]))
  have : FiniteDimensional ℚ_[p] L₀ :=
    IntermediateField.finiteDimensional_adjoin fun z _ ↦ Algebra.IsIntegral.isIntegral z
  let L := IntermediateField.normalClosure ℚ_[p] L₀ (AlgebraicClosure ℚ_[p])
  have hfin : FiniteDimensional ℚ_[p] L := inferInstance
  have hnorm : Normal ℚ_[p] L := inferInstance
  have hL₀L : L₀ ≤ L := IntermediateField.le_normalClosure L₀
  refine ⟨L, hfin, hnorm, fun z hz ↦ hL₀L (IntermediateField.subset_adjoin _ _ (by simp [S_pts, hz])), fun P ↦ ?_⟩
  have hx : P.1.xCoord ∈ L := hL₀L (IntermediateField.subset_adjoin _ _ (by
    simp only [S_pts, Finset.coe_union, Set.mem_union, Finset.mem_coe, Finset.mem_image,
      Finset.mem_univ, true_and]
    exact Or.inl (Or.inr ⟨P, rfl⟩)))
  have hy : P.1.yCoord ∈ L := hL₀L (IntermediateField.subset_adjoin _ _ (by
    simp only [S_pts, Finset.coe_union, Set.mem_union, Finset.mem_coe, Finset.mem_image,
      Finset.mem_univ, true_and]
    exact Or.inr ⟨P, rfl⟩))
  have _ : (W_min ⁄ L).IsElliptic := by rw [baseChange]; infer_instance
  obtain ⟨P_L, hP_L⟩ := (Affine.Point.exists_map_eq_iff P.1 L.val).mpr ⟨⟨⟨_, hx⟩, rfl⟩, ⟨⟨_, hy⟩, rfl⟩⟩
  have hP_tor : (p : ℤ) • P_L = 0 := Affine.Point.map_injective (W' := W_min) L.val <| by
    rw [map_zsmul, hP_L, map_zero]
    exact P.2
  exact ⟨⟨P_L, hP_tor⟩, hP_L⟩

end MinimalTransport

/-! ### Local torsion bridge and reduction kernel over a splitting field -/

section LocalTorsionBridge

lemma valuationSubring_isUnit_iff {F Γ₀ : Type*} [Field F]
    [LinearOrderedCommGroupWithZero Γ₀] (v : Valuation F Γ₀) (a : v.valuationSubring) :
    IsUnit a ↔ v (a : F) = 1 := by
  constructor
  · rintro ⟨u, rfl⟩
    refine le_antisymm u.1.2 ?_
    have h1 : v (u : F) * v (((u⁻¹ : (v.valuationSubring)ˣ) : v.valuationSubring) : F) = 1 := by
      rw [← map_mul, ← Subring.coe_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one,
        OneMemClass.coe_one, map_one]
    by_contra hlt
    push Not at hlt
    have h2 := mul_le_mul_of_nonneg_left (u⁻¹ : (v.valuationSubring)ˣ).1.2 (zero_le (a := v (u : F)))
    rw [h1, mul_one] at h2
    exact hlt.not_ge h2
  · intro ha
    have ha0 : (a : F) ≠ 0 := fun h0 ↦ by simp [h0] at ha
    refine ⟨⟨a, ⟨(a : F)⁻¹, by rw [Valuation.mem_valuationSubring_iff, map_inv₀, ha, inv_one]⟩,
      Subtype.ext (mul_inv_cancel₀ ha0), Subtype.ext (inv_mul_cancel₀ ha0)⟩, rfl⟩

/-- The canonical local ring homomorphism `𝒪[ℚ_[p]] →+* 𝒪[L]` into the valuation subring of `L / ℚ_[p]`. -/
@[expose]
noncomputable def padicToValuationSubring {p : ℕ} [Fact p.Prime]
    (L : IntermediateField ℚ_[p] (AlgebraicClosure ℚ_[p]))
    [ValuativeRel L] [Algebra ℚ_[p] L] [ValuativeExtension ℚ_[p] L] :
    𝒪[ℚ_[p]] →+* (ValuativeRel.valuation L).valuationSubring :=
  ((algebraMap ℚ_[p] L).comp (algebraMap 𝒪[ℚ_[p]] ℚ_[p])).codRestrict
    (ValuativeRel.valuation L).valuationSubring fun x ↦ by
      rw [Valuation.mem_valuationSubring_iff, ← map_one (ValuativeRel.valuation L),
        ← (ValuativeRel.valuation L).vle_iff_le, RingHom.comp_apply,
        ← map_one (algebraMap ℚ_[p] L), ValuativeExtension.vle_iff_vle,
        (ValuativeRel.valuation ℚ_[p]).vle_iff_le, map_one]
      exact (Valuation.mem_integer_iff _ _).mp x.2

lemma padicToValuationSubring_isLocalHom {p : ℕ} [Fact p.Prime]
    (L : IntermediateField ℚ_[p] (AlgebraicClosure ℚ_[p]))
    [ValuativeRel L] [Algebra ℚ_[p] L] [ValuativeExtension ℚ_[p] L] :
    IsLocalHom (padicToValuationSubring L) where
  map_nonunit a ha := by
    rw [valuationSubring_isUnit_iff] at ha
    change ValuativeRel.valuation L (algebraMap ℚ_[p] L (a : ℚ_[p])) = 1 at ha
    by_contra hnu
    rw [← mem_nonunits_iff, ← IsLocalRing.mem_maximalIdeal] at hnu
    exact (valuation_algebraMap_padic_lt_one_of_mem_maximalIdeal L hnu).ne ha

lemma charP_valuationSubring_residueField {p : ℕ} [hp : Fact p.Prime]
    (L : Type*) [Field L] [ValuativeRel L] [Algebra ℚ_[p] L] [ValuativeExtension ℚ_[p] L] :
    CharP (ResidueField (ValuativeRel.valuation L).valuationSubring) p := by
  refine (CharP.charP_iff_prime_eq_zero hp.out).mpr ?_
  rw [← map_natCast (residue (ValuativeRel.valuation L).valuationSubring),
    residue_eq_zero_iff, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff,
    valuationSubring_isUnit_iff]
  have hp_vlt : ValuativeRel.valuation L (p : L) < 1 := by
    simpa [map_natCast] using
      valuation_algebraMap_padic_lt_one_of_mem_maximalIdeal L (natCast_p_mem_maximalIdeal_padic (p := p))
  exact ne_of_lt hp_vlt

/-- Predicate asserting that all `p`-torsion points of `W_min` over `ℚ̄_p` are defined over `L`. -/
abbrev TorsionSplits {p : ℕ} [Fact p.Prime] (W_min : WeierstrassCurve ℚ_[p])
    (L : IntermediateField ℚ_[p] (AlgebraicClosure ℚ_[p])) : Prop :=
  ∀ P : AddSubgroup.torsionBy (W_min ⁄ (AlgebraicClosure ℚ_[p])).toAffine.Point (p : ℤ),
    ∃ P_L : AddSubgroup.torsionBy (W_min ⁄ L).toAffine.Point (p : ℤ),
      Affine.Point.map L.val P_L.1 = P.1

/-- Base change of `C_min` to the completion `F_u` of `L` matches `(W_min ⁄ L) ⁄ F_u`. -/
lemma padicToCompletionInt_baseChange_eq {p : ℕ} [Fact p.Prime]
    (W_min : WeierstrassCurve ℚ_[p]) [IsIntegral 𝒪[ℚ_[p]] W_min]
    (L : IntermediateField ℚ_[p] (AlgebraicClosure ℚ_[p]))
    [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L] [ValuativeExtension ℚ_[p] L] :
    ((integralModel 𝒪[ℚ_[p]] W_min).map (padicToCompletionInt L)) ⁄
        ((TauCeti.maximalPrime L).adicCompletion L) =
      (W_min ⁄ L) ⁄ ((TauCeti.maximalPrime L).adicCompletion L) := by
  rw [baseChange, baseChange, baseChange, WeierstrassCurve.map_map, WeierstrassCurve.map_map]
  conv_rhs => rw [← baseChange_integralModel_eq 𝒪[ℚ_[p]] W_min]
  rw [baseChange, WeierstrassCurve.map_map]
  congr 1

/-- Base change of `W_min`'s minimal integral model to `L / ℚ_[p]` shows `W_min ⁄ L` is integral
over `v_L.valuationSubring`. -/
lemma isIntegral_baseChange_valuationSubring {p : ℕ} [Fact p.Prime]
    (W_min : WeierstrassCurve ℚ_[p])
    (hgood : W_min.HasGoodReduction 𝒪[ℚ_[p]])
    (L : IntermediateField ℚ_[p] (AlgebraicClosure ℚ_[p]))
    [ValuativeRel L] [Algebra ℚ_[p] L] [ValuativeExtension ℚ_[p] L] :
    IsIntegral (ValuativeRel.valuation L).valuationSubring (W_min ⁄ L).toAffine := by
  have : IsMinimal 𝒪[ℚ_[p]] W_min := hgood.toIsMinimal
  refine ⟨((integralModel 𝒪[ℚ_[p]] W_min).map (padicToValuationSubring L)).toAffine, ?_⟩
  apply congrArg WeierstrassCurve.toAffine
  rw [baseChange, baseChange]
  conv_lhs => rw [← baseChange_integralModel_eq 𝒪[ℚ_[p]] W_min, baseChange, WeierstrassCurve.map_map]
  rw [WeierstrassCurve.map_map]
  congr 1

/-- Base change of `W_min`'s minimal integral model to `v_L.valuationSubring` over `L / ℚ_[p]`
identifies `integralModel v_L.valuationSubring (W_min ⁄ L)` with
`(integralModel 𝒪[ℚ_[p]] W_min).map (padicToValuationSubring L)` and yields a unit discriminant. -/
lemma integralModel_valuationSubring_baseChange {p : ℕ} [Fact p.Prime]
    (W_min : WeierstrassCurve ℚ_[p])
    (hgood : W_min.HasGoodReduction 𝒪[ℚ_[p]])
    (L : IntermediateField ℚ_[p] (AlgebraicClosure ℚ_[p]))
    [ValuativeRel L] [Algebra ℚ_[p] L] [ValuativeExtension ℚ_[p] L]
    [IsIntegral (ValuativeRel.valuation L).valuationSubring (W_min ⁄ L).toAffine] :
    integralModel (ValuativeRel.valuation L).valuationSubring (W_min ⁄ L) =
        (integralModel 𝒪[ℚ_[p]] W_min).map (padicToValuationSubring L) ∧
      IsUnit (integralModel (ValuativeRel.valuation L).valuationSubring (W_min ⁄ L).toAffine).Δ := by
  have : IsMinimal 𝒪[ℚ_[p]] W_min := hgood.toIsMinimal
  let v_L := ValuativeRel.valuation L
  let C_min := integralModel 𝒪[ℚ_[p]] W_min
  let φ_vL := padicToValuationSubring L
  have h_vL_eq : (C_min.map φ_vL) ⁄ L = W_min ⁄ L := by
    rw [baseChange, baseChange, WeierstrassCurve.map_map]
    conv_rhs => rw [← baseChange_integralModel_eq 𝒪[ℚ_[p]] W_min, baseChange, WeierstrassCurve.map_map]
    congr 1
  have : FaithfulSMul v_L.valuationSubring L := ⟨fun h ↦ Subtype.ext <| by
    have h1 := h 1
    rw [Algebra.smul_def, Algebra.smul_def, mul_one, mul_one] at h1
    exact h1⟩
  have hI : integralModel v_L.valuationSubring (W_min ⁄ L) = C_min.map φ_vL :=
    integralModel_eq_of_baseChange_eq h_vL_eq
  refine ⟨hI, ?_⟩
  change IsUnit (integralModel v_L.valuationSubring (W_min ⁄ L)).Δ
  rw [hI, WeierstrassCurve.map_Δ]
  exact ((hasGoodReduction_iff_isUnit_integralModel_Δ 𝒪[ℚ_[p]] W_min).mp hgood).map φ_vL

/-- The `ZMod p`-linear isomorphism `W(ℚ̄)[p] ≃ₗ[ZMod p] W_min(L)[p]` over a splitting field `L / ℚ_[p]`. -/
noncomputable def localTorsionEquiv (W : WeierstrassCurve ℚ) [W.IsElliptic]
    (p : ℕ) [hp : Fact p.Prime] (ι : AlgebraicClosure ℚ →ₐ[ℚ] AlgebraicClosure ℚ_[p])
    (L : IntermediateField ℚ_[p] (AlgebraicClosure ℚ_[p]))
    (hsplit : TorsionSplits ((W.baseChange ℚ_[p]).minimal 𝒪[ℚ_[p]]) L) :
    AddSubgroup.torsionBy (W ⁄ (AlgebraicClosure ℚ)).toAffine.Point (p : ℤ) ≃ₗ[ZMod p]
      AddSubgroup.torsionBy
        (((W.baseChange ℚ_[p]).minimal 𝒪[ℚ_[p]]) ⁄ L).toAffine.Point (p : ℤ) :=
  let W_min := (W.baseChange ℚ_[p]).minimal 𝒪[ℚ_[p]]
  have _ : (W_min ⁄ (AlgebraicClosure ℚ_[p])).IsElliptic := isElliptic_minimal_baseChange W p
  have _ : (W_min ⁄ L).IsElliptic := by rw [baseChange]; infer_instance
  let liftL : AddSubgroup.torsionBy (W_min ⁄ L).toAffine.Point (p : ℤ) →+
      AddSubgroup.torsionBy (W_min ⁄ (AlgebraicClosure ℚ_[p])).toAffine.Point (p : ℤ) :=
    { toFun := fun P_L ↦ ⟨Affine.Point.map L.val P_L.1, by
        change (p : ℤ) • Affine.Point.map (W' := W_min) L.val P_L.1 = 0
        rw [← map_zsmul (Affine.Point.map (W' := W_min) L.val) (p : ℤ) P_L.1,
          show (p : ℤ) • P_L.1 = 0 from P_L.2, map_zero]⟩
      map_zero' := Subtype.ext (map_zero _)
      map_add' := fun P Q ↦ Subtype.ext (map_add _ P.1 Q.1) }
  have hbij : Function.Bijective liftL :=
    ⟨fun P Q hPQ ↦ Subtype.ext <| Affine.Point.map_injective (W' := W_min) L.val
        (congrArg Subtype.val hPQ),
      fun P ↦ by
        obtain ⟨P_L, hP_L⟩ := hsplit P
        exact ⟨P_L, Subtype.ext hP_L⟩⟩
  let e_alg_L := addEquivToZModLinearEquiv (AddEquiv.ofBijective liftL hbij)
  (minimalTorsionEquivAlg W p ι).trans e_alg_L.symm

lemma localTorsionEquiv_equivariant (W : WeierstrassCurve ℚ) [W.IsElliptic]
    (p : ℕ) [hp : Fact p.Prime] (ι : AlgebraicClosure ℚ →ₐ[ℚ] AlgebraicClosure ℚ_[p])
    (L : IntermediateField ℚ_[p] (AlgebraicClosure ℚ_[p])) [Normal ℚ_[p] L]
    (hsplit : TorsionSplits ((W.baseChange ℚ_[p]).minimal 𝒪[ℚ_[p]]) L)
    (σ : Field.absoluteGaloisGroup ℚ_[p])
    (P : AddSubgroup.torsionBy (W ⁄ (AlgebraicClosure ℚ)).toAffine.Point (p : ℤ)) :
    localTorsionEquiv W p ι L hsplit
        (torsionLinearEquivOfAlgEquiv W p (restrictAlgEquivFromLocal ι σ) P) =
      torsionLinearEquivOfAlgEquiv ((W.baseChange ℚ_[p]).minimal 𝒪[ℚ_[p]]) p
        (σ.restrictNormal L) (localTorsionEquiv W p ι L hsplit P) := by
  let W_min := (W.baseChange ℚ_[p]).minimal 𝒪[ℚ_[p]]
  have _ : (W_min ⁄ L).IsElliptic := by rw [baseChange]; infer_instance
  apply Subtype.ext
  apply Affine.Point.map_injective (W' := W_min) L.val
  have h1 : ∀ Q : AddSubgroup.torsionBy (W ⁄ (AlgebraicClosure ℚ)).toAffine.Point (p : ℤ),
      Affine.Point.map L.val (localTorsionEquiv W p ι L hsplit Q).1 =
        (minimalTorsionEquivAlg W p ι Q).1 := by
    intro Q
    have he_inv : ∀ (e : AddSubgroup.torsionBy (W_min ⁄ L).toAffine.Point (p : ℤ) ≃ₗ[ZMod p]
          AddSubgroup.torsionBy (W_min ⁄ (AlgebraicClosure ℚ_[p])).toAffine.Point (p : ℤ))
        (he : ∀ x, (e x).1 = Affine.Point.map L.val x.1),
        Affine.Point.map L.val (e.symm (minimalTorsionEquivAlg W p ι Q)).1 =
          (minimalTorsionEquivAlg W p ι Q).1 := by
      intro e he
      rw [← he, e.apply_symm_apply]
    exact he_inv _ (fun _ ↦ rfl)
  rw [h1, minimalTorsionEquivAlg_equivariant W p ι σ P]
  have hcoe : (torsionLinearEquivOfAlgEquiv W_min p (σ.restrictNormal L)
      (localTorsionEquiv W p ι L hsplit P)).1 =
      Affine.Point.map (σ.restrictNormal L).toAlgHom
        (localTorsionEquiv W p ι L hsplit P).1 := by
    simp only [coe_torsionLinearEquivOfAlgEquiv_apply]
  rw [hcoe, Affine.Point.map_map, ← h1 P, Affine.Point.map_map]
  have hf : L.val.comp (σ.restrictNormal L).toAlgHom =
      (σ : AlgebraicClosure ℚ_[p] ≃ₐ[ℚ_[p]] AlgebraicClosure ℚ_[p]).toAlgHom.comp L.val :=
    AlgHom.ext fun z ↦ AlgEquiv.restrictNormal_commutes σ L z
  rw [hf]

lemma localGalRepGL_eq_conj_toMatrix {W : WeierstrassCurve ℚ} [W.IsElliptic]
    {p : ℕ} [hp : Fact p.Prime] {ι : AlgebraicClosure ℚ →ₐ[ℚ] AlgebraicClosure ℚ_[p]}
    (L : IntermediateField ℚ_[p] (AlgebraicClosure ℚ_[p])) [Normal ℚ_[p] L]
    (hsplit : TorsionSplits ((W.baseChange ℚ_[p]).minimal 𝒪[ℚ_[p]]) L)
    (b : Module.Basis (Fin 2) (ZMod p)
      (AddSubgroup.torsionBy (W ⁄ (AlgebraicClosure ℚ)).toAffine.Point (p : ℤ)))
    (b_L : Module.Basis (Fin 2) (ZMod p)
      (AddSubgroup.torsionBy
        (((W.baseChange ℚ_[p]).minimal 𝒪[ℚ_[p]]) ⁄ L).toAffine.Point (p : ℤ))) :
    ∃ g : GL (Fin 2) (ZMod p), ∀ σ : Field.absoluteGaloisGroup ℚ_[p],
      (g * localGalRepGL W p b ι σ * g⁻¹).val =
        LinearMap.toMatrix b_L b_L
          (torsionLinearEquivOfAlgEquiv ((W.baseChange ℚ_[p]).minimal 𝒪[ℚ_[p]]) p
            (σ.restrictNormal L)).toLinearMap := by
  let e_L := localTorsionEquiv W p ι L hsplit
  let b' := b_L.map e_L.symm
  obtain ⟨g, hg⟩ := localGalRepGL_conj_basis W p ι b b'
  refine ⟨g, fun σ ↦ ?_⟩
  let σg : Gal(AlgebraicClosure ℚ_[p] / ℚ_[p]) := σ
  rw [← hg σ, localGalRepGL_apply, coe_galRepGL]
  change LinearMap.toMatrix b' b'
      (torsionLinearEquivOfAlgEquiv W p (restrictAlgEquivFromLocal ι σ)).toLinearMap =
    LinearMap.toMatrix b_L b_L
      (torsionLinearEquivOfAlgEquiv _ p (σg.restrictNormal L)).toLinearMap
  ext i j
  rw [LinearMap.toMatrix_apply, LinearMap.toMatrix_apply]
  have heq : (torsionLinearEquivOfAlgEquiv W p (restrictAlgEquivFromLocal ι σ)).toLinearMap (b' j) =
      e_L.symm ((torsionLinearEquivOfAlgEquiv ((W.baseChange ℚ_[p]).minimal 𝒪[ℚ_[p]]) p
        (σg.restrictNormal L)).toLinearMap (b_L j)) := by
    apply e_L.injective
    rw [e_L.apply_symm_apply]
    change localTorsionEquiv W p ι L hsplit
        (torsionLinearEquivOfAlgEquiv W p (restrictAlgEquivFromLocal ι σ) (e_L.symm (b_L j))) = _
    rw [localTorsionEquiv_equivariant]
    change torsionLinearEquivOfAlgEquiv _ p (σg.restrictNormal L) (e_L (e_L.symm (b_L j))) = _
    rw [e_L.apply_symm_apply]; rfl
  rw [heq]
  change ((b_L.map e_L.symm).repr (e_L.symm _)) i = _
  simp [Module.Basis.map_repr]

private lemma basis_repr_map_eq_iff {p : ℕ} [hp : Fact p.Prime] {V : Type*}
    [AddCommGroup V] [Module (ZMod p) V] (b : Module.Basis (Fin 2) (ZMod p) V)
    (T : V →ₗ[ZMod p] V) :
    (LinearMap.toMatrix b b T 1 0 = 0 ↔ T (b 0) ∈ Submodule.span (ZMod p) {b 0}) ∧
    (LinearMap.toMatrix b b T 1 1 = 1 ↔ T (b 1) - b 1 ∈ Submodule.span (ZMod p) {b 0}) := by
  have hspan : ∀ v : V, v ∈ Submodule.span (ZMod p) {b 0} ↔ b.repr v 1 = 0 := by
    intro v
    rw [Submodule.mem_span_singleton]
    constructor
    · rintro ⟨c, hc⟩
      rw [← hc, map_smul, b.repr_self, Finsupp.smul_apply,
        Finsupp.single_eq_of_ne (by decide), smul_eq_mul, mul_zero]
    · intro h1
      refine ⟨b.repr v 0, ?_⟩
      have hv := b.sum_repr v
      rw [Fin.sum_univ_two, h1, zero_smul, add_zero] at hv
      exact hv
  constructor
  · rw [LinearMap.toMatrix_apply, hspan]
  · rw [LinearMap.toMatrix_apply, hspan, map_sub, Finsupp.coe_sub, Pi.sub_apply,
      b.repr_self, Finsupp.single_eq_same, sub_eq_zero]

lemma card_roots_X_pow_sub_X_le {k : Type*} [Field k] {q : ℕ} (hq : 2 ≤ q) :
    Nat.card {x : k // x ^ q = x} ≤ q := by
  classical
  let f : Polynomial k := Polynomial.X ^ q - Polynomial.X
  have hf0 : f ≠ 0 := Polynomial.X_pow_sub_X_ne_zero (by omega : 1 < q)
  have hdeg : f.natDegree ≤ q :=
    (Polynomial.natDegree_sub_le _ _).trans (max_le (Polynomial.natDegree_X_pow_le q)
      (Polynomial.natDegree_X_le.trans (by omega)))
  let ι : {x : k // x ^ q = x} → f.roots.toFinset := fun x ↦ ⟨x.1, by
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hf0, Polynomial.IsRoot.def]
    simp [f, x.2, sub_self]⟩
  have hι : Function.Injective ι :=
    fun x y h ↦ Subtype.ext (congrArg (Subtype.val : f.roots.toFinset → k) h)
  have hcard : Nat.card {x : k // x ^ q = x} ≤ f.roots.toFinset.card := by
    calc Nat.card {x : k // x ^ q = x}
        ≤ Nat.card f.roots.toFinset := Nat.card_le_card_of_injective ι hι
      _ = f.roots.toFinset.card := by rw [Nat.card_eq_fintype_card, Fintype.card_coe]
  exact hcard.trans ((f.roots.toFinset_card_le).trans ((Polynomial.card_roots' f).trans hdeg))

/-- Embed `W_min(L)` into `W_min(F_u)` where `F_u` is the completion of `L` at its maximal prime. -/
@[expose]
noncomputable def pointToCompletion {p : ℕ} [Fact p.Prime]
    (W_min : WeierstrassCurve ℚ_[p])
    (L : IntermediateField ℚ_[p] (AlgebraicClosure ℚ_[p]))
    [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L] :
    (W_min ⁄ L).toAffine.Point →+
      ((W_min ⁄ L) ⁄ ((TauCeti.maximalPrime L).adicCompletion L)).toAffine.Point :=
  (Affine.Point.map (W' := (W_min ⁄ L).toAffine)
    (Algebra.ofId L ((TauCeti.maximalPrime L).adicCompletion L))).comp
    (Affine.Point.equivBaseChangeSelf (W_min ⁄ L).toAffine).toAddMonoidHom

lemma pointToCompletion_injective {p : ℕ} [Fact p.Prime]
    (W_min : WeierstrassCurve ℚ_[p])
    (L : IntermediateField ℚ_[p] (AlgebraicClosure ℚ_[p]))
    [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L] :
    Function.Injective (pointToCompletion W_min L) :=
  (Affine.Point.map_injective _).comp (Affine.Point.equivBaseChangeSelf _).injective

@[simp]
lemma xCoord_pointToCompletion {p : ℕ} [Fact p.Prime]
    (W_min : WeierstrassCurve ℚ_[p])
    (L : IntermediateField ℚ_[p] (AlgebraicClosure ℚ_[p]))
    [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L]
    (P : (W_min ⁄ L).toAffine.Point) :
    (pointToCompletion W_min L P).xCoord =
      algebraMap (↥L) ((TauCeti.maximalPrime L).adicCompletion L) P.xCoord := by
  rw [pointToCompletion, AddMonoidHom.comp_apply, AddEquiv.coe_toAddMonoidHom,
    Affine.Point.xCoord_map, Affine.Point.xCoord_equivBaseChangeSelf]
  rfl

@[simp]
lemma yCoord_pointToCompletion {p : ℕ} [Fact p.Prime]
    (W_min : WeierstrassCurve ℚ_[p])
    (L : IntermediateField ℚ_[p] (AlgebraicClosure ℚ_[p]))
    [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L]
    (P : (W_min ⁄ L).toAffine.Point) :
    (pointToCompletion W_min L P).yCoord =
      algebraMap (↥L) ((TauCeti.maximalPrime L).adicCompletion L) P.yCoord := by
  rw [pointToCompletion, AddMonoidHom.comp_apply, AddEquiv.coe_toAddMonoidHom,
    Affine.Point.yCoord_map, Affine.Point.yCoord_equivBaseChangeSelf]
  rfl

lemma point_mem_kerReduction_of_eq_zero_or_valuation_lt_one {p : ℕ} [Fact p.Prime]
    (W_min : WeierstrassCurve ℚ_[p]) [IsIntegral 𝒪[ℚ_[p]] W_min]
    (L : IntermediateField ℚ_[p] (AlgebraicClosure ℚ_[p]))
    [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L]
    [ValuativeExtension ℚ_[p] L]
    (h_cu_ell : (((integralModel 𝒪[ℚ_[p]] W_min).map (padicToCompletionInt L)) ⁄
        ((TauCeti.maximalPrime L).adicCompletion L)).IsElliptic)
    (h_cu_eq : ((integralModel 𝒪[ℚ_[p]] W_min).map (padicToCompletionInt L)) ⁄
        ((TauCeti.maximalPrime L).adicCompletion L) =
      (W_min ⁄ L) ⁄ ((TauCeti.maximalPrime L).adicCompletion L))
    (P : (W_min ⁄ L).toAffine.Point)
    (hred : P = 0 ∨ 1 < (ValuativeRel.valuation L) P.xCoord) :
    pointCastEquiv h_cu_eq.symm (pointToCompletion W_min L P) ∈
      ((integralModel 𝒪[ℚ_[p]] W_min).map (padicToCompletionInt L)).kerReduction
        (TauCeti.maximalPrime L) := by
  have _ := h_cu_ell
  let u := TauCeti.maximalPrime L
  let F_u := u.adicCompletion L
  let C_u := (integralModel 𝒪[ℚ_[p]] W_min).map (padicToCompletionInt L)
  rw [C_u.mem_kerReduction_iff u, Affine.Point.reduction_eq_zero_iff]
  rcases hred with hP0 | hx
  · left
    rw [hP0, map_zero, map_zero]
  · right
    rw [xCoord_pointCastEquiv, xCoord_pointToCompletion]
    change 1 < Valued.v (P.xCoord : F_u)
    rw [u.valuedAdicCompletion_eq_valuation', ← not_le]
    intro hle
    exact hx.not_ge ((TauCeti.isEquiv_valuation_maximalPrime L).le_one_iff_le_one.mp hle)

lemma padic_uniformizer_root_props {p : ℕ} [hp : Fact p.Prime]
    (L : IntermediateField ℚ_[p] (AlgebraicClosure ℚ_[p]))
    [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L]
    [ValuativeExtension ℚ_[p] L]
    {m : ℕ} (hm0 : 0 < m)
    (a : 𝒪[ℚ_[p]]) (ha_unit : IsUnit a)
    (ϖ₀ : AlgebraicClosure ℚ_[p])
    (hϖ₀ : ϖ₀ ^ m = algebraMap ℚ_[p] (AlgebraicClosure ℚ_[p]) (-(p : ℚ_[p]) / (a : ℚ_[p])))
    (hϖ₀L : ϖ₀ ∈ L) :
    let u := TauCeti.maximalPrime L
    let F_u := u.adicCompletion L
    let O_u := u.adicCompletionIntegers L
    let φ_u := padicToCompletionInt L
    let ϖ_u : F_u := algebraMap L F_u ⟨ϖ₀, hϖ₀L⟩
    ϖ_u ^ m = -(p : F_u) / ((φ_u a : O_u) : F_u) ∧
      ϖ_u ≠ 0 ∧ Valued.v ϖ_u < 1 := by
  intro u F_u O_u φ_u ϖ_u
  have hϖ_u_eq : ϖ_u ^ m = -(p : F_u) / ((φ_u a : O_u) : F_u) := by
    have hL_pow : (⟨ϖ₀, hϖ₀L⟩ : L) ^ m = algebraMap ℚ_[p] L (-(p : ℚ_[p]) / (a : ℚ_[p])) := by
      apply L.val.injective
      simpa [map_pow] using hϖ₀
    have hL_div : algebraMap ℚ_[p] L (-(p : ℚ_[p]) / (a : ℚ_[p])) =
        -(p : L) / algebraMap ℚ_[p] L (a : ℚ_[p]) := by
      rw [map_div₀, map_neg, map_natCast]
    have hFu_div : algebraMap L F_u (-(p : L) / algebraMap ℚ_[p] L (a : ℚ_[p])) =
        -(p : F_u) / ((φ_u a : O_u) : F_u) := by
      rw [map_div₀, map_neg, map_natCast]
      rfl
    calc ϖ_u ^ m = algebraMap L F_u ((⟨ϖ₀, hϖ₀L⟩ : L) ^ m) := (map_pow _ _ _).symm
      _ = algebraMap L F_u (algebraMap ℚ_[p] L (-(p : ℚ_[p]) / (a : ℚ_[p]))) := by rw [hL_pow]
      _ = -(p : F_u) / ((φ_u a : O_u) : F_u) := by rw [hL_div, hFu_div]
  have hp_vlt_Fu : Valued.v (p : F_u) < 1 := by
    rw [← map_natCast (algebraMap L F_u)]
    change Valued.v (((p : L) : F_u)) < 1
    rw [u.valuedAdicCompletion_eq_valuation',
      (TauCeti.isEquiv_valuation_maximalPrime L).lt_one_iff_lt_one]
    simpa [map_natCast] using
      valuation_algebraMap_padic_lt_one_of_mem_maximalIdeal L (natCast_p_mem_maximalIdeal_padic (p := p))
  have hϖ_u_ne : ϖ_u ≠ 0 := by
    intro h0
    have h0' : ϖ_u ^ m = 0 := by rw [h0, zero_pow hm0.ne']
    rw [hϖ_u_eq] at h0'
    have ha_ne : ((φ_u a : O_u) : F_u) ≠ 0 :=
      (ha_unit.map ((algebraMap O_u F_u).comp φ_u)).ne_zero
    have hnum : -(p : F_u) = 0 := (div_eq_zero_iff.mp h0').resolve_right ha_ne
    have hp_ne_Fu : (p : F_u) ≠ 0 := Nat.cast_ne_zero.mpr hp.out.ne_zero
    exact hp_ne_Fu (neg_eq_zero.mp hnum)
  have hϖ_u_lt : Valued.v ϖ_u < 1 := by
    have hv_den : Valued.v ((φ_u a : O_u) : F_u) = 1 :=
      HeightOneSpectrum.adicCompletionIntegers.isUnit_iff_valued_eq_one.mp (ha_unit.map φ_u)
    have hv_pow : Valued.v (ϖ_u ^ m) < 1 := by
      rw [hϖ_u_eq, _root_.map_div₀, Valuation.map_neg, hv_den, div_one]
      exact hp_vlt_Fu
    rw [(Valued.v : Valuation F_u _).map_pow] at hv_pow
    by_contra hge
    rw [not_lt] at hge
    exact not_lt_of_ge (one_le_pow₀ hge) hv_pow
  exact ⟨hϖ_u_eq, hϖ_u_ne, hϖ_u_lt⟩

end LocalTorsionBridge

/-! ### Ordinary reduction: upper-triangular inertia action -/

section OrdinaryInertia

lemma coeff_nsmulSeries_map_eq {R S : Type*} [CommRing R] [CommRing S]
    (φ : R →+* S) (C : WeierstrassCurve R) (n m : ℕ) (a : R)
    (ha : PowerSeries.coeff n ((formalGroup C).nsmulSeries m) = a) :
    PowerSeries.coeff n ((formalGroup (C.map φ)).nsmulSeries m) = φ a := by
  rw [map_formalGroup, FormalGroup.coeff_nsmulSeries_map, ha]

lemma residue_pow_eq_one_of_sub_valued_lt_one {A : Type*} [CommRing A]
    [IsDedekindDomain A] {F : Type*} [Field F] [Algebra A F] [IsFractionRing A F]
    (u : HeightOneSpectrum A) (C_u : WeierstrassCurve (u.adicCompletionIntegers F))
    (ϖ_u : u.adicCompletion F) (hϖ0 : ϖ_u ≠ 0) (hϖ_lt : Valued.v ϖ_u < 1)
    (H : AddSubgroup (C_u.FormalGroupPoint (maximalIdeal (u.adicCompletionIntegers F))))
    (hH_le : ∀ P ∈ H, Valued.v ((P : u.adicCompletionIntegers F) : u.adicCompletion F) ≤ Valued.v ϖ_u)
    (P : H) (m : ℕ)
    (hsub : Valued.v ((((P.1 : u.adicCompletionIntegers F) : u.adicCompletion F) / ϖ_u) ^ m - 1) < 1) :
    formalParamResidueHom u C_u ϖ_u hϖ0 hϖ_lt H hH_le P ^ m = 1 := by
  let O_u := u.adicCompletionIntegers F
  rw [← sub_eq_zero]
  change residue O_u ⟨_, _⟩ ^ m - 1 = 0
  rw [← map_pow, ← map_one (residue O_u), ← map_sub, residue_eq_zero_iff,
    IsLocalRing.mem_maximalIdeal, mem_nonunits_iff,
    HeightOneSpectrum.adicCompletionIntegers.isUnit_iff_valued_eq_one.not]
  exact ne_of_lt (by simpa using hsub)

lemma residue_pow_self_of_sub_valued_lt_one {A : Type*} [CommRing A]
    [IsDedekindDomain A] {F : Type*} [Field F] [Algebra A F] [IsFractionRing A F]
    (u : HeightOneSpectrum A) (C_u : WeierstrassCurve (u.adicCompletionIntegers F))
    (ϖ_u : u.adicCompletion F) (hϖ0 : ϖ_u ≠ 0) (hϖ_lt : Valued.v ϖ_u < 1)
    (H : AddSubgroup (C_u.FormalGroupPoint (maximalIdeal (u.adicCompletionIntegers F))))
    (hH_le : ∀ P ∈ H, Valued.v ((P : u.adicCompletionIntegers F) : u.adicCompletion F) ≤ Valued.v ϖ_u)
    (P : H) {q : ℕ} (hq1 : 1 ≤ q)
    (hsub : Valued.v ((((P.1 : u.adicCompletionIntegers F) : u.adicCompletion F) / ϖ_u) ^ (q - 1) - 1) < 1) :
    formalParamResidueHom u C_u ϖ_u hϖ0 hϖ_lt H hH_le P ^ q =
      formalParamResidueHom u C_u ϖ_u hϖ0 hϖ_lt H hH_le P := by
  have h1 := residue_pow_eq_one_of_sub_valued_lt_one u C_u ϖ_u hϖ0 hϖ_lt H hH_le P (q - 1) hsub
  rw [← Nat.sub_add_cancel hq1, pow_succ, h1, one_mul]

lemma formalGroup_torsion_param_residue_props {A : Type*} [CommRing A]
    [IsDedekindDomain A] {F : Type*} [Field F] [Algebra A F] [IsFractionRing A F]
    (u : HeightOneSpectrum A)
    (C_u : WeierstrassCurve (u.adicCompletionIntegers F))
    {p q : ℕ} (hq2 : 2 ≤ q) (hp_ne : (p : u.adicCompletion F) ≠ 0)
    (hdvd : ∀ k, k < q → (p : u.adicCompletionIntegers F) ∣
      PowerSeries.coeff k ((formalGroup C_u).nsmulSeries p))
    {a_q : u.adicCompletionIntegers F} (haq_unit : IsUnit a_q)
    (haq_eq : PowerSeries.coeff q ((formalGroup C_u).nsmulSeries p) = a_q)
    (ϖ_u : u.adicCompletion F) (hϖ0 : ϖ_u ≠ 0) (hϖ_lt : Valued.v ϖ_u < 1)
    (hϖ : ϖ_u ^ (q - 1) = -(p : u.adicCompletion F) / (a_q : u.adicCompletion F))
    (H : AddSubgroup (C_u.FormalGroupPoint (maximalIdeal (u.adicCompletionIntegers F))))
    (hH_tor : ∀ P ∈ H, p • P = 0) :
    ∃ (hH_le : ∀ P ∈ H,
        Valued.v ((P : u.adicCompletionIntegers F) : u.adicCompletion F) ≤ Valued.v ϖ_u),
      Function.Injective (formalParamResidueHom u C_u ϖ_u hϖ0 hϖ_lt H hH_le) ∧
      (∀ P : H, (formalParamResidueHom u C_u ϖ_u hϖ0 hϖ_lt H hH_le P) ^ q =
        formalParamResidueHom u C_u ϖ_u hϖ0 hϖ_lt H hH_le P) := by
  have hH_aux : ∀ P ∈ H, P ≠ 0 →
      Valued.v ((P : u.adicCompletionIntegers F) : u.adicCompletion F) = Valued.v ϖ_u ∧
        Valued.v ((((P : u.adicCompletionIntegers F) :
          u.adicCompletion F) / ϖ_u) ^ (q - 1) - 1) < 1 :=
    fun P hP hP0 ↦ param_valuation_and_pow_eq_one_aux u C_u hq2 hp_ne hdvd haq_unit haq_eq
      ϖ_u hϖ P hP0 (hH_tor P hP)
  have hH_le : ∀ P ∈ H,
      Valued.v ((P : u.adicCompletionIntegers F) : u.adicCompletion F) ≤ Valued.v ϖ_u := by
    intro P hP
    by_cases h0 : P = 0
    · rw [h0]; simp [FormalGroupPoint.coe_zero]
    · exact (hH_aux P hP h0).1.le
  have hH_eq : ∀ P ∈ H, P ≠ 0 →
      Valued.v ((P : u.adicCompletionIntegers F) : u.adicCompletion F) = Valued.v ϖ_u :=
    fun P hP h0 ↦ (hH_aux P hP h0).1
  refine ⟨hH_le, formalParamResidueHom_injective u C_u ϖ_u hϖ0 hϖ_lt H hH_le hH_eq, fun P ↦ ?_⟩
  by_cases h0 : P.1 = 0
  · have hP0 : P = 0 := Subtype.ext h0
    subst hP0
    rw [map_zero, zero_pow (by omega : q ≠ 0)]
  · exact residue_pow_self_of_sub_valued_lt_one u C_u ϖ_u hϖ0 hϖ_lt H hH_le P (by omega)
      (hH_aux P.1 P.2 h0).2

lemma formalGroup_torsion_card_le_of_params {A : Type*} [CommRing A]
    [IsDedekindDomain A] {F : Type*} [Field F] [Algebra A F] [IsFractionRing A F]
    (u : HeightOneSpectrum A)
    (C_u : WeierstrassCurve (u.adicCompletionIntegers F))
    {p q : ℕ} (hq2 : 2 ≤ q) (hp_ne : (p : u.adicCompletion F) ≠ 0)
    (hdvd : ∀ k, k < q → (p : u.adicCompletionIntegers F) ∣
      PowerSeries.coeff k ((formalGroup C_u).nsmulSeries p))
    {a_q : u.adicCompletionIntegers F} (haq_unit : IsUnit a_q)
    (haq_eq : PowerSeries.coeff q ((formalGroup C_u).nsmulSeries p) = a_q)
    (ϖ_u : u.adicCompletion F) (hϖ0 : ϖ_u ≠ 0) (hϖ_lt : Valued.v ϖ_u < 1)
    (hϖ : ϖ_u ^ (q - 1) = -(p : u.adicCompletion F) / (a_q : u.adicCompletion F))
    (H : AddSubgroup (C_u.FormalGroupPoint (maximalIdeal (u.adicCompletionIntegers F))))
    (hH_tor : ∀ P ∈ H, p • P = 0) :
    Nat.card H ≤ q := by
  obtain ⟨hH_le, hinj, hpow⟩ := formalGroup_torsion_param_residue_props u C_u hq2 hp_ne hdvd
    haq_unit haq_eq ϖ_u hϖ0 hϖ_lt hϖ H hH_tor
  have : Finite {x : ResidueField (u.adicCompletionIntegers F) // x ^ q = x} := by
    classical
    let f : Polynomial (ResidueField (u.adicCompletionIntegers F)) :=
      Polynomial.X ^ q - Polynomial.X
    have hf0 : f ≠ 0 := Polynomial.X_pow_sub_X_ne_zero (by omega : 1 < q)
    exact Finite.of_injective
      (fun x : {x : ResidueField (u.adicCompletionIntegers F) // x ^ q = x} ↦
        (⟨x.1, by simp [f, x.2, hf0]⟩ : f.roots.toFinset))
      (fun x y h ↦ Subtype.ext (congrArg (Subtype.val : f.roots.toFinset → _) h))
  let ψ : H → {x : ResidueField (u.adicCompletionIntegers F) // x ^ q = x} :=
    fun P ↦ ⟨formalParamResidueHom u C_u ϖ_u hϖ0 hϖ_lt H hH_le P, hpow P⟩
  have hψ_inj : Function.Injective ψ := fun P Q hPQ ↦
    hinj (congrArg Subtype.val hPQ)
  exact (Nat.card_le_card_of_injective ψ hψ_inj).trans (card_roots_X_pow_sub_X_le hq2)

lemma formalGroup_torsion_card_le_of_hom {A : Type*} [CommRing A]
    [IsDedekindDomain A] {F : Type*} [Field F] [Algebra A F] [IsFractionRing A F]
    (u : HeightOneSpectrum A)
    (C_u : WeierstrassCurve (u.adicCompletionIntegers F))
    {p q : ℕ} (hq2 : 2 ≤ q) (hp_ne : (p : u.adicCompletion F) ≠ 0)
    (hdvd : ∀ k, k < q → (p : u.adicCompletionIntegers F) ∣
      PowerSeries.coeff k ((formalGroup C_u).nsmulSeries p))
    {a_q : u.adicCompletionIntegers F} (haq_unit : IsUnit a_q)
    (haq_eq : PowerSeries.coeff q ((formalGroup C_u).nsmulSeries p) = a_q)
    (ϖ_u : u.adicCompletion F) (hϖ0 : ϖ_u ≠ 0) (hϖ_lt : Valued.v ϖ_u < 1)
    (hϖ : ϖ_u ^ (q - 1) = -(p : u.adicCompletion F) / (a_q : u.adicCompletion F))
    {K : Type*} [AddCommGroup K] (toFG : K →+ C_u.FormalGroupPoint (maximalIdeal (u.adicCompletionIntegers F)))
    (htoFG_inj : Function.Injective toFG) (hK_tor : ∀ Q : K, p • Q = 0) :
    Nat.card K ≤ q := by
  have hcard_eq : Nat.card K = Nat.card toFG.range :=
    Nat.card_congr (Equiv.ofBijective (fun Q ↦ (⟨toFG Q, ⟨Q, rfl⟩⟩ : toFG.range))
      ⟨fun _ _ h ↦ htoFG_inj (congrArg Subtype.val h), fun ⟨_, Q, hQ⟩ ↦ ⟨Q, Subtype.ext hQ⟩⟩)
  rw [hcard_eq]
  refine formalGroup_torsion_card_le_of_params u C_u hq2 hp_ne hdvd haq_unit haq_eq
    ϖ_u hϖ0 hϖ_lt hϖ toFG.range ?_
  rintro _ ⟨Q, rfl⟩
  exact (map_nsmul toFG p Q).symm.trans ((congrArg toFG (hK_tor Q)).trans (map_zero toFG))

private lemma ordinary_subgroup_card_le_p
    {p : ℕ} [hp : Fact p.Prime]
    (W_min : WeierstrassCurve ℚ_[p]) [W_min.IsElliptic]
    (hgood : W_min.HasGoodReduction 𝒪[ℚ_[p]])
    (L : IntermediateField ℚ_[p] (AlgebraicClosure ℚ_[p]))
    [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L] [ValuativeExtension ℚ_[p] L]
    (h_cu_eq : ((integralModel 𝒪[ℚ_[p]] W_min).map (padicToCompletionInt L)) ⁄
        ((TauCeti.maximalPrime L).adicCompletion L) =
      ((W_min ⁄ L) ⁄ ((TauCeti.maximalPrime L).adicCompletion L)))
    (a_p : 𝒪[ℚ_[p]]) (ha_unit : IsUnit a_p)
    (ha_eq : PowerSeries.coeff p ((formalGroup (integralModel 𝒪[ℚ_[p]] W_min)).nsmulSeries p) = a_p)
    (hh : (formalGroup ((integralModel 𝒪[ℚ_[p]] W_min).map (residue 𝒪[ℚ_[p]]))).height p = 1)
    (ϖ₀ : AlgebraicClosure ℚ_[p])
    (hϖ₀ : ϖ₀ ^ (p - 1) = algebraMap ℚ_[p] (AlgebraicClosure ℚ_[p]) (-(p : ℚ_[p]) / (a_p : ℚ_[p])))
    (hϖ₀L : ϖ₀ ∈ L)
    (K_sub : AddSubgroup (W_min ⁄ L).toAffine.Point)
    (hK_tor : ∀ P ∈ K_sub, (p : ℤ) • P = 0)
    (hK_red : ∀ P ∈ K_sub, P = 0 ∨ 1 < ValuativeRel.valuation L P.xCoord) :
    Nat.card K_sub ≤ p := by
  have : IsMinimal 𝒪[ℚ_[p]] W_min := hgood.toIsMinimal
  let C_min := integralModel 𝒪[ℚ_[p]] W_min
  let u := TauCeti.maximalPrime L
  let F_u := u.adicCompletion L
  let O_u := u.adicCompletionIntegers L
  let φ_u := padicToCompletionInt L
  let C_u := C_min.map φ_u
  have : (C_min.map (residue 𝒪[ℚ_[p]])).IsElliptic :=
    (hasGoodReduction_iff_isElliptic_reduction (R := 𝒪[ℚ_[p]])).mp hgood
  have : (C_u ⁄ F_u).IsElliptic := by
    rw [h_cu_eq, baseChange]
    have : (W_min ⁄ L).IsElliptic := by rw [baseChange]; infer_instance
    infer_instance
  have hK_ker : ∀ P ∈ K_sub,
      pointCastEquiv h_cu_eq.symm (pointToCompletion W_min L P) ∈ C_u.kerReduction u :=
    fun P hP ↦ point_mem_kerReduction_of_eq_zero_or_valuation_lt_one W_min L inferInstance h_cu_eq P
      (hK_red P hP)
  let ϖ_L : L := ⟨ϖ₀, hϖ₀L⟩
  let ϖ_u : F_u := algebraMap L F_u ϖ_L
  obtain ⟨hϖ_u_eq, hϖ_u_ne, hϖ_u_lt⟩ :=
    padic_uniformizer_root_props L (Nat.sub_pos_of_lt hp.out.one_lt) a_p ha_unit ϖ₀ hϖ₀ hϖ₀L
  have : CharP 𝓀[ℚ_[p]] p := charP_residueField_of_valuativeExtension ℚ_[p]
  obtain ⟨hdvd_u, _⟩ := coeff_nsmulSeries_props_of_height_eq_ringHom φ_u C_min hh
  have hdvd_u' : ∀ k, k < p → (p : O_u) ∣ PowerSeries.coeff k ((formalGroup C_u).nsmulSeries p) :=
    fun k hk ↦ hdvd_u k (hk.trans_le (by simp))
  have ha_eq_u : PowerSeries.coeff p ((formalGroup C_u).nsmulSeries p) = φ_u a_p :=
    coeff_nsmulSeries_map_eq φ_u C_min p p a_p ha_eq
  let toKer : K_sub →+ C_u.kerReduction u :=
    (((pointCastEquiv h_cu_eq.symm).toAddMonoidHom.comp (pointToCompletion W_min L)).comp
      K_sub.subtype).codRestrict (C_u.kerReduction u) fun P ↦ hK_ker P.1 P.2
  let toFG : K_sub →+ C_u.FormalGroupPoint (maximalIdeal O_u) :=
    (C_u.formalPointAddEquivKerReduction u).symm.toAddMonoidHom.comp toKer
  have htoFG_inj : Function.Injective toFG := by
    intro P Q hPQ
    apply Subtype.ext
    apply pointToCompletion_injective W_min L
    apply (pointCastEquiv h_cu_eq.symm).injective
    exact congrArg Subtype.val ((C_u.formalPointAddEquivKerReduction u).symm.injective hPQ)
  refine formalGroup_torsion_card_le_of_hom u C_u hp.out.two_le
    (Nat.cast_ne_zero.mpr hp.out.ne_zero) hdvd_u' (ha_unit.map φ_u) ha_eq_u
    ϖ_u hϖ_u_ne hϖ_u_lt hϖ_u_eq toFG htoFG_inj fun Q ↦ Subtype.ext <| by
      rw [AddSubgroup.coe_nsmul, AddSubgroup.coe_zero, ← natCast_zsmul]
      exact hK_tor Q.1 Q.2

private lemma linearIndependent_of_submodule_mem {R V : Type*} [Field R] [AddCommGroup V]
    [Module R V] {K₁ : Submodule R V} {v₀ v₁ : V}
    (hv₀_K₁ : v₀ ∈ K₁) (hv₀_ne : v₀ ≠ 0) (hv₁_not : v₁ ∉ K₁) :
    LinearIndependent R ![v₀, v₁] := by
  rw [Fintype.linearIndependent_iff]
  intro c hc i
  rw [Fin.sum_univ_two] at hc
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hc
  have hc_q : c 1 • v₁ ∈ K₁ := by
    have : c 1 • v₁ = - (c 0 • v₀) := eq_neg_of_add_eq_zero_right hc
    rw [this]
    exact K₁.neg_mem (K₁.smul_mem _ hv₀_K₁)
  have hc1 : c 1 = 0 := by
    by_contra h1
    have hinv : ((c 1)⁻¹ * c 1) • v₁ ∈ K₁ := by
      rw [mul_smul]
      exact K₁.smul_mem (c 1)⁻¹ hc_q
    rw [inv_mul_cancel₀ h1, one_smul] at hinv
    exact hv₁_not hinv
  rw [hc1, zero_smul, add_zero] at hc
  have hc0 : c 0 = 0 := by
    by_contra h0
    have hinv : ((c 0)⁻¹ * c 0) • v₀ = 0 := by
      rw [mul_smul, hc, smul_zero]
    rw [inv_mul_cancel₀ h0, one_smul] at hinv
    exact hv₀_ne hinv
  fin_cases i <;> assumption

private lemma exists_basis_of_submodule_card_eq_p
    {p : ℕ} [hp : Fact p.Prime] {V : Type*} [AddCommGroup V] [Module (ZMod p) V] [Finite V]
    (hV_card : Nat.card V = p ^ 2) (K₁ : Submodule (ZMod p) V) (hK₁_card : Nat.card K₁ = p) :
    ∃ b : Module.Basis (Fin 2) (ZMod p) V, K₁ = Submodule.span (ZMod p) {b 0} := by
  have hK₁_ne_bot : K₁ ≠ ⊥ := by
    intro hbot
    have h1 : Nat.card K₁ = 1 := by rw [hbot]; simp
    exact hp.out.ne_one (hK₁_card.symm.trans h1)
  obtain ⟨v₀, hv₀_K₁, hv₀_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hK₁_ne_bot
  have hK₁_ne_top : K₁ ≠ ⊤ := by
    intro htop
    have h1 : Nat.card K₁ = p ^ 2 := by
      rw [htop]
      exact (Nat.card_congr Submodule.topEquiv.toEquiv).trans hV_card
    have h2 : p = p ^ 2 := hK₁_card.symm.trans h1
    nlinarith [hp.out.two_le]
  obtain ⟨v₁, hv₁_not⟩ : ∃ v₁ : V, v₁ ∉ K₁ := by
    by_contra! hall
    exact hK₁_ne_top (eq_top_iff.mpr fun x _ ↦ hall x)
  have hli : LinearIndependent (ZMod p) ![v₀, v₁] :=
    linearIndependent_of_submodule_mem hv₀_K₁ hv₀_ne hv₁_not
  let b : Module.Basis (Fin 2) (ZMod p) V := Module.Basis.mk hli <| by
    rw [top_le_iff]
    have : Fintype V := Fintype.ofFinite V
    let S := Submodule.span (ZMod p) (Set.range ![v₀, v₁])
    have : Fintype S := Fintype.ofFinite S
    have hcard_S : Fintype.card S = Fintype.card V := by
      have h1 : Nat.card S = p ^ 2 := by
        let bs := Module.Basis.span hli
        rw [Nat.card_congr (bs.repr.toEquiv.trans Finsupp.equivFunOnFinite),
          Nat.card_eq_fintype_card, Fintype.card_fun, ZMod.card, Fintype.card_fin]
      simp only [← Nat.card_eq_fintype_card, h1, hV_card]
    have hsurj := ((Fintype.bijective_iff_injective_and_card S.subtype).mpr
      ⟨Subtype.val_injective, hcard_S⟩).2
    exact eq_top_iff.mpr fun x _ ↦ let ⟨y, hy⟩ := hsurj x; hy ▸ y.2
  have hb0 : b 0 = v₀ := by simp [b]
  refine ⟨b, ?_⟩
  rw [hb0]
  have hcard_span : Nat.card (Submodule.span (ZMod p) {v₀}) = p := by
    have hli0 : LinearIndependent (ZMod p) (fun _ : Unit ↦ v₀) :=
      linearIndependent_unique_iff.mpr hv₀_ne
    rw [show ({v₀} : Set V) = Set.range (fun _ : Unit ↦ v₀) by ext x; simp [eq_comm]]
    let bs := Module.Basis.span hli0
    rw [Nat.card_congr (bs.repr.toEquiv.trans Finsupp.equivFunOnFinite),
      Nat.card_eq_fintype_card, Fintype.card_fun, ZMod.card, Fintype.card_unique, pow_one]
  have hsub : (Submodule.span (ZMod p) {v₀}).toAddSubgroup ≤ K₁.toAddSubgroup :=
    Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hv₀_K₁)
  have hadd_eq : K₁.toAddSubgroup = (Submodule.span (ZMod p) {v₀}).toAddSubgroup := by
    refine (AddSubgroup.eq_of_le_of_card_ge hsub ?_).symm
    change Nat.card K₁ ≤ Nat.card (Submodule.span (ZMod p) {v₀})
    rw [hK₁_card, hcard_span]
  exact Submodule.ext fun x ↦ by
    change x ∈ K₁.toAddSubgroup ↔ x ∈ (Submodule.span (ZMod p) {v₀}).toAddSubgroup
    rw [hadd_eq]

private lemma ordinary_inertia_matrix_entries_of_basis
    (W : WeierstrassCurve ℚ) [W.IsElliptic]
    (p : ℕ) [hp : Fact p.Prime]
    (ι : AlgebraicClosure ℚ →ₐ[ℚ] AlgebraicClosure ℚ_[p])
    (b : Module.Basis (Fin 2) (ZMod p)
      (AddSubgroup.torsionBy (W ⁄ (AlgebraicClosure ℚ)).toAffine.Point (p : ℤ)))
    (L : IntermediateField ℚ_[p] (AlgebraicClosure ℚ_[p]))
    [FiniteDimensional ℚ_[p] L] [Normal ℚ_[p] L]
    [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L] [ValuativeExtension ℚ_[p] L]
    {W_min : WeierstrassCurve ℚ_[p]} [W_min.IsElliptic]
    (hW_min : W_min = (W.baseChange ℚ_[p]).minimal 𝒪[ℚ_[p]])
    (hsplit : TorsionSplits ((W.baseChange ℚ_[p]).minimal 𝒪[ℚ_[p]]) L)
    [IsIntegral (ValuativeRel.valuation L).valuationSubring (W_min ⁄ L).toAffine]
    [(integralModel (ValuativeRel.valuation L).valuationSubring (W_min ⁄ L).toAffine).IsElliptic]
    (b_L : Module.Basis (Fin 2) (ZMod p) (AddSubgroup.torsionBy (W_min ⁄ L).toAffine.Point (p : ℤ)))
    (hb0_ker : Affine.Point.reductionHom (ValuativeRel.valuation L) (b_L 0).1 = 0)
    (h_span : ∀ P : AddSubgroup.torsionBy (W_min ⁄ L).toAffine.Point (p : ℤ),
      Affine.Point.reductionHom (ValuativeRel.valuation L) P.1 = 0 ↔
        P ∈ Submodule.span (ZMod p) {b_L 0}) :
    ∃ g : GL (Fin 2) (ZMod p), ∀ σ ∈ TauCeti.inertiaSubgroup ℚ_[p],
      (g * localGalRepGL W p b ι σ * g⁻¹).val 1 0 = 0 ∧
      (g * localGalRepGL W p b ι σ * g⁻¹).val 1 1 = 1 ∧
      (g * localGalRepGL W p b ι σ * g⁻¹).val 0 0 =
        PadicInt.toZMod (TauCeti.localCyclotomicCharacter p ℚ_[p] σ) := by
  subst hW_min
  have : IsGalois ℚ_[p] L :=
    { to_isSeparable := Algebra.IsAlgebraic.isSeparable_of_perfectField
      to_normal := inferInstance }
  let v_L := ValuativeRel.valuation L
  obtain ⟨g, hg⟩ := localGalRepGL_eq_conj_toMatrix (ι := ι) L hsplit b b_L
  refine ⟨g, fun σ hσ ↦ ?_⟩
  let σg : Gal(AlgebraicClosure ℚ_[p] / ℚ_[p]) := σ
  let σ_dec : v_L.valuationSubring.decompositionSubgroup ℚ_[p] :=
    ⟨σg.restrictNormal L, Valuation.mem_decompositionSubgroup_valuationSubring v_L
      fun x ↦ (σg.restrictNormal L).valuation_eq x⟩
  have hσ_in : σ_dec ∈ v_L.valuationSubring.inertiaSubgroup ℚ_[p] := by
    rw [Valuation.mem_inertiaSubgroup_valuationSubring_iff]
    intro x hx
    have hmem := restrictNormal_integer_sub_mem_maximalIdeal L hσ
      ⟨x, (Valuation.mem_integer_iff _ _).mpr hx⟩
    exact ((ValuativeRel.valuation L).mem_maximalIdeal_iff).mp hmem
  have hred_σ := Affine.Point.reductionHom_map_of_mem_inertiaSubgroup
    (W := (W.baseChange ℚ_[p]).minimal 𝒪[ℚ_[p]]) v_L hσ_in
  let T_σ := (torsionLinearEquivOfAlgEquiv ((W.baseChange ℚ_[p]).minimal 𝒪[ℚ_[p]]) p
    (σ.restrictNormal L)).toLinearMap
  have h10 : (LinearMap.toMatrix b_L b_L T_σ) 1 0 = 0 := by
    rw [(basis_repr_map_eq_iff b_L T_σ).1, ← h_span]
    change Affine.Point.reductionHom v_L
      (Affine.Point.map (σ_dec : L ≃ₐ[ℚ_[p]] L).toAlgHom (b_L 0).1) = 0
    rw [hred_σ (b_L 0).1]
    exact hb0_ker
  have h11 : (LinearMap.toMatrix b_L b_L T_σ) 1 1 = 1 := by
    rw [(basis_repr_map_eq_iff b_L T_σ).2, ← h_span]
    change Affine.Point.reductionHom v_L (T_σ (b_L 1) - b_L 1).1 = 0
    rw [AddSubgroup.coe_sub, map_sub, sub_eq_zero]
    change Affine.Point.reductionHom v_L
        (Affine.Point.map (σ_dec : L ≃ₐ[ℚ_[p]] L).toAlgHom (b_L 1).1) =
      Affine.Point.reductionHom v_L (b_L 1).1
    exact hred_σ (b_L 1).1
  have h00 : (g * localGalRepGL W p b ι σ * g⁻¹).val 0 0 =
      PadicInt.toZMod (TauCeti.localCyclotomicCharacter p ℚ_[p] σ) := by
    have hM := hg σ
    have hdet1 : (g * localGalRepGL W p b ι σ * g⁻¹).val.det =
        PadicInt.toZMod (TauCeti.localCyclotomicCharacter p ℚ_[p] σ) := by
      have hc : (g * localGalRepGL W p b ι σ * g⁻¹).val.det =
          (localGalRepGL W p b ι σ).val.det := by
        simp only [Units.val_mul, Matrix.det_mul]
        rw [mul_right_comm, ← Matrix.det_mul, ← Units.val_mul, mul_inv_cancel,
          Units.val_one, Matrix.det_one, one_mul]
      rw [hc]
      exact det_localGalRepGL_eq_localCyclotomicCharacter W b ι σ
    have hdet2 : (g * localGalRepGL W p b ι σ * g⁻¹).val.det =
        (g * localGalRepGL W p b ι σ * g⁻¹).val 0 0 := by
      rw [Matrix.det_fin_two, hM, h10, h11]
      ring
    exact hdet2.symm.trans hdet1
  exact ⟨by rw [hg σ, h10], by rw [hg σ, h11], h00⟩

private lemma ordinary_inertia_upper_triangular_of_splitting
    (W : WeierstrassCurve ℚ) [W.IsElliptic]
    (p : ℕ) [hp : Fact p.Prime]
    (ι : AlgebraicClosure ℚ →ₐ[ℚ] AlgebraicClosure ℚ_[p])
    (hord : ((W.baseChange ℚ_[p]).minimal 𝒪[ℚ_[p]]).HasGoodOrdinaryReduction 𝒪[ℚ_[p]] p)
    (b : Module.Basis (Fin 2) (ZMod p)
      (AddSubgroup.torsionBy (W ⁄ (AlgebraicClosure ℚ)).toAffine.Point (p : ℤ)))
    (a_p : 𝒪[ℚ_[p]]) (ha_unit : IsUnit a_p)
    (ha_eq : PowerSeries.coeff p ((formalGroup ((W.baseChange ℚ_[p]).minimal 𝒪[ℚ_[p]] |>.integralModel 𝒪[ℚ_[p]])).nsmulSeries p) = a_p)
    (_hdvd_min : ∀ k < p, (p : 𝒪[ℚ_[p]]) ∣
      PowerSeries.coeff k ((formalGroup ((W.baseChange ℚ_[p]).minimal 𝒪[ℚ_[p]] |>.integralModel 𝒪[ℚ_[p]])).nsmulSeries p))
    (hh : (formalGroup (((W.baseChange ℚ_[p]).minimal 𝒪[ℚ_[p]] |>.integralModel 𝒪[ℚ_[p]]).map (residue 𝒪[ℚ_[p]]))).height p = 1)
    (ϖ₀ : AlgebraicClosure ℚ_[p])
    (hϖ₀ : ϖ₀ ^ (p - 1) = algebraMap ℚ_[p] (AlgebraicClosure ℚ_[p]) (-(p : ℚ_[p]) / (a_p : ℚ_[p])))
    (L : IntermediateField ℚ_[p] (AlgebraicClosure ℚ_[p]))
    [hfin : FiniteDimensional ℚ_[p] L] [hnorm : Normal ℚ_[p] L]
    [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L] [ValuativeExtension ℚ_[p] L]
    (hϖ₀L : ϖ₀ ∈ L)
    (hsplit : TorsionSplits ((W.baseChange ℚ_[p]).minimal 𝒪[ℚ_[p]]) L) :
    ∃ g : GL (Fin 2) (ZMod p), ∀ σ ∈ TauCeti.inertiaSubgroup ℚ_[p],
      (g * localGalRepGL W p b ι σ * g⁻¹).val 1 0 = 0 ∧
      (g * localGalRepGL W p b ι σ * g⁻¹).val 1 1 = 1 ∧
      (g * localGalRepGL W p b ι σ * g⁻¹).val 0 0 =
        PadicInt.toZMod (TauCeti.localCyclotomicCharacter p ℚ_[p] σ) := by
  let W_min := (W.baseChange ℚ_[p]).minimal 𝒪[ℚ_[p]]
  let C_min := integralModel 𝒪[ℚ_[p]] W_min
  have : W_min.IsElliptic := hord.isElliptic
  have : IsMinimal 𝒪[ℚ_[p]] W_min := hord.toIsMinimal
  have hgood := hord.toHasGoodReduction
  have : (C_min.map (residue 𝒪[ℚ_[p]])).IsElliptic :=
    (hasGoodReduction_iff_isElliptic_reduction (R := 𝒪[ℚ_[p]])).mp hgood
  have : (W_min.reduction 𝒪[ℚ_[p]]).IsElliptic :=
    (hasGoodReduction_iff_isElliptic_reduction (R := 𝒪[ℚ_[p]])).mp hgood
  have : CharP 𝓀[ℚ_[p]] p := charP_residueField_of_valuativeExtension ℚ_[p]
  have : IsGalois ℚ_[p] L :=
    { to_isSeparable := Algebra.IsAlgebraic.isSeparable_of_perfectField
      to_normal := hnorm }
  have h_cu_eq := padicToCompletionInt_baseChange_eq W_min L
  let v_L := ValuativeRel.valuation L
  have : IsIntegral v_L.valuationSubring (W_min ⁄ L).toAffine :=
    isIntegral_baseChange_valuationSubring W_min hgood L
  obtain ⟨_, hΔ_unit⟩ := integralModel_valuationSubring_baseChange W_min hgood L
  have : FaithfulSMul v_L.valuationSubring L := ⟨fun h ↦ Subtype.ext <| by
    have h1 := h 1
    rw [Algebra.smul_def, Algebra.smul_def, mul_one, mul_one] at h1
    exact h1⟩
  have : (integralModel v_L.valuationSubring (W_min ⁄ L).toAffine).IsElliptic := ⟨hΔ_unit⟩
  let W_red_L := (integralModel v_L.valuationSubring (W_min ⁄ L).toAffine).map
    (residue v_L.valuationSubring)
  have : W_red_L.IsElliptic := W_red_L.isElliptic_iff.mpr <| by
    rw [WeierstrassCurve.map_Δ]
    exact hΔ_unit.map (residue v_L.valuationSubring)
  have : CharP (ResidueField v_L.valuationSubring) p := charP_valuationSubring_residueField L
  let T_L := AddSubgroup.torsionBy (W_min ⁄ L).toAffine.Point (p : ℤ)
  let redHom_T : T_L →+ AddSubgroup.torsionBy W_red_L.toAffine.Point (p : ℤ) :=
    { toFun := fun P ↦ ⟨Affine.Point.reductionHom v_L P.1, by
        change (p : ℤ) • Affine.Point.reductionHom v_L P.1 = 0
        rw [← map_zsmul, show (p : ℤ) • P.1 = 0 from P.2, map_zero]⟩
      map_zero' := Subtype.ext (map_zero _)
      map_add' := fun P Q ↦ Subtype.ext (map_add _ P.1 Q.1) }
  let K₁_add : AddSubgroup T_L := redHom_T.ker
  let K₁ : Submodule (ZMod p) T_L :=
    { K₁_add with
      smul_mem' := fun c {x} hx ↦ by
        rw [← ZMod.natCast_zmod_val c, Nat.cast_smul_eq_nsmul]
        exact K₁_add.nsmul_mem hx _ }
  have hT_L_card : Nat.card T_L = p ^ 2 := by
    have : (W_min ⁄ L).IsElliptic := by rw [baseChange]; infer_instance
    rw [Nat.card_congr (localTorsionEquiv W p ι L hsplit).toEquiv.symm]
    simpa [Int.natAbs_natCast] using (W ⁄ (AlgebraicClosure ℚ)).natCard_torsionBy (n := (p : ℤ))
      (mod_cast hp.out.ne_zero)
  have : Finite T_L := Nat.finite_of_card_ne_zero (by rw [hT_L_card]; exact pow_ne_zero 2 hp.out.ne_zero)
  have hK₁_red0 : ∀ P ∈ K₁_add, P.1 = 0 ∨ 1 < ValuativeRel.valuation L P.1.xCoord := by
    intro P hP
    rw [AddMonoidHom.mem_ker] at hP
    have hred0 : Affine.Point.reductionHom v_L P.1 = 0 := congrArg Subtype.val hP
    rwa [Affine.Point.reductionHom_eq_zero_iff] at hred0
  have hK₁_le_p : Nat.card K₁_add ≤ p := by
    let K_sub : AddSubgroup (W_min ⁄ L).toAffine.Point := K₁_add.map T_L.subtype
    have hcard_eq : Nat.card K₁_add = Nat.card K_sub :=
      Nat.card_congr (Equiv.ofBijective
        (fun x : K₁_add ↦ (⟨x.1.1, ⟨x.1, x.2, rfl⟩⟩ : K_sub))
        ⟨fun a b h ↦ Subtype.ext (Subtype.ext (congrArg (Subtype.val : K_sub → _) h)),
          fun ⟨_, Q, hQ, rfl⟩ ↦ ⟨⟨Q, hQ⟩, rfl⟩⟩)
    rw [hcard_eq]
    exact ordinary_subgroup_card_le_p W_min hgood L h_cu_eq a_p ha_unit ha_eq hh ϖ₀ hϖ₀
      hϖ₀L K_sub (by rintro _ ⟨Q, _, rfl⟩; exact Q.2)
      (by rintro _ ⟨Q, hQ, rfl⟩; exact hK₁_red0 Q hQ)
  have hQ_le_p : Nat.card (T_L ⧸ K₁_add) ≤ p := by
    have : Finite (AddSubgroup.torsionBy W_red_L.toAffine.Point (p : ℤ)) :=
      W_red_L.finite_torsionBy (mod_cast hp.out.ne_zero)
    let ι_q := QuotientAddGroup.kerLift redHom_T
    have hι_q_inj : Function.Injective ι_q := QuotientAddGroup.kerLift_injective redHom_T
    have h1 := Nat.card_le_card_of_injective ι_q hι_q_inj
    have h2 : Nat.card (AddSubgroup.torsionBy W_red_L.toAffine.Point (p : ℤ)) ≤ p := by
      simpa [Int.natAbs_natCast] using WeierstrassCurve.natCard_torsionBy_le p W_red_L
    exact h1.trans h2
  have hmul_card : Nat.card K₁_add * Nat.card (T_L ⧸ K₁_add) = p ^ 2 := by
    rw [mul_comm, ← AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup K₁_add, hT_L_card]
  have hK₁_eq_p : Nat.card K₁_add = p := by nlinarith [hp.out.pos]
  obtain ⟨b_L, hK₁_span⟩ := exists_basis_of_submodule_card_eq_p hT_L_card K₁ hK₁_eq_p
  have hb0_ker : Affine.Point.reductionHom v_L (b_L 0).1 = 0 := by
    have hv₀_K₁ : b_L 0 ∈ K₁ := by rw [hK₁_span]; exact Submodule.subset_span (Set.mem_singleton _)
    exact congrArg Subtype.val hv₀_K₁
  have h_span : ∀ P : T_L,
      Affine.Point.reductionHom v_L P.1 = 0 ↔ P ∈ Submodule.span (ZMod p) {b_L 0} := by
    intro P
    rw [← hK₁_span]
    change Affine.Point.reductionHom v_L P.1 = 0 ↔ P ∈ redHom_T.ker
    rw [AddMonoidHom.mem_ker]
    exact ⟨fun h ↦ Subtype.ext h, fun h ↦ congrArg Subtype.val h⟩
  exact ordinary_inertia_matrix_entries_of_basis W p ι b L rfl hsplit b_L hb0_ker h_span

theorem ordinary_inertia_upper_triangular (W : WeierstrassCurve ℚ) [W.IsElliptic]
    (p : ℕ) [hp : Fact p.Prime]
    (ι : AlgebraicClosure ℚ →ₐ[ℚ] AlgebraicClosure ℚ_[p])
    (hord : ((W.baseChange ℚ_[p]).minimal 𝒪[ℚ_[p]]).HasGoodOrdinaryReduction 𝒪[ℚ_[p]] p)
    (b : Module.Basis (Fin 2) (ZMod p)
      (AddSubgroup.torsionBy (W ⁄ (AlgebraicClosure ℚ)).toAffine.Point (p : ℤ))) :
    ∃ g : GL (Fin 2) (ZMod p), ∀ σ ∈ TauCeti.inertiaSubgroup ℚ_[p],
      (g * localGalRepGL W p b ι σ * g⁻¹).val 1 0 = 0 ∧
      (g * localGalRepGL W p b ι σ * g⁻¹).val 1 1 = 1 ∧
      (g * localGalRepGL W p b ι σ * g⁻¹).val 0 0 =
        PadicInt.toZMod (TauCeti.localCyclotomicCharacter p ℚ_[p] σ) := by
  let W_min := (W.baseChange ℚ_[p]).minimal 𝒪[ℚ_[p]]
  let C_min := integralModel 𝒪[ℚ_[p]] W_min
  have : W_min.IsElliptic := hord.isElliptic
  have : IsMinimal 𝒪[ℚ_[p]] W_min := hord.toIsMinimal
  have hgood := hord.toHasGoodReduction
  have : (C_min.map (residue 𝒪[ℚ_[p]])).IsElliptic :=
    (hasGoodReduction_iff_isElliptic_reduction (R := 𝒪[ℚ_[p]])).mp hgood
  have : (W_min.reduction 𝒪[ℚ_[p]]).IsElliptic :=
    (hasGoodReduction_iff_isElliptic_reduction (R := 𝒪[ℚ_[p]])).mp hgood
  have : CharP 𝓀[ℚ_[p]] p := charP_residueField_of_valuativeExtension ℚ_[p]
  have hh : (formalGroup (C_min.map (residue 𝒪[ℚ_[p]]))).height p = 1 := by
    change (formalGroup (W_min.reduction 𝒪[ℚ_[p]])).height p = 1
    rw [← WeierstrassCurve.isOrdinary_iff_height_formalGroup_eq_one]
    exact hord.isOrdinary_reduction
  obtain ⟨hdvd_min, ha_unit⟩ := coeff_nsmulSeries_props_of_height_eq C_min hh
  set a_p : 𝒪[ℚ_[p]] := PowerSeries.coeff p ((formalGroup C_min).nsmulSeries p)
  obtain ⟨ϖ₀, hϖ₀⟩ := IsAlgClosed.exists_pow_nat_eq
    (algebraMap ℚ_[p] (AlgebraicClosure ℚ_[p]) (-(p : ℚ_[p]) / (a_p : ℚ_[p])))
    (Nat.sub_pos_of_lt hp.out.one_lt)
  obtain ⟨L, hfin, hnorm, hϖ₀_mem, hsplit⟩ := exists_normal_finiteDimensional_splitting W_min {ϖ₀}
  have hϖ₀L : ϖ₀ ∈ L := hϖ₀_mem ϖ₀ (Finset.mem_singleton_self ϖ₀)
  have _ := hfin
  have _ := hnorm
  let _ := TauCeti.finiteIntermediateFieldValuativeRel ℚ_[p] (AlgebraicClosure ℚ_[p]) L
  let _ := TauCeti.finiteIntermediateFieldTopology ℚ_[p] (AlgebraicClosure ℚ_[p]) L
  have := TauCeti.finiteIntermediateField_valuativeExtension ℚ_[p] (AlgebraicClosure ℚ_[p]) L
  have := TauCeti.finiteIntermediateField_isNonarchimedeanLocalField ℚ_[p] (AlgebraicClosure ℚ_[p]) L
  exact ordinary_inertia_upper_triangular_of_splitting W p ι hord b a_p
    (by simpa [a_p] using ha_unit) rfl (by simpa using hdvd_min) hh ϖ₀ hϖ₀ L hϖ₀L hsplit

end OrdinaryInertia

end Kummer.Serre
