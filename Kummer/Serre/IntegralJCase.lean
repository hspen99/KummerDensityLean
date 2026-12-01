/-
Copyright (c) 2026 Kummer Formalisation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Kummer.Serre.BorelAndNonIntegral
public import Kummer.Serre.Dickson
public import Kummer.Serre.IsogenyFiniteness
public import Kummer.Serre.LocalInertia
public import Kummer.Serre.NonSplitCartan

import Mathlib.FieldTheory.Galois.Basic
import Mathlib.NumberTheory.LegendreSymbol.Basic
import TauCeti.NumberTheory.NumberField.Frobenius

/-!
# Serre's Mod-`ℓ` Surjectivity for Integral `j`-Invariants

Proves `Kummer.Serre.serre_integral_j_surjective`: for any non-CM `E : EllipticModelℤ` with
`j(E) ∈ ℤ`, the mod-`ℓ` Galois representation `galRepGL (E.toWeierstrassCurve ℚ) ℓ b` is
surjective onto `GL₂(𝔽_ℓ)` for all sufficiently large primes `ℓ`.

Proof structure:
1. Classify quadratic subfields of `ℚ̄` unramified outside `S_bad` (finitely many, parametrized by
   squarefree integers dividing `∏ p ∈ S_bad, p`).
2. Exclude Dickson's Borel case (`borel_bound_of_ellipticModel`), exceptional `PGL ≤ 60` case
   (`good_prime_exists_proj_order_p_sub_one_or_add_one`), and pure `nonSplitCartan`
   (`exists_complexConj_galRepGL`).
3. For split/non-split Cartan normalizer cases, extract the index-2 quadratic subfield `K_ℓ` and
   show it is unramified outside `S_bad := insert 2 E.discr.natAbs.primeFactors`.
4. Pigeonhole onto a single quadratic field `K`, then contradict Mode A
   (`not_infinite_distinct_prime_isogenies_of_integral_j`) in the split Cartan case and
   `NonSplitCartan.not_forall_inert_trace_zero` in the non-split Cartan case.
-/

public section

noncomputable section

namespace Kummer.Serre

open WeierstrassCurve IntermediateField ValuativeRel IsLocalRing IsDedekindDomain
open scoped Classical Matrix NumberField Pointwise

/-! ### Quadratic subfields of `ℚ̄` unramified outside a finite set -/

section QuadraticFields

private def IsUnramifiedOutside (K : IntermediateField ℚ (AlgebraicClosure ℚ)) (S_bad : Finset ℕ) :
    Prop :=
  ∀ (p : ℕ) [Fact p.Prime], p ∉ S_bad →
    ∀ (ι : AlgebraicClosure ℚ →ₐ[ℚ] AlgebraicClosure ℚ_[p])
      (σ : Field.absoluteGaloisGroup ℚ_[p]), σ ∈ TauCeti.inertiaSubgroup ℚ_[p] →
      ∀ x ∈ K, restrictAlgEquivFromLocal ι σ x = x

private def UnramifiedQuadraticFields (S_bad : Finset ℕ) :
    Set (IntermediateField ℚ (AlgebraicClosure ℚ)) :=
  {K | FiniteDimensional ℚ K ∧ Module.finrank ℚ K = 2 ∧ IsUnramifiedOutside K S_bad}

private lemma exists_sq_eq_squarefree_int_of_finrank_two
    (K : IntermediateField ℚ (AlgebraicClosure ℚ))
    [FiniteDimensional ℚ K] (hK2 : Module.finrank ℚ K = 2) :
    ∃ (d : ℤ) (δ : AlgebraicClosure ℚ),
      d ≠ 0 ∧ Squarefree d.natAbs ∧ δ ∈ K ∧ δ ^ 2 = (d : AlgebraicClosure ℚ) ∧
        K = IntermediateField.adjoin ℚ {δ} := by
  let Ω := AlgebraicClosure ℚ
  have hnot_bot_of_rat_mul : ∀ {x : Ω} {q : ℚ}, q ≠ 0 →
      x ∉ (⊥ : IntermediateField ℚ Ω) → (q : Ω) * x ∉ (⊥ : IntermediateField ℚ Ω) := by
    intro x q hq0 hx hmem
    apply hx
    have hinv := (⊥ : IntermediateField ℚ Ω).mul_mem
      ((⊥ : IntermediateField ℚ Ω).algebraMap_mem q⁻¹) hmem
    have hqΩ : (q : Ω) ≠ 0 := Rat.cast_ne_zero.mpr hq0
    simpa [← mul_assoc, hqΩ] using hinv
  have hex_alpha : ∃ α : K, (α : Ω) ∉ (⊥ : IntermediateField ℚ Ω) := by
    by_contra hall; push Not at hall
    have hK_eq_bot : K = ⊥ := le_antisymm (fun x hx ↦ hall ⟨x, hx⟩) bot_le
    have hdim := congrArg (fun M : IntermediateField ℚ Ω ↦ Module.finrank ℚ M) hK_eq_bot
    rw [hK2, IntermediateField.finrank_bot] at hdim; omega
  obtain ⟨α, hα_not_bot⟩ := hex_alpha
  let f := minpoly ℚ (α : Ω)
  have h_int : IsIntegral ℚ (α : Ω) := (Algebra.IsAlgebraic.isAlgebraic (α : Ω)).isIntegral
  have hdeg_pos : 0 < f.natDegree := minpoly.natDegree_pos h_int
  have hK_adj : IntermediateField.adjoin ℚ {(α : Ω)} ≤ K :=
    IntermediateField.adjoin_le_iff.mpr fun x hx ↦ by rw [Set.mem_singleton_iff.mp hx]; exact α.2
  have hdeg_le2 : f.natDegree ≤ 2 := by
    rw [← IntermediateField.adjoin.finrank h_int]
    exact (Submodule.finrank_mono
      (show (IntermediateField.adjoin ℚ {(α : Ω)}).toSubmodule ≤ K.toSubmodule from hK_adj)).trans_eq hK2
  have hdeg2 : f.natDegree = 2 := by
    have hne1 : f.natDegree ≠ 1 := fun h1 ↦ hα_not_bot <| by
      have hbot_eq : (⊥ : IntermediateField ℚ Ω) = IntermediateField.adjoin ℚ {(α : Ω)} :=
        IntermediateField.eq_of_le_of_finrank_eq bot_le
          (by rw [IntermediateField.finrank_bot, IntermediateField.adjoin.finrank h_int, h1])
      exact hbot_eq ▸ IntermediateField.subset_adjoin ℚ {(α : Ω)} rfl
    omega
  have haeval : (α : Ω) ^ 2 + ((f.coeff 1 : ℚ) : Ω) * (α : Ω) + ((f.coeff 0 : ℚ) : Ω) = 0 := by
    have h0 := minpoly.aeval ℚ (α : Ω)
    have hlc : f.coeff 2 = 1 := hdeg2 ▸ (minpoly.monic h_int).coeff_natDegree
    rw [Polynomial.aeval_def, Polynomial.eval₂_eq_sum_range, hdeg2, Finset.sum_range_succ,
      Finset.sum_range_succ, Finset.sum_range_one, hlc] at h0
    simp only [map_one, one_mul, pow_zero, mul_one, pow_one, eq_ratCast] at h0
    linear_combination h0
  let b : ℚ := f.coeff 1
  let c : ℚ := f.coeff 0
  let β : Ω := (α : Ω) + ((b / 2 : ℚ) : Ω)
  have hβ_K : β ∈ K := K.add_mem α.2 (K.algebraMap_mem (b / 2))
  have hβ_not_bot : β ∉ (⊥ : IntermediateField ℚ Ω) := fun hmem ↦ hα_not_bot <| by
    simpa [β] using (⊥ : IntermediateField ℚ Ω).sub_mem hmem ((⊥ : IntermediateField ℚ Ω).algebraMap_mem (b / 2))
  let r : ℚ := b ^ 2 / 4 - c
  have hβ2 : β ^ 2 = (r : Ω) := by
    have h_alg_eq : ((b / 2 : ℚ) : Ω) ^ 2 - ((f.coeff 0 : ℚ) : Ω) - ((b ^ 2 / 4 - c : ℚ) : Ω) = 0 := by
      dsimp only [b, c]; push_cast; ring
    have hb_eq : ((f.coeff 1 : ℚ) : Ω) = 2 * ((b / 2 : ℚ) : Ω) := by dsimp only [b]; push_cast; ring
    change ((α : Ω) + ((b / 2 : ℚ) : Ω)) ^ 2 = (r : Ω)
    linear_combination haeval + h_alg_eq - (α : Ω) * hb_eq
  have hr0 : r ≠ 0 := fun hr ↦ hβ_not_bot <| by
    rw [hr, Rat.cast_zero, sq_eq_zero_iff] at hβ2; rw [hβ2]; exact zero_mem _
  let n : ℤ := r.num * (r.den : ℤ)
  have hn0 : n ≠ 0 := mul_ne_zero (Rat.num_ne_zero.mpr hr0) (Nat.cast_ne_zero.mpr r.den_nz)
  let γ : Ω := (r.den : Ω) * β
  have hγ_K : γ ∈ K := K.mul_mem (K.algebraMap_mem (r.den : ℚ)) hβ_K
  have hγ_not_bot : γ ∉ (⊥ : IntermediateField ℚ Ω) :=
    by simpa [γ] using hnot_bot_of_rat_mul (Nat.cast_ne_zero.mpr r.den_nz) hβ_not_bot
  have hγ2 : γ ^ 2 = (n : Ω) := by
    have hqr : (r.den : ℚ) * r = r.num := by rw [mul_comm]; exact r.mul_den_eq_num
    calc γ ^ 2 = ((r.den : ℚ) : Ω) ^ 2 * β ^ 2 := by simp [γ, mul_pow]
      _ = (((r.den : ℚ) * r * (r.den : ℚ) : ℚ) : Ω) := by rw [hβ2]; push_cast; ring
      _ = (n : Ω) := by rw [hqr]; simp [n]
  obtain ⟨s, m, hsm, hm_sf⟩ := _root_.exists_sq_mul_squarefree n.natAbs
  have hs0 : s ≠ 0 := fun hs ↦ Int.natAbs_ne_zero.mpr hn0 (by rw [hs] at hsm; simpa using hsm.symm)
  let d : ℤ := if 0 ≤ n then (m : ℤ) else -(m : ℤ)
  have hd0 : d ≠ 0 := by dsimp only [d]; split_ifs <;> simp [hm_sf.ne_zero]
  have hd_sf : Squarefree d.natAbs := by
    have : d.natAbs = m := by dsimp only [d]; split_ifs <;> simp
    exact this ▸ hm_sf
  have hsd_eq : (s : ℤ) ^ 2 * d = n := by
    have hpos : ((s : ℤ) ^ 2 * (m : ℤ)) = (n.natAbs : ℤ) := by exact_mod_cast hsm
    dsimp only [d]; split_ifs with hnn
    · linarith [Int.natAbs_of_nonneg hnn]
    · linarith [Int.ofNat_natAbs_of_nonpos (not_le.mp hnn).le]
  let δ : Ω := γ / (s : Ω)
  have hδ_K : δ ∈ K := K.div_mem hγ_K (K.algebraMap_mem (s : ℚ))
  have hδ_not_bot : δ ∉ (⊥ : IntermediateField ℚ Ω) := by
    have : δ = (((s : ℚ)⁻¹ : ℚ) : Ω) * γ := by simp [δ, div_eq_inv_mul]
    rw [this]; exact hnot_bot_of_rat_mul (inv_ne_zero (Nat.cast_ne_zero.mpr hs0)) hγ_not_bot
  have hδ2 : δ ^ 2 = (d : Ω) := by
    have hsΩ : (s : Ω) ≠ 0 := Nat.cast_ne_zero.mpr hs0
    have h1 : (s : Ω) ^ 2 * δ ^ 2 = (n : Ω) := by
      rw [← mul_pow, mul_div_cancel₀ γ hsΩ, hγ2]
    exact mul_left_cancel₀ (pow_ne_zero 2 hsΩ) (h1.trans (by exact_mod_cast hsd_eq.symm))
  have hK_eq : K = IntermediateField.adjoin ℚ {δ} := by
    have hle : IntermediateField.adjoin ℚ {δ} ≤ K :=
      IntermediateField.adjoin_le_iff.mpr fun x hx ↦ by rw [Set.mem_singleton_iff.mp hx]; exact hδ_K
    have h1_lt : 1 < Module.finrank ℚ (IntermediateField.adjoin ℚ {δ}) := by
      by_contra hle1
      have hpos : 0 < Module.finrank ℚ (IntermediateField.adjoin ℚ {δ}) := Module.finrank_pos
      have hbot : (⊥ : IntermediateField ℚ Ω) = IntermediateField.adjoin ℚ {δ} :=
        IntermediateField.eq_of_le_of_finrank_eq bot_le (by rw [IntermediateField.finrank_bot]; omega)
      exact hδ_not_bot (hbot ▸ IntermediateField.subset_adjoin ℚ {δ} rfl)
    have hle2 : Module.finrank ℚ (IntermediateField.adjoin ℚ {δ}) ≤ 2 :=
      (Submodule.finrank_mono
        (show (IntermediateField.adjoin ℚ {δ}).toSubmodule ≤ K.toSubmodule from hle)).trans_eq hK2
    exact (IntermediateField.eq_of_le_of_finrank_eq hle (by rw [hK2]; omega)).symm
  exact ⟨d, δ, hd0, hd_sf, hδ_K, hδ2, hK_eq⟩

private lemma not_dvd_of_quadratic_unramified_at
    {p : ℕ} [hp : Fact p.Prime] (_hp2 : p ≠ 2)
    {d : ℤ} (hd0 : d ≠ 0) (hd_sf : Squarefree d.natAbs) (hpd : p ∣ d.natAbs)
    {δ : AlgebraicClosure ℚ} (hδ2 : δ ^ 2 = (d : AlgebraicClosure ℚ))
    (ι : AlgebraicClosure ℚ →ₐ[ℚ] AlgebraicClosure ℚ_[p])
    (hunr : ∀ σ ∈ TauCeti.inertiaSubgroup ℚ_[p], restrictAlgEquivFromLocal ι σ δ = δ) :
    False := by
  let K_ur := TauCeti.maximalUnramifiedExtension ℚ_[p] (AlgebraicClosure ℚ_[p])
  let E_loc : IntermediateField ℚ_[p] (AlgebraicClosure ℚ_[p]) := IntermediateField.adjoin ℚ_[p] {ι δ}
  have hle_ur : E_loc ≤ K_ur := by
    rw [show K_ur = TauCeti.maximalUnramifiedExtension ℚ_[p] (AlgebraicClosure ℚ_[p]) from rfl,
      TauCeti.maximalUnramifiedExtension_eq_fixedField_inf_separableClosure]
    refine le_inf ((IntermediateField.le_fixedField_iff_le_fixingSubgroup _ E_loc).2 fun σ hσ ↦
      (IntermediateField.mem_fixingSubgroup_iff _ _).mpr fun y hy ↦ ?_)
      (_root_.le_separableClosure ℚ_[p] _ E_loc)
    refine (IntermediateField.mem_fixedField_zpowers_iff _ y).1 <|
      (IntermediateField.adjoin_le_iff.mpr fun z hz ↦ ?_) hy
    rw [Set.mem_singleton_iff.mp hz]
    exact (IntermediateField.mem_fixedField_zpowers_iff _ (ι δ)).2
      (by rw [← restrictAlgEquivFromLocal_apply ι σ δ, hunr σ hσ])
  have hx_ur : ι δ ∈ K_ur := hle_ur (IntermediateField.subset_adjoin ℚ_[p] {ι δ} rfl)
  obtain ⟨u, hu⟩ := Int.natCast_dvd.mpr hpd
  have hpu : ¬ (p : ℤ) ∣ u := fun hpu' ↦ hp.out.not_isUnit <| hd_sf p <| by
    rw [hu, Int.natAbs_mul, Int.natAbs_natCast]; exact mul_dvd_mul_left p (Int.natCast_dvd.mp hpu')
  have hu_unit : IsUnit ((u : ℤ) : 𝒪[ℚ_[p]]) := _root_.Padic.isUnit_intCast_integerRing hpu
  obtain ⟨ϖ, hϖ_irr, hϖ_coe⟩ := (TauCeti.isUniformizer_iff_exists_irreducible ℚ_[p] _).mp
    (TauCeti.Padic.isUniformizer_natCast_self p)
  let π_d : ℚ_[p]ˣ := Units.mk0 (d : ℚ_[p]) (Int.cast_ne_zero.mpr hd0)
  have hπd : TauCeti.IsUniformizer ℚ_[p] π_d :=
    (TauCeti.isUniformizer_iff_exists_irreducible ℚ_[p] π_d).mpr
      ⟨hu_unit.unit * ϖ, (show Associated ϖ (hu_unit.unit * ϖ) from ⟨hu_unit.unit, mul_comm ϖ _⟩).irreducible hϖ_irr,
        by change ((hu_unit.unit : 𝒪[ℚ_[p]]) : ℚ_[p]) * (ϖ : ℚ_[p]) = (d : ℚ_[p])
           rw [show ((hu_unit.unit : 𝒪[ℚ_[p]]) : ℚ_[p]) = (u : ℚ_[p]) from rfl, hϖ_coe, hu]
           simp [mul_comm]⟩
  have hirr := TauCeti.X_pow_sub_C_irreducible_maximalUnramifiedExtension
    (K := ℚ_[p]) (Ω := AlgebraicClosure ℚ_[p]) hπd two_ne_zero
  let x_ur : K_ur := ⟨ι δ, hx_ur⟩
  have hroot : (Polynomial.X ^ 2 - Polynomial.C (algebraMap ℚ_[p] K_ur (π_d : ℚ_[p]))).IsRoot x_ur := by
    simp only [Polynomial.IsRoot, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X,
      Polynomial.eval_C, sub_eq_zero]
    apply Subtype.ext
    change (ι δ) ^ 2 = ((π_d : ℚ_[p]) : AlgebraicClosure ℚ_[p])
    rw [← map_pow, hδ2]; simp [π_d]
  obtain ⟨q, hq⟩ := Polynomial.dvd_iff_isRoot.mpr hroot
  have hq_ne0 : q ≠ 0 := fun h0 ↦ by
    have h1 := congrArg Polynomial.natDegree hq
    rw [h0, mul_zero, Polynomial.natDegree_zero, Polynomial.natDegree_X_pow_sub_C] at h1
    exact two_ne_zero h1
  have hq_deg : q.natDegree = 1 := by
    have h1 := congrArg Polynomial.natDegree hq
    rw [Polynomial.natDegree_X_pow_sub_C,
      Polynomial.natDegree_mul (Polynomial.X_sub_C_ne_zero x_ur) hq_ne0,
      Polynomial.natDegree_X_sub_C] at h1
    omega
  rcases hirr.isUnit_or_isUnit hq with hu1 | hu2
  · exact Nat.one_ne_zero (by simpa using Polynomial.natDegree_eq_zero_of_isUnit hu1)
  · exact Nat.one_ne_zero (hq_deg ▸ Polynomial.natDegree_eq_zero_of_isUnit hu2)

private lemma finite_quadratic_subfields_unramified_outside
    (S_bad : Finset ℕ) (h2 : 2 ∈ S_bad) :
    (UnramifiedQuadraticFields S_bad).Finite := by
  let Ω := AlgebraicClosure ℚ
  let S_primes := S_bad.filter Nat.Prime
  let P_primes := ∏ p ∈ S_primes, p
  have hP_pos : 0 < P_primes := Finset.prod_pos fun p hp ↦ (Finset.mem_filter.mp hp).2.pos
  let T' : Set ℤ := {d : ℤ | d ≠ 0 ∧ d.natAbs ∣ P_primes}
  have hT'_fin : T'.Finite :=
    ((Finset.Icc (-(P_primes : ℤ)) (P_primes : ℤ)).finite_toSet).subset fun d ⟨_, hdvd⟩ ↦ by
      rw [Finset.mem_coe, Finset.mem_Icc]
      have hle : d.natAbs ≤ P_primes := Nat.le_of_dvd hP_pos hdvd
      omega
  let Q := UnramifiedQuadraticFields S_bad
  have hex_map : ∀ K ∈ Q, ∃ d ∈ T', ∃ δ : Ω, δ ∈ K ∧ δ ^ 2 = (d : Ω) ∧
      K = IntermediateField.adjoin ℚ {δ} := by
    intro K ⟨_, hK2, hunr⟩
    obtain ⟨d, δ, hd0, hd_sf, hδK, hδ2, hKeq⟩ := exists_sq_eq_squarefree_int_of_finrank_two K hK2
    refine ⟨d, ⟨hd0, ?_⟩, δ, hδK, hδ2, hKeq⟩
    have hsub : d.natAbs.primeFactors ⊆ S_primes := fun p hp_pf ↦ by
      have hp_pr : p.Prime := Nat.prime_of_mem_primeFactors hp_pf
      refine Finset.mem_filter.mpr ⟨by_contra fun hp_not ↦ ?_, hp_pr⟩
      have : Fact p.Prime := ⟨hp_pr⟩
      let ι : AlgebraicClosure ℚ →ₐ[ℚ] AlgebraicClosure ℚ_[p] := IsAlgClosed.lift
      exact not_dvd_of_quadratic_unramified_at (p := p) (fun h ↦ hp_not (h ▸ h2)) hd0 hd_sf
        (Nat.dvd_of_mem_primeFactors hp_pf) hδ2 ι
        (fun σ hσ ↦ hunr p hp_not ι σ hσ δ hδK)
    rw [← Nat.prod_primeFactors_of_squarefree hd_sf]
    exact Finset.prod_dvd_prod_of_subset _ _ id hsub
  choose f hfT δf hδK hδ2 hfK using fun K : Q ↦ hex_map K.1 K.2
  have hinj : Function.Injective (fun K : Q ↦ (⟨f K, hfT K⟩ : T')) := fun K₁ K₂ heq ↦ by
    have hfeq : f K₁ = f K₂ := congrArg Subtype.val heq
    have hpm : δf K₂ = δf K₁ ∨ δf K₂ = -(δf K₁) :=
      sq_eq_sq_iff_eq_or_eq_neg.mp (by rw [hδ2 K₁, hδ2 K₂, hfeq])
    have hle12 : K₁.1 ≤ K₂.1 := (hfK K₁).symm ▸ IntermediateField.adjoin_le_iff.mpr fun x hx ↦ by
      rw [Set.mem_singleton_iff.mp hx]
      rcases hpm with h | h
      · rw [← h]; exact hδK K₂
      · rw [show δf K₁ = -(δf K₂) from (neg_eq_iff_eq_neg.mpr h).symm]; exact K₂.1.neg_mem (hδK K₂)
    have hle21 : K₂.1 ≤ K₁.1 := (hfK K₂).symm ▸ IntermediateField.adjoin_le_iff.mpr fun x hx ↦ by
      rw [Set.mem_singleton_iff.mp hx]
      rcases hpm with h | h <;> [rw [h]; rw [h]]
      · exact hδK K₁
      · exact K₁.1.neg_mem (hδK K₁)
    exact Subtype.ext (le_antisymm hle12 hle21)
  have : Finite T' := Set.finite_coe_iff.mpr hT'_fin
  have : Finite Q := Finite.of_injective _ hinj
  exact Set.finite_coe_iff.mp ‹Finite Q›

end QuadraticFields

/-! ### Local inertia and Dickson exclusions -/

section InertiaAndDickson

private lemma not_card_proj_le_60_of_good (E : EllipticModelℤ)
    (p : ℕ) [hp : Fact p.Prime] (hp61 : 61 < p) (hgood : E.HasGoodReductionAt p)
    (b : Module.Basis (Fin 2) (ZMod p)
      (AddSubgroup.torsionBy ((E.toWeierstrassCurve ℚ) ⁄ (AlgebraicClosure ℚ)).toAffine.Point (p : ℤ))) :
    ¬ Nat.card ((galRepGL (E.toWeierstrassCurve ℚ) p b).range.map Matrix.ProjGenLinGroup.mk) ≤ 60 := by
  intro hle
  obtain ⟨x, hx, hord⟩ := good_prime_exists_proj_order_p_sub_one_or_add_one E p (by omega) hgood b
  have hdvd := Subgroup.orderOf_dvd_natCard
    ((galRepGL (E.toWeierstrassCurve ℚ) p b).range.map Matrix.ProjGenLinGroup.mk)
    (Subgroup.mem_map_of_mem _ hx)
  have : Finite ((galRepGL (E.toWeierstrassCurve ℚ) p b).range.map Matrix.ProjGenLinGroup.mk) := by
    change Finite (↥(((galRepGL (E.toWeierstrassCurve ℚ) p b).range.map Matrix.ProjGenLinGroup.mk :
      Set (Matrix.ProjGenLinGroup (Fin 2) (ZMod p)))))
    have hfin_range : ((galRepGL (E.toWeierstrassCurve ℚ) p b).range : Set (GL (Fin 2) (ZMod p))).Finite :=
      Set.toFinite _
    exact (hfin_range.image Matrix.ProjGenLinGroup.mk).to_subtype
  have hord_le : orderOf (Matrix.ProjGenLinGroup.mk x) ≤ 60 :=
    (Nat.le_of_dvd Nat.card_pos hdvd).trans hle
  rcases hord with h | h <;> omega

lemma lift_zmod_unit_padicInt {p : ℕ} [Fact p.Prime] (a : (ZMod p)ˣ) :
    ∃ u : ℤ_[p]ˣ, PadicInt.toZMod (u : ℤ_[p]) = a.1 := by
  have h_ndvd : ¬ ((p : ℤ) ∣ (a.1.val : ℤ)) := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]; simp
  let u₀ : ℤ_[p] := (_root_.Padic.integerRingEquiv p) ((a.1.val : ℤ) : 𝒪[ℚ_[p]])
  have hu₀_unit : IsUnit u₀ :=
    (_root_.Padic.isUnit_intCast_integerRing h_ndvd).map (_root_.Padic.integerRingEquiv p).toRingHom
  exact ⟨hu₀_unit.unit, by simp [u₀]⟩

section InertiaCartan

variable (W : WeierstrassCurve ℚ) [W.IsElliptic] {p : ℕ} [hp : Fact p.Prime]
  (b : Module.Basis (Fin 2) (ZMod p)
    (AddSubgroup.torsionBy (W ⁄ (AlgebraicClosure ℚ)).toAffine.Point (p : ℤ)))

private lemma not_range_le_nonSplitCartan_of_complexConj
    (hp3 : 3 ≤ p) (d : ZMod p) (hd : ¬ IsSquare d) (g : GL (Fin 2) (ZMod p))
    (hsub : ∀ σ : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ,
      g * galRepGL W p b σ * g⁻¹ ∈ nonSplitCartan p d hd) :
    False := by
  obtain ⟨c, hc2, _, hc_prop⟩ := exists_complexConj_galRepGL
  obtain ⟨hdet, _⟩ := hc_prop W p b
  let M := g * galRepGL W p b c * g⁻¹
  have hM_mem := mem_nonSplitCartan_iff.mp (hsub c)
  have hM2' : (M * M : GL (Fin 2) (ZMod p)).val = 1 := by
    rw [← Units.val_one, ← show M * M = 1 by
      rw [show (g * galRepGL W p b c * g⁻¹) * (g * galRepGL W p b c * g⁻¹) =
        g * (galRepGL W p b c ^ 2) * g⁻¹ by rw [sq]; group, ← map_pow, hc2, map_one, mul_one,
        mul_inv_cancel]]
  have hM_det : (M : Matrix (Fin 2) (Fin 2) (ZMod p)).det = -1 := by
    simp only [M, Units.val_mul, Matrix.det_mul]
    rw [mul_right_comm, ← Matrix.det_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one,
      Matrix.det_one, one_mul, hdet]
  let a : ZMod p := (M : Matrix (Fin 2) (Fin 2) (ZMod p)) 0 0
  let b₀ : ZMod p := (M : Matrix (Fin 2) (Fin 2) (ZMod p)) 0 1
  have hM11 : (M : Matrix (Fin 2) (Fin 2) (ZMod p)) 1 1 = a := hM_mem.1.symm
  have hM10 : (M : Matrix (Fin 2) (Fin 2) (ZMod p)) 1 0 = d * b₀ := hM_mem.2
  have h2_01 : 2 * a * b₀ = 0 := by
    have h01 := congrFun (congrFun hM2' 0) 1
    rw [Units.val_mul, Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply_ne (by decide), hM11] at h01
    linear_combination h01
  have h2_00 : a ^ 2 + d * b₀ ^ 2 = 1 := by
    have h00 := congrFun (congrFun hM2' 0) 0
    rw [Units.val_mul, Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply_eq (0 : Fin 2), hM10] at h00
    linear_combination h00
  have hdet_eq : a ^ 2 - d * b₀ ^ 2 = -1 := by
    rw [Matrix.det_fin_two, hM11, hM10] at hM_det; linear_combination hM_det
  have h2_ne0 : (2 : ZMod p) ≠ 0 := fun h0 ↦ by
    have := Nat.le_of_dvd (by norm_num) ((ZMod.natCast_eq_zero_iff 2 p).mp h0); omega
  rcases mul_eq_zero.mp h2_01 with h2a | hb0
  · have ha0 : a = 0 := (mul_eq_zero.mp h2a).resolve_left h2_ne0
    have hdb : d * b₀ ^ 2 = 1 := by simpa [ha0] using h2_00
    have hb0 : b₀ ≠ 0 := fun hb ↦ by simp [hb] at hdb
    exact hd ⟨b₀⁻¹, by
      calc d = d * (b₀ * b₀⁻¹) ^ 2 := by rw [mul_inv_cancel₀ hb0, one_pow, mul_one]
        _ = (d * b₀ ^ 2) * (b₀⁻¹) ^ 2 := by ring
        _ = b₀⁻¹ * b₀⁻¹ := by rw [hdb, one_mul, sq]⟩
  · have ha1 : a ^ 2 = 1 := by simpa [hb0] using h2_00
    have ha_1 : a ^ 2 = -1 := by simpa [hb0] using hdet_eq
    exact h2_ne0 (by linear_combination ha_1 - ha1)

private lemma ordinary_inertia_mem_index_two_subgroup
    (hp5 : 5 ≤ p) (ι : AlgebraicClosure ℚ →ₐ[ℚ] AlgebraicClosure ℚ_[p])
    (hord : ((W.baseChange ℚ_[p]).minimal 𝒪[ℚ_[p]]).HasGoodOrdinaryReduction 𝒪[ℚ_[p]] p)
    {C N : Subgroup (GL (Fin 2) (ZMod p))}
    (htr0 : ∀ x ∈ N, x ∉ C → Matrix.trace (x : Matrix (Fin 2) (Fin 2) (ZMod p)) = 0)
    (g : GL (Fin 2) (ZMod p))
    (hgN : ∀ σ ∈ TauCeti.inertiaSubgroup ℚ_[p], g * localGalRepGL W p b ι σ * g⁻¹ ∈ N) :
    ∀ σ ∈ TauCeti.inertiaSubgroup ℚ_[p], g * localGalRepGL W p b ι σ * g⁻¹ ∈ C := by
  obtain ⟨g₀, hg₀⟩ := ordinary_inertia_upper_triangular W p ι hord b
  have htr_ord : ∀ σ ∈ TauCeti.inertiaSubgroup ℚ_[p],
      Matrix.trace ((g * localGalRepGL W p b ι σ * g⁻¹ : GL (Fin 2) (ZMod p)) :
        Matrix (Fin 2) (Fin 2) (ZMod p)) =
        PadicInt.toZMod (TauCeti.localCyclotomicCharacter p ℚ_[p] σ) + 1 := fun σ hσ ↦ by
    obtain ⟨_, h11, h00⟩ := hg₀ σ hσ
    have hconj : (g * localGalRepGL W p b ι σ * g⁻¹ : GL (Fin 2) (ZMod p)) =
        (g * g₀⁻¹) * (g₀ * localGalRepGL W p b ι σ * g₀⁻¹) * (g * g₀⁻¹)⁻¹ := by
      simp only [mul_inv_rev, inv_inv]; group
    rw [hconj, Units.val_mul, Units.val_mul, Matrix.trace_mul_comm, ← Matrix.mul_assoc,
      ← Units.val_mul, inv_mul_cancel, Units.val_one, Matrix.one_mul, Matrix.trace_fin_two, h00, h11]
  have h2_ne0 : (2 : ZMod p) ≠ 0 := fun h0 ↦ by
    have := Nat.le_of_dvd (by norm_num) ((ZMod.natCast_eq_zero_iff 2 p).mp h0); omega
  obtain ⟨u₂, hu₂⟩ := lift_zmod_unit_padicInt (Units.mk0 2 h2_ne0)
  obtain ⟨τ, hτ_in, hτ_χ⟩ := surjective_localCyclotomicCharacter_on_inertia p u₂
  have hτ_in_C : g * localGalRepGL W p b ι τ * g⁻¹ ∈ C := by
    by_contra hnot
    have h30 : (3 : ZMod p) = 0 := by
      have htr := htr_ord τ hτ_in
      rw [hτ_χ, hu₂, Units.val_mk0] at htr
      rw [← show (2 : ZMod p) + 1 = 3 by ring, ← htr]
      exact htr0 _ (hgN τ hτ_in) hnot
    have := Nat.le_of_dvd (by norm_num) ((ZMod.natCast_eq_zero_iff 3 p).mp h30); omega
  intro σ hσ
  by_contra hnot
  have hστ_in := (TauCeti.inertiaSubgroup ℚ_[p]).mul_mem hσ hτ_in
  have hστ_not : g * localGalRepGL W p b ι (σ * τ) * g⁻¹ ∉ C := fun hmem ↦ hnot <| by
    have heq : (g * localGalRepGL W p b ι σ * g⁻¹) * (g * localGalRepGL W p b ι τ * g⁻¹) =
        g * localGalRepGL W p b ι (σ * τ) * g⁻¹ := by rw [map_mul]; group
    rw [← heq] at hmem
    simpa [mul_assoc] using C.mul_mem hmem (C.inv_mem hτ_in_C)
  have h1 : PadicInt.toZMod ((TauCeti.localCyclotomicCharacter p ℚ_[p] σ : ℤ_[p]ˣ) : ℤ_[p]) + 1 = 0 :=
    (htr_ord σ hσ).symm.trans (htr0 _ (hgN σ hσ) hnot)
  have h2 : PadicInt.toZMod ((TauCeti.localCyclotomicCharacter p ℚ_[p] (σ * τ) : ℤ_[p]ˣ) : ℤ_[p]) + 1 = 0 :=
    (htr_ord (σ * τ) hστ_in).symm.trans (htr0 _ (hgN (σ * τ) hστ_in) hστ_not)
  have hχ_στ : PadicInt.toZMod ((TauCeti.localCyclotomicCharacter p ℚ_[p] (σ * τ) : ℤ_[p]ˣ) : ℤ_[p]) = -2 := by
    rw [map_mul, Units.val_mul, map_mul, hτ_χ, hu₂, Units.val_mk0]
    have hσ_eq : PadicInt.toZMod ((TauCeti.localCyclotomicCharacter p ℚ_[p] σ : ℤ_[p]ˣ) : ℤ_[p]) = -1 := by
      linear_combination h1
    rw [hσ_eq]; ring
  rw [hχ_στ] at h2
  exact one_ne_zero (by linear_combination -h2)

private lemma supersingular_inertia_mem_nonSplitCartan
    (hp5 : 5 ≤ p) (d : ZMod p) (hd : ¬ IsSquare d)
    (ι : AlgebraicClosure ℚ →ₐ[ℚ] AlgebraicClosure ℚ_[p])
    (hss : ((W.baseChange ℚ_[p]).minimal 𝒪[ℚ_[p]]).HasGoodSupersingularReduction 𝒪[ℚ_[p]] p)
    (g : GL (Fin 2) (ZMod p))
    (hgN : ∀ σ ∈ TauCeti.inertiaSubgroup ℚ_[p],
      g * localGalRepGL W p b ι σ * g⁻¹ ∈ nonSplitCartanNormalizer p d hd) :
    ∀ σ ∈ TauCeti.inertiaSubgroup ℚ_[p],
      g * localGalRepGL W p b ι σ * g⁻¹ ∈ nonSplitCartan p d hd := by
  obtain ⟨g₀, hg₀_in, hg₀_surj⟩ :=
    supersingular_inertia_nonSplitCartan W p (by omega : 3 ≤ p) d hd ι hss b
  have hd0 : d ≠ 0 := fun h0 ↦ hd ⟨0, by rw [h0, zero_mul]⟩
  have hd1 : d ≠ 1 := fun h1 ↦ hd ⟨1, by rw [h1, one_mul]⟩
  have hdetM₀ : (!![1, 1; d, 1] : Matrix (Fin 2) (Fin 2) (ZMod p)).det ≠ 0 := by
    simp [Matrix.det_fin_two, sub_ne_zero.mpr hd1.symm]
  let M₀ : GL (Fin 2) (ZMod p) := Matrix.GeneralLinearGroup.mkOfDetNeZero !![1, 1; d, 1] hdetM₀
  obtain ⟨τ, hτ_in, hτ_eq⟩ := hg₀_surj M₀ (mem_nonSplitCartan_iff.mpr (by simp [M₀]))
  let y := g * localGalRepGL W p b ι τ * g⁻¹
  have hy_conj : y = (g * g₀⁻¹) * M₀ * (g * g₀⁻¹)⁻¹ := by
    rw [← hτ_eq]; simp only [y, mul_inv_rev, inv_inv]; group
  have h2_ne0 : (2 : ZMod p) ≠ 0 := fun h0 ↦ by
    have := Nat.le_of_dvd (by norm_num) ((ZMod.natCast_eq_zero_iff 2 p).mp h0); omega
  have hy_tr : Matrix.trace (y : Matrix (Fin 2) (Fin 2) (ZMod p)) = 2 := by
    rw [hy_conj, Units.val_mul, Units.val_mul, Matrix.trace_mul_comm, ← Matrix.mul_assoc,
      ← Units.val_mul, inv_mul_cancel, Units.val_one, Matrix.one_mul, Matrix.trace_fin_two]
    simp [M₀]; ring
  have hy_det : Matrix.det (y : Matrix (Fin 2) (Fin 2) (ZMod p)) = 1 - d := by
    rw [hy_conj, Units.val_mul, Units.val_mul, Matrix.det_mul, Matrix.det_mul, mul_right_comm,
      ← Matrix.det_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one, Matrix.det_one, one_mul]
    simp [M₀, Matrix.det_fin_two]
  have hy_mem : y ∈ nonSplitCartan p d hd := by
    by_contra hnot
    exact h2_ne0 (hy_tr ▸ trace_eq_zero_of_mem_nonSplitCartanNormalizer_notMem (hgN τ hτ_in) hnot)
  rw [mem_nonSplitCartan_iff] at hy_mem
  have hy00 : (y : Matrix (Fin 2) (Fin 2) (ZMod p)) 0 0 = 1 := by
    rw [Matrix.trace_fin_two, ← hy_mem.1, ← two_mul] at hy_tr
    exact mul_left_cancel₀ h2_ne0 (by simpa using hy_tr)
  have hy11 : (y : Matrix (Fin 2) (Fin 2) (ZMod p)) 1 1 = 1 := hy_mem.1.symm.trans hy00
  let b' := (y : Matrix (Fin 2) (Fin 2) (ZMod p)) 0 1
  have hy10 : (y : Matrix (Fin 2) (Fin 2) (ZMod p)) 1 0 = d * b' := hy_mem.2
  have hb'_ne0 : b' ≠ 0 := fun hb0 ↦ hd0 <| by
    rw [Matrix.det_fin_two, hy00, hy11, hy10,
      show (y : Matrix (Fin 2) (Fin 2) (ZMod p)) 0 1 = b' from rfl,
      hb0, mul_zero, mul_one, zero_mul, sub_zero] at hy_det
    linear_combination hy_det
  intro σ hσ
  by_contra hnot
  let x := g * localGalRepGL W p b ι σ * g⁻¹
  have hcomm : x * y = y * x := by
    have hcomm0 : (g₀ * localGalRepGL W p b ι σ * g₀⁻¹) * (g₀ * localGalRepGL W p b ι τ * g₀⁻¹) =
        (g₀ * localGalRepGL W p b ι τ * g₀⁻¹) * (g₀ * localGalRepGL W p b ι σ * g₀⁻¹) := by
      let A := g₀ * localGalRepGL W p b ι σ * g₀⁻¹
      let B := g₀ * localGalRepGL W p b ι τ * g₀⁻¹
      have hA := mem_nonSplitCartan_iff.mp (hg₀_in σ hσ)
      have hB := mem_nonSplitCartan_iff.mp (hg₀_in τ hτ_in)
      change A * B = B * A
      apply Units.ext; ext i j
      fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Fin.sum_univ_two,
          show A.val 0 0 = A.val 1 1 from hA.1, show A.val 1 0 = d * A.val 0 1 from hA.2,
          show B.val 0 0 = B.val 1 1 from hB.1, show B.val 1 0 = d * B.val 0 1 from hB.2] <;>
        ring
    have h1 : localGalRepGL W p b ι σ * localGalRepGL W p b ι τ =
        localGalRepGL W p b ι τ * localGalRepGL W p b ι σ := by
      simpa [mul_assoc] using congrArg (fun M ↦ g₀⁻¹ * M * g₀) hcomm0
    calc x * y = g * (localGalRepGL W p b ι σ * localGalRepGL W p b ι τ) * g⁻¹ := by simp [x, y, mul_assoc]
      _ = g * (localGalRepGL W p b ι τ * localGalRepGL W p b ι σ) * g⁻¹ := by rw [h1]
      _ = y * x := by simp [x, y, mul_assoc]
  rcases mem_nonSplitCartanNormalizer_iff.mp (hgN σ hσ) with hx_in | ⟨hx_diag, hx_off⟩
  · exact hnot hx_in
  · change (x : Matrix (Fin 2) (Fin 2) (ZMod p)) 0 0 = -(x : Matrix (Fin 2) (Fin 2) (ZMod p)) 1 1 at hx_diag
    change (x : Matrix (Fin 2) (Fin 2) (ZMod p)) 1 0 = -d * (x : Matrix (Fin 2) (Fin 2) (ZMod p)) 0 1 at hx_off
    have hcomm_val : (x * y : GL (Fin 2) (ZMod p)).val = (y * x : GL (Fin 2) (ZMod p)).val := congrArg Units.val hcomm
    have h00_eq := congrFun (congrFun hcomm_val 0) 0
    simp only [Units.val_mul, Matrix.mul_apply, Fin.sum_univ_two, hy00, hy10,
      show (y : Matrix (Fin 2) (Fin 2) (ZMod p)) 0 1 = b' from rfl, hx_diag, hx_off] at h00_eq
    have hx01 : (x : Matrix (Fin 2) (Fin 2) (ZMod p)) 0 1 = 0 :=
      (mul_eq_zero.mp (by linear_combination h00_eq :
        (2 * d * b') * (x : Matrix (Fin 2) (Fin 2) (ZMod p)) 0 1 = 0)).resolve_left
        (mul_ne_zero (mul_ne_zero h2_ne0 hd0) hb'_ne0)
    have h01_eq := congrFun (congrFun hcomm_val 0) 1
    simp only [Units.val_mul, Matrix.mul_apply, Fin.sum_univ_two, hy00, hy11,
      show (y : Matrix (Fin 2) (Fin 2) (ZMod p)) 0 1 = b' from rfl,
      hx_diag, hx01, mul_zero, zero_mul, add_zero, zero_add] at h01_eq
    have hx11 : (x : Matrix (Fin 2) (Fin 2) (ZMod p)) 1 1 = 0 :=
      (mul_eq_zero.mp (by linear_combination -h01_eq :
        (2 * b') * (x : Matrix (Fin 2) (Fin 2) (ZMod p)) 1 1 = 0)).resolve_left
        (mul_ne_zero h2_ne0 hb'_ne0)
    exact x.det_ne_zero (by rw [Matrix.det_fin_two, hx11, hx01, mul_zero, zero_mul, sub_zero])

end InertiaCartan

end InertiaAndDickson

/-! ### Quadratic splitting field attached to a Cartan normalizer image -/

section CartanField

private lemma hasGoodReductionAt_of_discr_lt (E : EllipticModelℤ) {ℓ : ℕ} (hℓ : ℓ.Prime)
    (hdiscr : E.discr.natAbs < ℓ) : E.HasGoodReductionAt ℓ :=
  ⟨hℓ, fun hdvd ↦ absurd (Nat.le_of_dvd (Int.natAbs_pos.mpr E.discr_ne_zero') (Int.natCast_dvd.mp hdvd))
    (not_le_of_gt hdiscr)⟩

private lemma exists_quadratic_field_of_cartanNormalizer
    (E : EllipticModelℤ) {p : ℕ} [hp : Fact p.Prime]
    (b : Module.Basis (Fin 2) (ZMod p)
      (AddSubgroup.torsionBy ((E.toWeierstrassCurve ℚ) ⁄ (AlgebraicClosure ℚ)).toAffine.Point (p : ℤ)))
    {C N : Subgroup (GL (Fin 2) (ZMod p))} (hCN : C ≤ N)
    (hmul : ∀ x y, x ∈ N → x ∉ C → y ∈ N → y ∉ C → x * y ∈ C)
    (g : GL (Fin 2) (ZMod p))
    (hgN : ∀ σ : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ,
      g * galRepGL (E.toWeierstrassCurve ℚ) p b σ * g⁻¹ ∈ N)
    (h_not_sub : ∃ σ₀ : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ,
      g * galRepGL (E.toWeierstrassCurve ℚ) p b σ₀ * g⁻¹ ∉ C)
    (h_ell_inert : ∀ (ι : AlgebraicClosure ℚ →ₐ[ℚ] AlgebraicClosure ℚ_[p])
      (σ : Field.absoluteGaloisGroup ℚ_[p]), σ ∈ TauCeti.inertiaSubgroup ℚ_[p] →
      g * localGalRepGL (E.toWeierstrassCurve ℚ) p b ι σ * g⁻¹ ∈ C) :
    ∃ (K : IntermediateField ℚ (AlgebraicClosure ℚ))
      (_ : FiniteDimensional ℚ K) (_ : NumberField K) (_ : IsGalois ℚ K),
      Module.finrank ℚ K = 2 ∧
      K ≤ divisionField (E.toWeierstrassCurve ℚ) p ∧
      (∀ σ : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ,
        σ ∈ K.fixingSubgroup ↔ g * galRepGL (E.toWeierstrassCurve ℚ) p b σ * g⁻¹ ∈ C) ∧
      IsUnramifiedOutside K (insert 2 E.discr.natAbs.primeFactors) := by
  let W := E.toWeierstrassCurve ℚ
  have : W.IsElliptic := E.isElliptic_of_charZero
  let L := divisionField W p
  have : FiniteDimensional ℚ L := finiteDimensional_divisionField W p
  have : Normal ℚ L := normal_divisionField W p
  have : IsGalois ℚ L := isGalois_divisionField W p
  let H_L : Subgroup (L ≃ₐ[ℚ] L) := C.comap ((MulAut.conj g).toMonoidHom.comp (divisionFieldRepGL W p b))
  have hL_N : ∀ τ : L ≃ₐ[ℚ] L, g * divisionFieldRepGL W p b τ * g⁻¹ ∈ N := fun τ ↦ by
    obtain ⟨σ, hσ⟩ := lift_algEquiv_of_divisionField W p τ
    have heq := galRepGL_eq_divisionFieldRepGL_comp W p b σ
    rw [hσ] at heq; rw [← heq]; exact hgN σ
  obtain ⟨σ₀, hσ₀⟩ := h_not_sub
  let τ₀ := restrictToDivisionField W p σ₀
  have hτ₀_not : τ₀ ∉ H_L := by
    change g * divisionFieldRepGL W p b (restrictToDivisionField W p σ₀) * g⁻¹ ∉ C
    rwa [← galRepGL_eq_divisionFieldRepGL_comp]
  have hHL_norm : H_L.Normal := ⟨fun n hn a ↦ by
    by_cases ha : a ∈ H_L
    · exact H_L.mul_mem (H_L.mul_mem ha hn) (H_L.inv_mem ha)
    · have hainv : a⁻¹ ∉ H_L := fun h ↦ ha (by simpa using H_L.inv_mem h)
      have han_out : a * n ∉ H_L := fun h ↦ ha (by simpa [mul_assoc] using H_L.mul_mem h (H_L.inv_mem hn))
      change g * divisionFieldRepGL W p b (a * n * a⁻¹) * g⁻¹ ∈ C
      rw [show g * divisionFieldRepGL W p b (a * n * a⁻¹) * g⁻¹ =
        (g * divisionFieldRepGL W p b (a * n) * g⁻¹) * (g * divisionFieldRepGL W p b a⁻¹ * g⁻¹) by
        rw [map_mul]; group]
      exact hmul _ _ (hL_N (a * n)) han_out (hL_N a⁻¹) hainv⟩
  have hHL_idx : H_L.index = 2 := by
    change Nat.card ((L ≃ₐ[ℚ] L) ⧸ H_L) = 2
    let f : Bool → (L ≃ₐ[ℚ] L) ⧸ H_L := fun b ↦ if b then QuotientGroup.mk 1 else QuotientGroup.mk τ₀
    have hbij : Function.Bijective f := ⟨fun a b hab ↦ by
      cases a <;> cases b <;> try rfl
      · simp only [f, Bool.false_eq_true, ↓reduceIte, QuotientGroup.eq, mul_one] at hab
        exact absurd (inv_mem hab) hτ₀_not
      · simp only [f, Bool.false_eq_true, ↓reduceIte, QuotientGroup.eq, inv_one, one_mul] at hab
        exact absurd hab hτ₀_not, fun q ↦ by
      obtain ⟨τ, rfl⟩ := QuotientGroup.mk_surjective q
      by_cases hτ : τ ∈ H_L
      · exact ⟨true, by change QuotientGroup.mk 1 = QuotientGroup.mk τ; rw [QuotientGroup.eq]; simpa using hτ⟩
      · refine ⟨false, ?_⟩
        simp only [f, Bool.false_eq_true, ↓reduceIte, QuotientGroup.eq]
        change g * divisionFieldRepGL W p b (τ₀⁻¹ * τ) * g⁻¹ ∈ C
        rw [show g * divisionFieldRepGL W p b (τ₀⁻¹ * τ) * g⁻¹ =
          (g * divisionFieldRepGL W p b τ₀⁻¹ * g⁻¹) * (g * divisionFieldRepGL W p b τ * g⁻¹) by
          rw [map_mul]; group]
        exact hmul _ _ (hL_N τ₀⁻¹) (fun h ↦ hτ₀_not (by simpa using H_L.inv_mem h)) (hL_N τ) hτ⟩
    rw [← Nat.card_congr (Equiv.ofBijective f hbij), Nat.card_eq_fintype_card, Fintype.card_bool]
  let F_L : IntermediateField ℚ L := IntermediateField.fixedField H_L
  have : H_L.Normal := hHL_norm
  have hFL_dim : Module.finrank ℚ F_L = 2 := by
    have hmul_dim := Module.finrank_mul_finrank ℚ F_L L
    rw [IntermediateField.finrank_fixedField_eq_card H_L,
      ← IsGalois.card_aut_eq_finrank ℚ L, ← Subgroup.card_mul_index H_L, hHL_idx] at hmul_dim
    exact mul_right_cancel₀ (Nat.card_pos (α := H_L)).ne' (hmul_dim.trans (mul_comm _ _))
  let K : IntermediateField ℚ (AlgebraicClosure ℚ) := F_L.map L.val
  let eFK : F_L ≃ₐ[ℚ] K := F_L.equivMap L.val
  have hK_fin : FiniteDimensional ℚ K := eFK.toLinearEquiv.finiteDimensional
  have hK_gal : IsGalois ℚ K := by have := Normal.of_algEquiv eFK; exact ⟨⟩
  have hK_fix : ∀ σ : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ,
      σ ∈ K.fixingSubgroup ↔ g * galRepGL W p b σ * g⁻¹ ∈ C := fun σ ↦ by
    rw [IntermediateField.mem_fixingSubgroup_iff]
    constructor
    · intro hσ
      have hres_fix : restrictToDivisionField W p σ ∈ F_L.fixingSubgroup :=
        (IntermediateField.mem_fixingSubgroup_iff _ _).mpr fun y hy ↦
          Subtype.ext ((AlgEquiv.restrictNormal_commutes σ L y).trans (hσ y.1 ⟨y, hy, rfl⟩))
      rw [IntermediateField.fixingSubgroup_fixedField] at hres_fix
      exact (galRepGL_eq_divisionFieldRepGL_comp W p b σ).symm ▸ hres_fix
    · rintro hσ x ⟨y, hy, rfl⟩
      have hres_mem : restrictToDivisionField W p σ ∈ H_L := by
        change g * divisionFieldRepGL W p b (restrictToDivisionField W p σ) * g⁻¹ ∈ C
        rwa [← galRepGL_eq_divisionFieldRepGL_comp]
      rw [← IntermediateField.fixingSubgroup_fixedField H_L, IntermediateField.mem_fixingSubgroup_iff] at hres_mem
      exact (AlgEquiv.restrictNormal_commutes σ L y).symm.trans (congrArg Subtype.val (hres_mem y hy))
  refine ⟨K, hK_fin, ⟨⟩, hK_gal, by rw [← eFK.toLinearEquiv.finrank_eq, hFL_dim],
    fun x ⟨y, _, hy⟩ ↦ hy ▸ (y : L).property, hK_fix, fun q hq hq_not ι σ hσ x hx ↦ ?_⟩
  have hgood_q : E.HasGoodReductionAt q := ⟨hq.out, fun hdvd ↦ hq_not <|
    Finset.mem_insert_of_mem (Nat.mem_primeFactors.mpr ⟨hq.out, Int.natCast_dvd.mp hdvd,
      Int.natAbs_ne_zero.mpr E.discr_ne_zero'⟩)⟩
  by_cases hqp : q = p
  · subst hqp
    exact (IntermediateField.mem_fixingSubgroup_iff _ _).mp
      ((hK_fix (restrictAlgEquivFromLocal ι σ)).mpr (h_ell_inert ι σ hσ)) x hx
  · have htriv := localGalRepGL_eq_one_of_good_inertia E hqp hgood_q ι b σ hσ
    have h1 : g * galRepGL W p b (restrictAlgEquivFromLocal ι σ) * g⁻¹ = 1 := by
      rw [← localGalRepGL_apply, htriv, mul_one, mul_inv_cancel]
    exact (IntermediateField.mem_fixingSubgroup_iff _ _).mp
      ((hK_fix (restrictAlgEquivFromLocal ι σ)).mpr (h1 ▸ C.one_mem)) x hx

end CartanField

section BranchHelpers

section BranchFieldHelpers

variable (E : EllipticModelℤ)

private lemma splitCartan_field_of_prime (B_borel : ℕ)
    (hB_borel : ∀ (p : ℕ) [Fact p.Prime], B_borel < p →
      ∀ (b : Module.Basis (Fin 2) (ZMod p)
        (AddSubgroup.torsionBy ((E.toWeierstrassCurve ℚ) ⁄ (AlgebraicClosure ℚ)).toAffine.Point (p : ℤ))),
        ¬ ∃ g : GL (Fin 2) (ZMod p),
          ∀ x ∈ (galRepGL (E.toWeierstrassCurve ℚ) p b).range,
            g * x * g⁻¹ ∈ TauCeti.GL2Borel (ZMod p))
    (ℓ : ℕ) [hℓ : Fact ℓ.Prime] (hℓ61 : 61 < ℓ) (hℓ_borel : B_borel < ℓ)
    (hℓ_discr : E.discr.natAbs < ℓ)
    (b : Module.Basis (Fin 2) (ZMod ℓ)
      (AddSubgroup.torsionBy ((E.toWeierstrassCurve ℚ) ⁄ (AlgebraicClosure ℚ)).toAffine.Point (ℓ : ℤ)))
    (g : GL (Fin 2) (ZMod ℓ))
    (hg : ∀ σ : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ,
      g * galRepGL (E.toWeierstrassCurve ℚ) ℓ b σ * g⁻¹ ∈ splitCartanNormalizer ℓ) :
    ∃ K : IntermediateField ℚ (AlgebraicClosure ℚ),
      FiniteDimensional ℚ K ∧ Module.finrank ℚ K = 2 ∧
      IsUnramifiedOutside K (insert 2 E.discr.natAbs.primeFactors) ∧
      (∀ σ ∈ K.fixingSubgroup,
        g * galRepGL (E.toWeierstrassCurve ℚ) ℓ b σ * g⁻¹ ∈ splitCartan ℓ) := by
  let W := E.toWeierstrassCurve ℚ
  have : W.IsElliptic := E.isElliptic_of_charZero
  have hord_ℓ := good_prime_ordinary_of_le_splitCartanNormalizer E ℓ (by omega)
    (hasGoodReductionAt_of_discr_lt E hℓ.out hℓ_discr) b ⟨g, by rintro _ ⟨σ, rfl⟩; exact hg σ⟩
  have hnot_sub : ∃ σ₀ : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ,
      g * galRepGL W ℓ b σ₀ * g⁻¹ ∉ splitCartan ℓ := by
    by_contra hall; push Not at hall
    exact hB_borel ℓ hℓ_borel b ⟨g, by rintro _ ⟨σ, rfl⟩; exact TauCeti.GL2Borel.mem_iff.mpr (mem_splitCartan_iff.mp (hall σ)).2⟩
  have hinert : ∀ (ι : AlgebraicClosure ℚ →ₐ[ℚ] AlgebraicClosure ℚ_[ℓ])
      (σ : Field.absoluteGaloisGroup ℚ_[ℓ]), σ ∈ TauCeti.inertiaSubgroup ℚ_[ℓ] →
      g * localGalRepGL W ℓ b ι σ * g⁻¹ ∈ splitCartan ℓ := fun ι ↦
    ordinary_inertia_mem_index_two_subgroup W b (by omega) ι hord_ℓ
      (fun _ h1 h2 ↦ trace_eq_zero_of_mem_splitCartanNormalizer_notMem h1 h2) g (fun σ _ ↦ hg _)
  obtain ⟨K, hK_fin, _, _, hK_dim, _, hK_fix, hK_unr⟩ :=
    exists_quadratic_field_of_cartanNormalizer E b (splitCartan_le_normalizer ℓ)
      (fun _ _ h1 h2 h3 h4 ↦ mul_mem_splitCartan_of_notMem h1 h2 h3 h4) g hg hnot_sub hinert
  exact ⟨K, hK_fin, hK_dim, hK_unr, fun σ hσ ↦ (hK_fix σ).mp hσ⟩

private lemma nonSplitCartan_field_of_prime
    (ℓ : ℕ) [hℓ : Fact ℓ.Prime] (hℓ61 : 61 < ℓ) (hℓ_discr : E.discr.natAbs < ℓ)
    (b : Module.Basis (Fin 2) (ZMod ℓ)
      (AddSubgroup.torsionBy ((E.toWeierstrassCurve ℚ) ⁄ (AlgebraicClosure ℚ)).toAffine.Point (ℓ : ℤ)))
    (d : ZMod ℓ) (hd : ¬ IsSquare d) (g : GL (Fin 2) (ZMod ℓ))
    (hg : ∀ σ : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ,
      g * galRepGL (E.toWeierstrassCurve ℚ) ℓ b σ * g⁻¹ ∈ nonSplitCartanNormalizer ℓ d hd) :
    ∃ K : IntermediateField ℚ (AlgebraicClosure ℚ),
      FiniteDimensional ℚ K ∧ Module.finrank ℚ K = 2 ∧ IsGalois ℚ K ∧
      K ≤ divisionField (E.toWeierstrassCurve ℚ) ℓ ∧
      IsUnramifiedOutside K (insert 2 E.discr.natAbs.primeFactors) ∧
      (∀ σ : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ,
        σ ∈ K.fixingSubgroup ↔
          g * galRepGL (E.toWeierstrassCurve ℚ) ℓ b σ * g⁻¹ ∈ nonSplitCartan ℓ d hd) := by
  let W := E.toWeierstrassCurve ℚ
  have : W.IsElliptic := E.isElliptic_of_charZero
  have hss_ℓ := good_prime_supersingular_of_le_nonSplitCartanNormalizer E ℓ (by omega)
    (hasGoodReductionAt_of_discr_lt E hℓ.out hℓ_discr) d hd b ⟨g, by rintro _ ⟨σ, rfl⟩; exact hg σ⟩
  have hnot_sub : ∃ σ₀ : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ,
      g * galRepGL W ℓ b σ₀ * g⁻¹ ∉ nonSplitCartan ℓ d hd := by
    by_contra hall; push Not at hall
    exact not_range_le_nonSplitCartan_of_complexConj W b (by omega) d hd g hall
  have hinert : ∀ (ι : AlgebraicClosure ℚ →ₐ[ℚ] AlgebraicClosure ℚ_[ℓ])
      (σ : Field.absoluteGaloisGroup ℚ_[ℓ]), σ ∈ TauCeti.inertiaSubgroup ℚ_[ℓ] →
      g * localGalRepGL W ℓ b ι σ * g⁻¹ ∈ nonSplitCartan ℓ d hd := fun ι ↦
    supersingular_inertia_mem_nonSplitCartan W b (by omega) d hd ι hss_ℓ g (fun σ _ ↦ hg _)
  obtain ⟨K, hK_fin, _, hK_gal, hK_dim, hK_le, hK_fix, hK_unr⟩ :=
    exists_quadratic_field_of_cartanNormalizer E b (nonSplitCartan_le_normalizer ℓ d hd)
      (fun _ _ h1 h2 h3 h4 ↦ mul_mem_nonSplitCartan_of_notMem h1 h2 h3 h4) g hg hnot_sub hinert
  exact ⟨K, hK_fin, hK_dim, hK_gal, hK_le, hK_unr, hK_fix⟩

end BranchFieldHelpers

section BranchPredicates

variable (W : WeierstrassCurve ℚ)

private lemma splitCartan_subgroup_of_stabilizer
    (ℓ : ℕ) [hℓ : Fact ℓ.Prime] (K : IntermediateField ℚ (AlgebraicClosure ℚ))
    (b : Module.Basis (Fin 2) (ZMod ℓ)
      (AddSubgroup.torsionBy (W ⁄ (AlgebraicClosure ℚ)).toAffine.Point (ℓ : ℤ)))
    (g : GL (Fin 2) (ZMod ℓ))
    (hsp_stab : ∀ σ ∈ K.fixingSubgroup, g * galRepGL W ℓ b σ * g⁻¹ ∈ splitCartan ℓ) :
    ∃ Φ : AddSubgroup (W ⁄ (AlgebraicClosure ℚ)).toAffine.Point,
      Nat.card Φ = ℓ ∧
      ∀ (σ : AlgebraicClosure ℚ ≃ₐ[K] AlgebraicClosure ℚ)
        (P : (W ⁄ (AlgebraicClosure ℚ)).toAffine.Point),
        P ∈ Φ → Affine.Point.map σ.toAlgHom P ∈ Φ := by
  let Ω := AlgebraicClosure ℚ
  let v : Fin 2 → ZMod ℓ := (g⁻¹).val *ᵥ ![1, 0]
  let P : AddSubgroup.torsionBy (W ⁄ Ω).toAffine.Point (ℓ : ℤ) := b.equivFun.symm v
  refine ⟨AddSubgroup.zmultiples P.1, ?_, fun σ Q hQ ↦ ?_⟩
  · have hv_ne0 : v ≠ 0 := fun h0 ↦ by
      have hmul0 := congrArg (g.val *ᵥ ·) h0
      simp [v, Matrix.mulVec_mulVec] at hmul0
    have hP_ne0 : P.1 ≠ 0 := fun h0 ↦ hv_ne0 <| by
      have h2 := congrArg b.equivFun (Subtype.ext h0 : P = 0)
      rwa [b.equivFun.apply_symm_apply, map_zero] at h2
    have hord : addOrderOf P.1 = ℓ := by
      have hdvd := addOrderOf_dvd_of_nsmul_eq_zero (by rw [← natCast_zsmul]; exact P.2 : ℓ • P.1 = 0)
      rcases hℓ.out.eq_one_or_self_of_dvd _ hdvd with h1 | hself
      · exact absurd (by rw [← one_nsmul P.1, ← h1]; exact addOrderOf_nsmul_eq_zero P.1) hP_ne0
      · exact hself
    rw [Nat.card_zmultiples, hord]
  · obtain ⟨k, rfl⟩ := AddSubgroup.mem_zmultiples_iff.mp hQ
    let σℚ : Ω ≃ₐ[ℚ] Ω := σ.restrictScalars ℚ
    have hsp := mem_splitCartan_iff.mp (hsp_stab σℚ
      ((IntermediateField.mem_fixingSubgroup_iff K σℚ).mpr fun x hx ↦ σ.commutes ⟨x, hx⟩))
    let A := galRepGL W ℓ b σℚ
    let lam : ZMod ℓ := (g * A * g⁻¹).val 0 0
    have hM_eig : (g * A * g⁻¹).val *ᵥ ![1, 0] = lam • ![1, 0] := by
      ext r; fin_cases r
      · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, lam]
      · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
        simpa [A, ← Units.val_mul] using hsp.2
    have hA_eig : A.val *ᵥ v = lam • v := by
      have h1 := congrArg (g⁻¹.val *ᵥ ·) hM_eig
      rw [Matrix.mulVec_mulVec, ← Units.val_mul, show g⁻¹ * (g * A * g⁻¹) = A * g⁻¹ by group,
        Units.val_mul, ← Matrix.mulVec_mulVec, Matrix.mulVec_smul] at h1
      exact h1
    have hP_map : Affine.Point.map σ.toAlgHom P.1 = (lam.val : ℤ) • P.1 := by
      have hmap_eq : Affine.Point.map σ.toAlgHom P.1 = (torsionLinearEquivOfAlgEquiv W ℓ σℚ P).1 := by
        rw [coe_torsionLinearEquivOfAlgEquiv_apply]; cases P.1 <;> rfl
      have htor_eq : torsionLinearEquivOfAlgEquiv W ℓ σℚ P = lam • P := b.repr.injective <| Finsupp.ext fun i ↦ by
        have hm := (congrFun (LinearMap.toMatrix_mulVec_repr b b
          (torsionLinearEquivOfAlgEquiv W ℓ σℚ).toLinearMap P) i).symm
        have hv_P : ⇑(b.repr P) = v := b.equivFun.apply_symm_apply v
        change (b.repr ((torsionLinearEquivOfAlgEquiv W ℓ σℚ).toLinearMap P)) i = (b.repr (lam • P)) i
        rw [hm, hv_P, ← coe_galRepGL W ℓ b σℚ, hA_eig, map_smul]; simp [hv_P]
      have hns : (lam.val : ℤ) • P.1 = (lam • P).1 := by
        rw [natCast_zsmul, ← AddSubgroupClass.coe_nsmul]
        exact congrArg Subtype.val ((Nat.cast_smul_eq_nsmul (ZMod ℓ) lam.val P).symm.trans (by rw [ZMod.natCast_zmod_val]))
      rw [hmap_eq, htor_eq, hns]
    rw [map_zsmul, hP_map, ← mul_zsmul]
    exact AddSubgroup.mem_zmultiples_iff.mpr ⟨k * (lam.val : ℤ), rfl⟩

private def HasSplitCartanAt (B₀ ℓ : ℕ) : Prop :=
  ℓ.Prime ∧ B₀ < ℓ ∧ ∀ [Fact ℓ.Prime],
    ∃ (b : Module.Basis (Fin 2) (ZMod ℓ)
        (AddSubgroup.torsionBy (W ⁄ (AlgebraicClosure ℚ)).toAffine.Point (ℓ : ℤ)))
      (g : GL (Fin 2) (ZMod ℓ)),
      ∀ σ : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ,
        g * galRepGL W ℓ b σ * g⁻¹ ∈ splitCartanNormalizer ℓ

private def HasNonSplitCartanAt (B₀ ℓ : ℕ) : Prop :=
  ℓ.Prime ∧ B₀ < ℓ ∧ ∀ [Fact ℓ.Prime],
    ∃ (b : Module.Basis (Fin 2) (ZMod ℓ)
        (AddSubgroup.torsionBy (W ⁄ (AlgebraicClosure ℚ)).toAffine.Point (ℓ : ℤ)))
      (d : ZMod ℓ) (hd : ¬ IsSquare d) (g : GL (Fin 2) (ZMod ℓ)),
      ∀ σ : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ,
        g * galRepGL W ℓ b σ * g⁻¹ ∈ nonSplitCartanNormalizer ℓ d hd

private def HasSplitStabilizer (K : IntermediateField ℚ (AlgebraicClosure ℚ)) (ℓ : ℕ) : Prop :=
  ℓ.Prime ∧ ℓ ≠ 2 ∧ ∀ [Fact ℓ.Prime],
    ∃ (b : Module.Basis (Fin 2) (ZMod ℓ)
        (AddSubgroup.torsionBy (W ⁄ (AlgebraicClosure ℚ)).toAffine.Point (ℓ : ℤ)))
      (g : GL (Fin 2) (ZMod ℓ)),
      ∀ σ ∈ K.fixingSubgroup, g * galRepGL W ℓ b σ * g⁻¹ ∈ splitCartan ℓ

private def HasNonSplitWitness (K : IntermediateField ℚ (AlgebraicClosure ℚ)) (ℓ : ℕ) : Prop :=
  ℓ.Prime ∧ IsGalois ℚ K ∧ ∀ [Fact ℓ.Prime],
    ∃ (b : Module.Basis (Fin 2) (ZMod ℓ)
        (AddSubgroup.torsionBy (W ⁄ (AlgebraicClosure ℚ)).toAffine.Point (ℓ : ℤ)))
      (d : ZMod ℓ) (hd : ¬ IsSquare d) (g : GL (Fin 2) (ZMod ℓ)),
      K ≤ divisionField W ℓ ∧
      (∀ σ : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ,
        g * galRepGL W ℓ b σ * g⁻¹ ∈ nonSplitCartanNormalizer ℓ d hd) ∧
      (∀ σ : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ,
        σ ∈ K.fixingSubgroup ↔
          g * galRepGL W ℓ b σ * g⁻¹ ∈ nonSplitCartan ℓ d hd)

end BranchPredicates

end BranchHelpers

/-! ### Main Integral `j`-Invariant Serre Surjectivity Theorem -/

section MainTheorem

private lemma exists_infinite_fiber_of_finite {α β : Type*} (S : Set α) (hS : S.Infinite)
    (Q : Set β) [Finite Q] (f : S → Q) :
    ∃ q : Q, {x : α | ∃ h : x ∈ S, (f ⟨x, h⟩).1 = q.1}.Infinite := by
  have hex : ∃ q : Q, {x : S | f x = q}.Infinite := by
    by_contra hnot; push Not at hnot
    have huniv : (Set.univ : Set S) = ⋃ q : Q, {x : S | f x = q} := by
      ext x; simp
    have hfin : Finite S := Set.finite_coe_iff.mpr (Set.finite_univ_iff.mp (huniv ▸ Set.finite_iUnion hnot))
    exact hS (Set.toFinite S)
  obtain ⟨q, hfib⟩ := hex
  have hsub : Subtype.val '' {x : S | f x = q} ⊆ {x : α | ∃ h : x ∈ S, (f ⟨x, h⟩).1 = q.1} :=
    fun x ⟨y, hy, hyx⟩ ↦ ⟨hyx ▸ y.2, by subst hyx; exact congrArg Subtype.val hy⟩
  exact ⟨q, (hfib.image Subtype.val_injective.injOn).mono hsub⟩

/-- **Serre's mod-`ℓ` surjectivity for integral `j`-invariant**:
if `j(E) ∈ ℤ` and `E` is non-CM, then `galRepGL E ℓ b` is surjective onto `GL₂(𝔽_ℓ)` for all
sufficiently large primes `ℓ`. -/
theorem serre_integral_j_surjective (E : EllipticModelℤ)
    (hj : (E.toWeierstrassCurve ℚ).j.den = 1) (hncm : E.IsNonCM) :
    ∃ B : ℕ, ∀ (ℓ : ℕ) [Fact ℓ.Prime], B < ℓ →
      ∀ (b : Module.Basis (Fin 2) (ZMod ℓ)
        (AddSubgroup.torsionBy ((E.toWeierstrassCurve ℚ) ⁄ (AlgebraicClosure ℚ)).toAffine.Point (ℓ : ℤ))),
        (galRepGL (E.toWeierstrassCurve ℚ) ℓ b).range = ⊤ := by
  let W := E.toWeierstrassCurve ℚ
  have : W.IsElliptic := E.isElliptic_of_charZero
  let Ω := AlgebraicClosure ℚ
  have hncm_W : ¬ W.HasGeometricCM := hncm
  obtain ⟨B_borel, hB_borel⟩ := borel_bound_of_ellipticModel E
  let B₀ : ℕ := max 61 (max B_borel E.discr.natAbs)
  let S_bad : Finset ℕ := insert 2 E.discr.natAbs.primeFactors
  have hgood_out : ∀ p : ℕ, p.Prime → p ∉ S_bad → E.HasGoodReductionAt p := fun p hp hp_not ↦
    ⟨hp, fun hdvd ↦ hp_not (Finset.mem_insert_of_mem (Nat.mem_primeFactors.mpr
      ⟨hp, Int.natCast_dvd.mp hdvd, Int.natAbs_ne_zero.mpr E.discr_ne_zero'⟩))⟩
  by_contra hnot; push Not at hnot
  have hex_ge : ∀ B : ℕ, ∃ ℓ > B, HasSplitCartanAt W B₀ ℓ ∨ HasNonSplitCartanAt W B₀ ℓ := fun B ↦ by
    obtain ⟨ℓ, hℓ_fact, hℓ_gt, b, hrange⟩ := hnot (max B B₀)
    have hℓ_gtB₀ : B₀ < ℓ := lt_of_le_of_lt (le_max_right _ _) hℓ_gt
    have hgood_ℓ := hasGoodReductionAt_of_discr_lt E hℓ_fact.out (by omega)
    obtain ⟨d, hd⟩ := exists_not_isSquare_zmod (p := ℓ) (by omega)
    rcases dickson_classification (p := ℓ) (by omega) d hd (galRepGL W ℓ b).range with
      hSL | hBorel | hSC | hNSC | h60
    · exact absurd (range_galRepGL_eq_top_of_sl2_le W ℓ b hSL) hrange
    · exact absurd hBorel (hB_borel ℓ (by omega) b)
    · obtain ⟨g, hg⟩ := hSC
      exact ⟨ℓ, by omega, Or.inl ⟨hℓ_fact.out, hℓ_gtB₀, @fun _ ↦ ⟨b, g, fun σ ↦ hg _ ⟨σ, rfl⟩⟩⟩⟩
    · obtain ⟨g, hg⟩ := hNSC
      exact ⟨ℓ, by omega, Or.inr ⟨hℓ_fact.out, hℓ_gtB₀, @fun _ ↦ ⟨b, d, hd, g, fun σ ↦ hg _ ⟨σ, rfl⟩⟩⟩⟩
    · exact absurd h60 (not_card_proj_le_60_of_good E ℓ (by omega) hgood_ℓ b)
  let S_split : Set ℕ := { ℓ | HasSplitCartanAt W B₀ ℓ }
  let S_nsplit : Set ℕ := { ℓ | HasNonSplitCartanAt W B₀ ℓ }
  have hUnion_inf : (S_split ∪ S_nsplit).Infinite := Set.infinite_iff_exists_gt.mpr fun B ↦
    (hex_ge B).elim fun ℓ ⟨hℓB, hcase⟩ ↦ ⟨ℓ, hcase, hℓB⟩
  let Q_unram := UnramifiedQuadraticFields S_bad
  have : Finite Q_unram := Set.finite_coe_iff.mpr
    (finite_quadratic_subfields_unramified_outside S_bad (Finset.mem_insert_self 2 _))
  rcases Set.infinite_union.mp hUnion_inf with hSplit_inf | hNSplit_inf
  · -- Split Cartan branch
    have hsplit_data : ∀ ℓ ∈ S_split, ∃ K ∈ Q_unram, HasSplitStabilizer W K ℓ := by
      rintro ℓ ⟨hℓ, hℓ_B₀, hbg⟩
      have : Fact ℓ.Prime := ⟨hℓ⟩
      obtain ⟨b, g, hg⟩ := hbg
      obtain ⟨K, hK_fin, hK_dim, hK_unr, hK_stab⟩ :=
        splitCartan_field_of_prime E B_borel hB_borel ℓ (by omega) (by omega) (by omega) b g hg
      exact ⟨K, ⟨hK_fin, hK_dim, hK_unr⟩, hℓ, by omega, @fun _ ↦ ⟨b, g, hK_stab⟩⟩
    choose K_sp hK_sp_mem hsp_wit using fun ℓ : S_split ↦ hsplit_data ℓ.1 ℓ.2
    obtain ⟨⟨K, hK_fin, hK_dim, _⟩, hSK_inf⟩ :=
      exists_infinite_fiber_of_finite S_split hSplit_inf Q_unram fun ℓ ↦ ⟨K_sp ℓ, hK_sp_mem ℓ⟩
    let step : ℕ → ℕ := Nat.rec hSK_inf.nonempty.some fun _ prev ↦ (hSK_inf.exists_gt prev).choose
    have hstep_mem : ∀ i, step i ∈ {ℓ : ℕ | ∃ h : ℓ ∈ S_split, K_sp ⟨ℓ, h⟩ = K} := fun i ↦ by
      induction i with
      | zero => exact hSK_inf.nonempty.some_mem
      | succ n _ => exact (hSK_inf.exists_gt (step n)).choose_spec.1
    have hstep_strict : StrictMono step :=
      strictMono_nat_of_lt_succ fun i ↦ (hSK_inf.exists_gt (step i)).choose_spec.2
    have hstep_prime : ∀ i, (step i).Prime := fun i ↦ (hstep_mem i).choose.1
    have hstep_odd : ∀ i, step i ≠ 2 := fun i ↦ (hsp_wit ⟨step i, (hstep_mem i).choose⟩).2.1
    have hex_Φ : ∀ i, ∃ Φ : AddSubgroup (W ⁄ Ω).toAffine.Point,
        Nat.card Φ = step i ∧
        ∀ (σ : Ω ≃ₐ[K] Ω) (P : (W ⁄ Ω).toAffine.Point),
          P ∈ Φ → Affine.Point.map σ.toAlgHom P ∈ Φ := fun i ↦ by
      obtain ⟨hmem, hK_eq⟩ := hstep_mem i
      obtain ⟨b, g, hstab⟩ := @(hsp_wit ⟨step i, hmem⟩).2.2 ⟨hstep_prime i⟩
      exact @splitCartan_subgroup_of_stabilizer W (step i) ⟨hstep_prime i⟩ K b g (hK_eq ▸ hstab)
    choose Φ_fun hΦ_card hΦ_stab using hex_Φ
    have : ∀ i, Finite (Φ_fun i) := fun i ↦
      Nat.finite_of_card_ne_zero (by rw [hΦ_card i]; exact (hstep_prime i).ne_zero)
    exact not_infinite_distinct_prime_isogenies_of_integral_j W hj hncm_W K
      step hstep_strict hstep_prime hstep_odd Φ_fun hΦ_card hΦ_stab
  · -- Non-split Cartan branch
    have hns_data : ∀ ℓ ∈ S_nsplit, ∃ K ∈ Q_unram, HasNonSplitWitness W K ℓ := by
      rintro ℓ ⟨hℓ, hℓ_B₀, hbg⟩
      have : Fact ℓ.Prime := ⟨hℓ⟩
      obtain ⟨b, d, hd, g, hg⟩ := hbg
      obtain ⟨K, hK_fin, hK_dim, hK_gal, hK_le, hK_unr, hK_fix⟩ :=
        nonSplitCartan_field_of_prime E ℓ (by omega) (by omega) b d hd g hg
      exact ⟨K, ⟨hK_fin, hK_dim, hK_unr⟩, hℓ, hK_gal, @fun _ ↦ ⟨b, d, hd, g, hK_le, hg, hK_fix⟩⟩
    choose K_ns hK_ns_mem hns_wit using fun ℓ : S_nsplit ↦ hns_data ℓ.1 ℓ.2
    obtain ⟨⟨K, hK_fin, hK_dim, hK_unr⟩, hTK_inf⟩ :=
      exists_infinite_fiber_of_finite S_nsplit hNSplit_inf Q_unram fun ℓ ↦ ⟨K_ns ℓ, hK_ns_mem ℓ⟩
    have : FiniteDimensional ℚ K := hK_fin
    have : NumberField K := ⟨⟩
    obtain ⟨d, δ, hd0, hd_sf, hδ_K, hδ2, hK_adj⟩ := exists_sq_eq_squarefree_int_of_finrank_two K hK_dim
    have hK_gal : IsGalois ℚ K := by
      obtain ⟨ℓ₀, hℓ₀⟩ := hTK_inf.nonempty
      have hw := (hns_wit ⟨ℓ₀, hℓ₀.1⟩).2.1
      have hK_eq : K_ns ⟨ℓ₀, hℓ₀.1⟩ = K := hℓ₀.2
      rwa [hK_eq] at hw
    have hd_ndvd : ∀ p : ℕ, p.Prime → p ∉ S_bad → ¬ (p : ℤ) ∣ d := fun p hp hp_not hdvd ↦ by
      have : Fact p.Prime := ⟨hp⟩
      let ι : AlgebraicClosure ℚ →ₐ[ℚ] AlgebraicClosure ℚ_[p] := IsAlgClosed.lift
      exact not_dvd_of_quadratic_unramified_at (p := p) (fun h ↦ hp_not (h ▸ Finset.mem_insert_self 2 _))
        hd0 hd_sf (Int.natCast_dvd.mp hdvd) hδ2 ι
        (fun σ hσ ↦ hK_unr p hp_not ι σ hσ δ hδ_K)
    refine not_forall_inert_trace_zero E hj hncm K hK_dim S_bad hgood_out hK_unr ?_
    intro v hv_bad ⟨τ, hτ_ne, hv_K⟩
    let p := Ideal.absNorm v.asIdeal
    have hp_pr : p.Prime := by
      rw [show p = Rat.HeightOneSpectrum.natGenerator v from Rat.HeightOneSpectrum.absNorm_asIdeal v]
      exact Rat.HeightOneSpectrum.prime_natGenerator v
    have : Fact p.Prime := ⟨hp_pr⟩
    change p ∉ S_bad at hv_bad
    have hp2 : p ≠ 2 := fun h ↦ hv_bad (h ▸ Finset.mem_insert_self 2 _)
    have hp_ndvd_d : ¬ (p : ℤ) ∣ d := hd_ndvd p hp_pr hv_bad
    obtain ⟨Q_K, hQ_K⟩ := NumberField.Chebotarev.exists_isArithFrobAt_of_mem_frobeniusPrimeSet_mk hv_K
    have : Q_K.1.IsPrime := Q_K.2.1
    have : Q_K.1.LiesOver v.asIdeal := Q_K.2.2
    have : Q_K.1.LiesOver (Ideal.span {(p : ℤ)}) := Rat.HeightOneSpectrum.liesOver_span_absNorm v Q_K.1
    have hQ_K_int : IsArithFrobAt ℤ τ Q_K.1 := (Ideal.isArithFrobAt_ringOfIntegers_rat_iff τ Q_K.1).mp hQ_K
    let x_K : K := ⟨δ, hδ_K⟩
    have hτ_xK : τ x_K ≠ x_K := fun heq ↦ hτ_ne <| by
      have h_adj : IntermediateField.adjoin ℚ {δ} ≤
          (IntermediateField.fixedField (Subgroup.zpowers τ)).map K.val :=
        IntermediateField.adjoin_le_iff.mpr fun _ hx ↦ by
          rw [Set.mem_singleton_iff.mp hx]
          exact ⟨x_K, (IntermediateField.mem_fixedField_zpowers_iff τ x_K).mpr heq, rfl⟩
      ext y
      let yΩ : Ω := y.1
      have hyΩ : yΩ ∈ K := y.2
      rw [hK_adj] at hyΩ
      obtain ⟨z, hz, hy⟩ := h_adj hyΩ
      have hyz : z = y := Subtype.ext hy
      rw [← hyz]
      exact congrArg Subtype.val ((IntermediateField.mem_fixedField_zpowers_iff τ z).mp hz)
    have hleg : legendreSym p d ≠ 1 := fun h1 ↦
      hτ_xK ((NumberField.isArithFrobAt_apply_sqrt_eq_self_iff hp2 hp_ndvd_d
        (Subtype.ext hδ2 : x_K ^ 2 = algebraMap ℤ K d) Q_K.1 hQ_K_int).mpr h1)
    by_contra htr_ne0
    obtain ⟨ℓ, ⟨hℓ_ns, hK_eq⟩, hℓ_gt⟩ := hTK_inf.exists_gt (max p (E.frobeniusTrace p).natAbs)
    have hℓ_pr : ℓ.Prime := hℓ_ns.1
    have : Fact ℓ.Prime := ⟨hℓ_pr⟩
    have hpℓ : ¬ p ∣ ℓ := fun hdvd ↦
      Nat.ne_of_lt (lt_of_le_of_lt (le_max_left _ _) hℓ_gt)
        ((Nat.prime_dvd_prime_iff_eq hp_pr hℓ_pr).mp hdvd)
    obtain ⟨b, d_ns, hd_ns, g_ns, hK_le_L0, hN_ns, hfix_ns⟩ := (hns_wit ⟨ℓ, hℓ_ns⟩).2.2
    have hK_eq' : K_ns ⟨ℓ, hℓ_ns⟩ = K := hK_eq
    rw [hK_eq'] at hK_le_L0 hfix_ns
    let L := divisionField W ℓ
    have : FiniteDimensional ℚ L := finiteDimensional_divisionField W ℓ
    have : NumberField L := ⟨⟩
    have : IsGalois ℚ L := isGalois_divisionField W ℓ
    have hv_max : v.asIdeal.IsMaximal := v.isMaximal
    have hker : RingHom.ker (algebraMap (𝓞 ℚ) (𝓞 L)) ≤ v.asIdeal := fun x hx ↦
      (FaithfulSMul.algebraMap_injective (𝓞 ℚ) (𝓞 L) (hx.trans (map_zero _).symm)) ▸ v.asIdeal.zero_mem
    obtain ⟨Q_L, hQ_L_max, hQ_L_under⟩ := Ideal.exists_ideal_over_maximal_of_isIntegral (S := 𝓞 L) v.asIdeal hker
    have : Q_L.IsPrime := hQ_L_max.isPrime
    have : Q_L.LiesOver v.asIdeal := ⟨hQ_L_under.symm⟩
    have hQ_L_ne_bot : Q_L ≠ ⊥ := Ideal.ne_bot_of_liesOver_of_ne_bot v.ne_bot Q_L
    have : Q_L.LiesOver (Ideal.span {(p : ℤ)}) := Rat.HeightOneSpectrum.liesOver_span_absNorm v Q_L
    obtain ⟨σ_L, hσ_L⟩ := NumberField.exists_isArithFrobAt ℚ Q_L hQ_L_ne_bot
    have hσ_L_int : IsArithFrobAt ℤ σ_L Q_L := (Ideal.isArithFrobAt_ringOfIntegers_rat_iff σ_L Q_L).mp hσ_L
    let x_L : L := ⟨δ, hK_le_L0 hδ_K⟩
    have hσL_xL : σ_L x_L ≠ x_L := fun h1 ↦
      hleg ((NumberField.isArithFrobAt_apply_sqrt_eq_self_iff hp2 hp_ndvd_d
        (Subtype.ext hδ2 : x_L ^ 2 = algebraMap ℤ L d) Q_L hσ_L_int).mp h1)
    obtain ⟨σ, hσ_res⟩ := lift_algEquiv_of_divisionField W ℓ σ_L
    have hσ_not_K : σ ∉ K.fixingSubgroup := fun hmem ↦ hσL_xL <| Subtype.ext <| by
      have hcomm := AlgEquiv.restrictNormal_commutes σ L x_L
      change (algebraMap L Ω) (restrictToDivisionField W ℓ σ x_L) = σ ((algebraMap L Ω) x_L) at hcomm
      rw [hσ_res] at hcomm
      exact hcomm.trans ((IntermediateField.mem_fixingSubgroup_iff _ _).mp hmem δ hδ_K)
    have htr0_conj : Matrix.trace ((g_ns * galRepGL W ℓ b σ * g_ns⁻¹ : GL (Fin 2) (ZMod ℓ)) :
        Matrix (Fin 2) (Fin 2) (ZMod ℓ)) = 0 :=
      trace_eq_zero_of_mem_nonSplitCartanNormalizer_notMem (hN_ns σ) ((hfix_ns σ).not.mp hσ_not_K)
    have htr0_gal : (galRepGL W ℓ b σ).val.trace = 0 := by
      rw [Units.val_mul, Units.val_mul, Matrix.trace_mul_comm, ← Matrix.mul_assoc,
        ← Units.val_mul, inv_mul_cancel, Units.val_one, Matrix.one_mul] at htr0_conj
      exact htr0_conj
    let Q_L_spec : HeightOneSpectrum (𝓞 L) := ⟨Q_L, ‹Q_L.IsPrime›, hQ_L_ne_bot⟩
    have : Q_L_spec.asIdeal.LiesOver v.asIdeal := ⟨hQ_L_under.symm⟩
    have hfc := frobenius_charpoly_trace_det E ℓ b Q_L_spec hσ_L (hgood_out p hp_pr hv_bad) hpℓ
    have htr_zmod : (E.frobeniusTrace p : ZMod ℓ) = 0 := by
      have heq := galRepGL_eq_divisionFieldRepGL_comp W ℓ b σ
      rw [hσ_res] at heq; rw [← hfc.2, ← heq]; exact htr0_gal
    have hdvd_nat : ℓ ∣ (E.frobeniusTrace p).natAbs :=
      Int.natCast_dvd.mp ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp htr_zmod)
    exact not_le_of_gt (lt_of_le_of_lt (le_max_right _ _) hℓ_gt)
      (Nat.le_of_dvd (Int.natAbs_pos.mpr htr_ne0) hdvd_nat)

end MainTheorem

end Kummer.Serre
