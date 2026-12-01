/-
Copyright (c) 2026 Kummer Formalisation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Kummer.Serre.BorelAndNonIntegral
public import Kummer.Serre.Dickson
public import Kummer.Serre.IntegralJCase

import Mathlib.Data.ZMod.QuotientRing
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Basic
import TauCeti.AlgebraicGeometry.EllipticCurve.MinimalModel.PotentialGoodReduction
import TauCeti.NumberTheory.LocalField.Padic

/-!
# Serre's Mod-`ℓ` Surjectivity and Product Surjectivity on Primes

Combines `serre_integral_j_surjective` and `serre_nonIntegral_j_surjective` into
`Kummer.Serre.serre_mod_l_surjective`, generalizes local good-inertia triviality to arbitrary
coprime moduli `M`, proves compatibility of `galRepGL` with torsion quotienting `d ∣ M`, and
establishes `Kummer.Serre.exists_galRepGL_mul_eq_on_primes` via cyclotomic determinant adjustment
and Dickson–Goursat `SL₂` product surjectivity (`goursat_gl2_sl_kernel`).
-/

public section

noncomputable section

namespace Kummer.Serre

open WeierstrassCurve ValuativeRel IsLocalRing IsDedekindDomain TauCeti
open scoped Classical Pointwise NumberField MatrixGroups

/-! ### Full Mod-`ℓ` Surjectivity Theorem -/

/-- **Serre's mod-`ℓ` surjectivity theorem**: for any non-CM elliptic curve `E / ℚ`, the
mod-`ℓ` Galois representation `galRepGL (E.toWeierstrassCurve ℚ) ℓ b` is surjective onto
`GL₂(𝔽_ℓ)` for all sufficiently large primes `ℓ`. -/
theorem serre_mod_l_surjective (E : EllipticModelℤ) (hncm : E.IsNonCM) :
    ∃ B : ℕ, ∀ (ℓ : ℕ) [Fact ℓ.Prime], B < ℓ →
      ∀ (b : Module.Basis (Fin 2) (ZMod ℓ)
        (AddSubgroup.torsionBy ((E.toWeierstrassCurve ℚ) ⁄ (AlgebraicClosure ℚ)).toAffine.Point (ℓ : ℤ))),
        (galRepGL (E.toWeierstrassCurve ℚ) ℓ b).range = ⊤ := by
  by_cases hj : (E.toWeierstrassCurve ℚ).j.den = 1
  · exact serre_integral_j_surjective E hj hncm
  · exact serre_nonIntegral_j_surjective E hj

/-! ### General Modulus Good-Inertia Triviality and Torsion Reduction -/

/-- At a good prime `q ∤ M`, the inertia group `I_q` acts trivially on `E[M]`. -/
theorem localGalRepGL_eq_one_of_good_inertia_general (E : EllipticModelℤ)
    {q M : ℕ} [hq : Fact q.Prime] (hqM : ¬ q ∣ M)
    (hgood : E.HasGoodReductionAt q)
    (ι : AlgebraicClosure ℚ →ₐ[ℚ] AlgebraicClosure ℚ_[q])
    (b : Module.Basis (Fin 2) (ZMod M)
      (AddSubgroup.torsionBy ((E.toWeierstrassCurve ℚ) ⁄ (AlgebraicClosure ℚ)).toAffine.Point (M : ℤ)))
    (σ : Field.absoluteGaloisGroup ℚ_[q]) (hσ : σ ∈ TauCeti.inertiaSubgroup ℚ_[q]) :
    localGalRepGL (E.toWeierstrassCurve ℚ) M b ι σ = 1 :=
  localGalRepGL_eq_one_of_good_inertia_of_not_dvd E hqM hgood ι b σ hσ

/-- Reduction of `galRepGL W M b` modulo a divisor `d ∣ M` equals `galRepGL W d b_d` for an
explicit torsion basis `b_d` obtained by scaling `b` by `M / d`. -/
theorem exists_basis_div_eq_map_galRepGL (W : WeierstrassCurve ℚ) [W.IsElliptic]
    {M d : ℕ} [NeZero M] [NeZero d] (hd : d ∣ M)
    (b : Module.Basis (Fin 2) (ZMod M)
      (AddSubgroup.torsionBy (W ⁄ (AlgebraicClosure ℚ)).toAffine.Point (M : ℤ))) :
    ∃ b_d : Module.Basis (Fin 2) (ZMod d)
      (AddSubgroup.torsionBy (W ⁄ (AlgebraicClosure ℚ)).toAffine.Point (d : ℤ)),
      ∀ σ : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ,
        Matrix.GeneralLinearGroup.map (ZMod.castHom hd (ZMod d)) (galRepGL W M b σ) =
          galRepGL W d b_d σ := by
  let Wbar := W ⁄ (AlgebraicClosure ℚ)
  let k : ℕ := M / d
  have hdk : d * k = M := Nat.mul_div_cancel' hd
  have hk_pos : 0 < k := by
    by_contra hk0
    simp only [not_lt, Nat.le_zero] at hk0
    rw [hk0, mul_zero] at hdk
    exact NeZero.ne M hdk.symm
  let mulK : AddSubgroup.torsionBy Wbar.toAffine.Point (M : ℤ) →+
      AddSubgroup.torsionBy Wbar.toAffine.Point (d : ℤ) :=
    { toFun := fun P ↦ ⟨k • P.1, by
        change (d : ℤ) • (k • P.1) = 0
        rw [natCast_zsmul, ← mul_nsmul', hdk, ← natCast_zsmul]
        exact P.2⟩
      map_zero' := Subtype.ext (by change k • (0 : Wbar.toAffine.Point) = 0; exact nsmul_zero k)
      map_add' := fun P Q ↦ Subtype.ext (by
        change k • (P.1 + Q.1) = k • P.1 + k • Q.1
        exact smul_add k P.1 Q.1) }
  let v : Fin 2 → AddSubgroup.torsionBy Wbar.toAffine.Point (d : ℤ) := fun j ↦ mulK (b j)
  have hmulK_smul (c : ZMod M) (P : AddSubgroup.torsionBy Wbar.toAffine.Point (M : ℤ)) :
      mulK (c • P) = ZMod.castHom hd (ZMod d) c • mulK P := by
    rw [← ZMod.natCast_zmod_val c, Nat.cast_smul_eq_nsmul (ZMod M), map_nsmul,
      map_natCast, Nat.cast_smul_eq_nsmul (ZMod d)]
  have hli : LinearIndependent (ZMod d) v := by
    rw [Fintype.linearIndependent_iff]
    intro c hc j
    have hsum_pt : (∑ i : Fin 2, (((c i).val * k : ℕ) : ZMod M) • b i).1 = 0 := by
      have h0 : (∑ i : Fin 2, c i • v i).1 = 0 := congrArg Subtype.val hc
      rw [← h0, Fin.sum_univ_two, Fin.sum_univ_two]
      have hterm (i : Fin 2) : ((((c i).val * k : ℕ) : ZMod M) • b i).1 = (c i • v i).1 := by
        have h1 : (c i • v i).1 = ((c i).val • v i).1 := by
          rw [← Nat.cast_smul_eq_nsmul (ZMod d), ZMod.natCast_zmod_val]
        rw [Nat.cast_smul_eq_nsmul (ZMod M), AddSubgroupClass.coe_nsmul, h1, AddSubgroupClass.coe_nsmul]
        change ((c i).val * k) • (b i).1 = (c i).val • (k • (b i).1)
        rw [mul_nsmul']
      simp only [AddSubgroup.coe_add, hterm]
    have hcoeff0 : (((c j).val * k : ℕ) : ZMod M) = 0 :=
      (Fintype.linearIndependent_iff.mp b.linearIndependent) _ (Subtype.ext hsum_pt) j
    have hdvd_M : M ∣ (c j).val * k := (ZMod.natCast_eq_zero_iff _ M).mp hcoeff0
    rw [← hdk] at hdvd_M
    have hcz : ((c j).val : ZMod d) = 0 :=
      (ZMod.natCast_eq_zero_iff _ d).mpr ((Nat.mul_dvd_mul_iff_right hk_pos).mp hdvd_M)
    rwa [ZMod.natCast_zmod_val] at hcz
  have hsp : ⊤ ≤ Submodule.span (ZMod d) (Set.range v) := by
    let f : (Fin 2 → ZMod d) →ₗ[ZMod d] AddSubgroup.torsionBy Wbar.toAffine.Point (d : ℤ) :=
      Fintype.linearCombination (ZMod d) v
    have hinj : Function.Injective f := fun c₁ c₂ h ↦ sub_eq_zero.mp <| funext fun j ↦
      Fintype.linearIndependent_iff.mp hli (c₁ - c₂) (by
        change f (c₁ - c₂) = 0
        rw [map_sub, sub_eq_zero, h]) j
    obtain ⟨b_tmp⟩ := WeierstrassCurve.nonempty_basis_torsionBy Wbar d (by simp [NeZero.ne d])
    have hbij_comp : Function.Bijective (b_tmp.equivFun.toEquiv.toFun ∘ f) :=
      Finite.injective_iff_bijective.mp (b_tmp.equivFun.injective.comp hinj)
    intro Q _
    obtain ⟨c, hc⟩ := hbij_comp.2 (b_tmp.equivFun Q)
    rw [← b_tmp.equivFun.injective hc]
    change ∑ j : Fin 2, c j • v j ∈ Submodule.span (ZMod d) (Set.range v)
    exact Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
  let b_d := Module.Basis.mk hli hsp
  refine ⟨b_d, fun σ ↦ Units.ext <| Matrix.ext fun i j ↦ ?_⟩
  have hcomm_tor (P : AddSubgroup.torsionBy Wbar.toAffine.Point (M : ℤ)) :
      mulK (torsionLinearEquivOfAlgEquiv W M σ P) = torsionLinearEquivOfAlgEquiv W d σ (mulK P) := by
    apply Subtype.ext
    change k • (torsionLinearEquivOfAlgEquiv W M σ P).1 = Affine.Point.map σ.toAlgHom (k • P.1)
    rw [coe_torsionLinearEquivOfAlgEquiv_apply, map_nsmul]
  have h_tor_M : torsionLinearEquivOfAlgEquiv W M σ (b j) =
      ∑ r : Fin 2, (galRepGL W M b σ).val r j • b r := by
    conv_lhs => rw [← b.sum_repr (torsionLinearEquivOfAlgEquiv W M σ (b j))]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [coe_galRepGL, LinearMap.toMatrix_apply]; rfl
  have h_tor_d : torsionLinearEquivOfAlgEquiv W d σ (b_d j) =
      ∑ r : Fin 2, ZMod.castHom hd (ZMod d) ((galRepGL W M b σ).val r j) • b_d r := by
    have hbd (r : Fin 2) : b_d r = mulK (b r) := Module.Basis.mk_apply hli hsp r
    rw [hbd j, ← hcomm_tor, h_tor_M, map_sum]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [hmulK_smul, hbd r]
  have hrepr_i := congrArg (fun x ↦ b_d.repr x i) h_tor_d
  rw [map_sum] at hrepr_i
  have hL : b_d.repr (torsionLinearEquivOfAlgEquiv W d σ (b_d j)) i = (galRepGL W d b_d σ).val i j := by
    rw [coe_galRepGL, LinearMap.toMatrix_apply]; rfl
  have hR : ∑ r : Fin 2, b_d.repr (ZMod.castHom hd (ZMod d) ((galRepGL W M b σ).val r j) • b_d r) i =
      ZMod.castHom hd (ZMod d) ((galRepGL W M b σ).val i j) := by
    simp [map_smul, Module.Basis.repr_self, Finsupp.single_apply, Finset.sum_ite_eq',
      Finset.mem_univ]
  exact (hR.symm.trans hrepr_i.symm).trans hL

/-! ### Cyclotomic Determinant Adjustment and Goursat `SL₂` Surjectivity -/

private lemma gl_map_castHom_eq_one_of_dvd {M K R : ℕ} [NeZero M]
    (hKM : K ∣ M) (hRK : R ∣ K) (A : GL (Fin 2) (ZMod M))
    (hK : Matrix.GeneralLinearGroup.map (ZMod.castHom hKM (ZMod K)) A = 1) :
    Matrix.GeneralLinearGroup.map (ZMod.castHom (dvd_trans hRK hKM) (ZMod R)) A = 1 := by
  have hcomp : (ZMod.castHom hRK (ZMod R)).comp (ZMod.castHom hKM (ZMod K)) =
      ZMod.castHom (dvd_trans hRK hKM) (ZMod R) := by
    ext x; rw [← ZMod.natCast_zmod_val x]; simp
  have hmap : Matrix.GeneralLinearGroup.map
      ((ZMod.castHom hRK (ZMod R)).comp (ZMod.castHom hKM (ZMod K))) A =
      Matrix.GeneralLinearGroup.map (ZMod.castHom hRK (ZMod R))
        (Matrix.GeneralLinearGroup.map (ZMod.castHom hKM (ZMod K)) A) := by
    ext i j; rfl
  rw [← hcomp, hmap, hK, map_one]

section DetAdjust
variable (E : EllipticModelℤ) (B_E : ℕ) (hdiscr : E.discr.natAbs ≤ B_E)
  (M₀ : ℕ) (hM₀ : 1 ≤ M₀) (hlt_M₀ : ∀ p : ℕ, p.Prime → p ∣ M₀ → p ≤ B_E)
  (S : Finset ℕ) (hS : ∀ q ∈ S, q.Prime ∧ B_E < q)
  {M : ℕ} (hM_eq : M = M₀ * ∏ q ∈ S, q) [NeZero M]
  (b : Module.Basis (Fin 2) (ZMod M)
    (AddSubgroup.torsionBy ((E.toWeierstrassCurve ℚ) ⁄ (AlgebraicClosure ℚ)).toAffine.Point (M : ℤ)))
include B_E hdiscr hM₀ hlt_M₀ hS

private lemma exists_inertia_det_adjust_single_prime (q : ℕ) (hq : q ∈ S) (u_q : (ZMod q)ˣ) :
    ∃ σ : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ,
      Matrix.GeneralLinearGroup.map
          (ZMod.castHom (hM_eq ▸ dvd_mul_right M₀ _) (ZMod M₀))
          (galRepGL (E.toWeierstrassCurve ℚ) M b σ) = 1 ∧
      (∀ r (hr : r ∈ S), r ≠ q →
        Matrix.GeneralLinearGroup.map
            (ZMod.castHom (hM_eq ▸ dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem id hr) M₀) (ZMod r))
            (galRepGL (E.toWeierstrassCurve ℚ) M b σ) = 1) ∧
      (Matrix.GeneralLinearGroup.map
          (ZMod.castHom (hM_eq ▸ dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem id hq) M₀) (ZMod q))
          (galRepGL (E.toWeierstrassCurve ℚ) M b σ)).val.det = u_q.1 := by
  let W := E.toWeierstrassCurve ℚ
  have : W.IsElliptic := E.isElliptic_of_charZero
  have hq_pr : q.Prime := (hS q hq).1
  have hq_gt : B_E < q := (hS q hq).2
  have : Fact q.Prime := ⟨hq_pr⟩
  have hgood_q : E.HasGoodReductionAt q := ⟨hq_pr, fun hdvd ↦ by
    have hle := Nat.le_of_dvd (Int.natAbs_pos.mpr E.discr_ne_zero') (Int.natCast_dvd.mp hdvd)
    omega⟩
  let M_rest : ℕ := M₀ * ∏ r ∈ S.erase q, r
  have hM_split : M = q * M_rest := by
    rw [hM_eq, ← Finset.mul_prod_erase S (fun r ↦ r) hq]; ring
  have hM_rest_pos : 0 < M_rest :=
    mul_pos hM₀ (Finset.prod_pos fun r hr ↦ (hS r (Finset.mem_of_mem_erase hr)).1.pos)
  have : NeZero M_rest := ⟨hM_rest_pos.ne'⟩
  have hq_ndvd_rest : ¬ q ∣ M_rest := by
    intro hdvd
    rcases hq_pr.dvd_mul.mp hdvd with h_M₀ | h_er
    · have := hlt_M₀ q hq_pr h_M₀; omega
    · have hex : ∀ U : Finset ℕ, q ∣ ∏ r ∈ U, r → ∃ r ∈ U, q ∣ r := fun U ↦ by
        induction U using Finset.induction_on with
        | empty => intro h; simp at h; exact absurd h hq_pr.ne_one
        | @insert r T hrT ih =>
          rw [Finset.prod_insert hrT]
          intro h
          rcases hq_pr.dvd_mul.mp h with hqr | hqT
          · exact ⟨r, Finset.mem_insert_self r T, hqr⟩
          · obtain ⟨a, haT, hqa⟩ := ih hqT; exact ⟨a, Finset.mem_insert_of_mem haT, hqa⟩
      obtain ⟨r, hr, hqr⟩ := hex (S.erase q) h_er
      exact Finset.ne_of_mem_erase hr
        ((Nat.prime_dvd_prime_iff_eq hq_pr (hS r (Finset.mem_of_mem_erase hr)).1).mp hqr).symm
  have hdvd_rest : M_rest ∣ M := ⟨q, by rw [hM_split, mul_comm]⟩
  have hdvd_q : q ∣ M := hM_eq ▸ dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem id hq) M₀
  let ι : AlgebraicClosure ℚ →ₐ[ℚ] AlgebraicClosure ℚ_[q] := IsAlgClosed.lift
  obtain ⟨u_pad, hu_pad⟩ := lift_zmod_unit_padicInt u_q
  obtain ⟨τ, hτ_in, hτ_χ⟩ := surjective_localCyclotomicCharacter_on_inertia q u_pad
  obtain ⟨b_rest, hb_rest⟩ := exists_basis_div_eq_map_galRepGL W hdvd_rest b
  have htriv : Matrix.GeneralLinearGroup.map (ZMod.castHom hdvd_rest (ZMod M_rest))
      (galRepGL W M b (restrictAlgEquivFromLocal ι τ)) = 1 := by
    rw [hb_rest, ← localGalRepGL_apply]
    exact localGalRepGL_eq_one_of_good_inertia_general E hq_ndvd_rest hgood_q ι b_rest τ hτ_in
  refine ⟨restrictAlgEquivFromLocal ι τ,
    gl_map_castHom_eq_one_of_dvd hdvd_rest (dvd_mul_right M₀ _) _ htriv,
    fun r hr hrq ↦ gl_map_castHom_eq_one_of_dvd (R := r) hdvd_rest
      (dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem id (Finset.mem_erase.mpr ⟨hrq, hr⟩)) M₀)
      _ htriv,
    ?_⟩
  · obtain ⟨b_q, hb_q⟩ := exists_basis_div_eq_map_galRepGL W hdvd_q b
    rw [hb_q, ← localGalRepGL_apply,
      det_localGalRepGL_eq_localCyclotomicCharacter W b_q ι τ, hτ_χ, hu_pad]

private lemma exists_det_adjust_on_primes (u_target : ∀ q ∈ S, (ZMod q)ˣ) :
    ∀ T : Finset ℕ, ∀ hTS : T ⊆ S,
      ∃ σ : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ,
        Matrix.GeneralLinearGroup.map
            (ZMod.castHom (hM_eq ▸ dvd_mul_right M₀ _) (ZMod M₀))
            (galRepGL (E.toWeierstrassCurve ℚ) M b σ) = 1 ∧
        (∀ q (hq : q ∈ T),
          (Matrix.GeneralLinearGroup.map
              (ZMod.castHom (hM_eq ▸ dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem id (hTS hq)) M₀) (ZMod q))
              (galRepGL (E.toWeierstrassCurve ℚ) M b σ)).val.det = (u_target q (hTS hq)).1) := by
  let W := E.toWeierstrassCurve ℚ
  have : W.IsElliptic := E.isElliptic_of_charZero
  intro T hTS
  induction T using Finset.induction_on with
  | empty => exact ⟨1, by simp, fun _ hq ↦ absurd hq (Finset.notMem_empty _)⟩
  | @insert q T' hqT' ih =>
    have hqS : q ∈ S := hTS (Finset.mem_insert_self q T')
    have hT'S : T' ⊆ S := Finset.Subset.trans (Finset.subset_insert q T') hTS
    obtain ⟨σ_prev, hσ_M₀, hσ_T'⟩ := ih hT'S
    have : Fact q.Prime := ⟨(hS q hqS).1⟩
    have hdvd_q : q ∣ M := hM_eq ▸ dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem id hqS) M₀
    let πq : GL (Fin 2) (ZMod M) →* GL (Fin 2) (ZMod q) :=
      Matrix.GeneralLinearGroup.map (ZMod.castHom hdvd_q (ZMod q))
    let cur_det : (ZMod q)ˣ := Matrix.GeneralLinearGroup.det (πq (galRepGL W M b σ_prev))
    obtain ⟨σ_step, hstep_M₀, hstep_other, hstep_q⟩ :=
      exists_inertia_det_adjust_single_prime E B_E hdiscr M₀ hM₀ hlt_M₀ S hS hM_eq b q hqS
        (u_target q hqS * cur_det⁻¹)
    refine ⟨σ_step * σ_prev, by rw [map_mul, map_mul, hstep_M₀, hσ_M₀, mul_one], fun r hr ↦ ?_⟩
    rcases Finset.mem_insert.mp hr with rfl | hrT'
    · rw [map_mul, map_mul, Units.val_mul, Matrix.det_mul, hstep_q]
      change (u_target r hqS).1 * (cur_det⁻¹).1 * cur_det.1 = (u_target r hqS).1
      rw [mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, mul_one]
    · have hrS : r ∈ S := hT'S hrT'
      have : NeZero r := ⟨(hS r hrS).1.ne_zero⟩
      have hdvd_r : r ∣ M := hM_eq ▸ dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem id hrS) M₀
      rw [map_mul, map_mul, hstep_other r hrS (fun heq ↦ hqT' (heq ▸ hrT')), one_mul]
      exact hσ_T' r hrT'

end DetAdjust

/-- **Serre's product surjectivity on primes**:
For any non-CM `E / ℚ`, there is an explicit bound `B_E ≥ max 5 E.discr.natAbs` such that for
any modulus `M₀ ≥ 1` supported on primes `≤ B_E`, any finite set of primes `S` with all `q ∈ S`
satisfying `q > B_E`, any base automorphism `σ_base`, and any target `A_target ∈ GL₂(ZMod (M₀ ∏_{q ∈ S} q))`
that already agrees with `galRepGL E M b σ_base` modulo `M₀`, there exists `σ ∈ Gal(ℚ̄/ℚ)`
achieving `galRepGL E M b σ = A_target`. -/
theorem exists_galRepGL_mul_eq_on_primes (E : EllipticModelℤ) (hncm : E.IsNonCM) :
    ∃ B_E : ℕ, 5 ≤ B_E ∧ E.discr.natAbs ≤ B_E ∧
      ∀ (M₀ : ℕ) (_hM₀ : 1 ≤ M₀) (_hlt_M₀ : ∀ p : ℕ, p.Prime → p ∣ M₀ → p ≤ B_E)
        (S : Finset ℕ) (_hS : ∀ q ∈ S, q.Prime ∧ B_E < q),
        let M := M₀ * ∏ q ∈ S, q
        ∀ [NeZero M]
          (b : Module.Basis (Fin 2) (ZMod M)
            (AddSubgroup.torsionBy ((E.toWeierstrassCurve ℚ) ⁄ (AlgebraicClosure ℚ)).toAffine.Point (M : ℤ)))
          (σ_base : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ)
          (A_target : GL (Fin 2) (ZMod M)),
          Matrix.GeneralLinearGroup.map
              (ZMod.castHom (dvd_mul_right M₀ (∏ q ∈ S, q)) (ZMod M₀)) A_target =
            Matrix.GeneralLinearGroup.map
              (ZMod.castHom (dvd_mul_right M₀ (∏ q ∈ S, q)) (ZMod M₀))
              (galRepGL (E.toWeierstrassCurve ℚ) M b σ_base) →
          ∃ σ : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ,
            galRepGL (E.toWeierstrassCurve ℚ) M b σ = A_target := by
  let W := E.toWeierstrassCurve ℚ
  have : W.IsElliptic := E.isElliptic_of_charZero
  obtain ⟨B_serre, hB_serre⟩ := serre_mod_l_surjective E hncm
  let B_E : ℕ := max (max B_serre 5) E.discr.natAbs
  refine ⟨B_E, le_trans (le_max_right _ _) (le_max_left _ _), le_max_right _ _,
    fun M₀ hM₀ hlt_M₀ S hS _ b σ_base A_target hmod_M₀ ↦ ?_⟩
  let M := M₀ * ∏ q ∈ S, q
  have hM_eq : M = M₀ * ∏ q ∈ S, q := rfl
  have hM_pow1 : M = M₀ * ∏ q ∈ S, q ^ (1 : ℕ) := by
    change M₀ * ∏ q ∈ S, q = M₀ * ∏ q ∈ S, q ^ (1 : ℕ)
    congr 1; exact Finset.prod_congr rfl fun q _ ↦ (pow_one q).symm
  have hB_serre_le : B_serre ≤ B_E := le_trans (le_max_left _ _) (le_max_left _ _)
  let u_target : ∀ q ∈ S, (ZMod q)ˣ := fun q hq ↦
    have : Fact q.Prime := ⟨(hS q hq).1⟩
    Matrix.GeneralLinearGroup.det
      (Matrix.GeneralLinearGroup.map
        (ZMod.castHom (dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem id hq) M₀) (ZMod q))
        (A_target * (galRepGL W M b σ_base)⁻¹))
  obtain ⟨σ_det, hdet_M₀, hdet_S⟩ :=
    exists_det_adjust_on_primes E B_E (le_max_right _ _) M₀ hM₀ hlt_M₀ S hS hM_eq b u_target S
      Finset.Subset.rfl
  let σ₁ : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ := σ_det * σ_base
  let D : GL (Fin 2) (ZMod M) := A_target * (galRepGL W M b σ₁)⁻¹
  have hD_mod_M₀ :
      Matrix.GeneralLinearGroup.map (ZMod.castHom (dvd_mul_right M₀ _) (ZMod M₀)) D = 1 := by
    change Matrix.GeneralLinearGroup.map (ZMod.castHom (dvd_mul_right M₀ (∏ q ∈ S, q)) (ZMod M₀))
      (A_target * (galRepGL W M b (σ_det * σ_base))⁻¹) = 1
    rw [map_mul, map_inv, map_mul, map_mul, hdet_M₀, one_mul, ← hmod_M₀, mul_inv_cancel]
  have hD_det1 : (D : Matrix (Fin 2) (Fin 2) (ZMod M)).det = 1 := by
    let x : ZMod M := (D : Matrix (Fin 2) (Fin 2) (ZMod M)).det - 1
    have hdvd_of_det_one {d : ℕ} [NeZero d] (hd : d ∣ M)
        (hdet : (Matrix.GeneralLinearGroup.map (ZMod.castHom hd (ZMod d)) D).val.det = 1) :
        d ∣ x.val := by
      have hdet2 : (Matrix.GeneralLinearGroup.map (ZMod.castHom hd (ZMod d)) D).val.det =
          ZMod.castHom hd (ZMod d) (D : Matrix (Fin 2) (Fin 2) (ZMod M)).det := by
        change ((ZMod.castHom hd (ZMod d)).mapMatrix D.val).det = _
        rw [← RingHom.map_det]
      have h1 : ZMod.castHom hd (ZMod d) x = 0 := by
        simp only [x, map_sub, map_one, ← hdet2, hdet, sub_self]
      rw [← ZMod.natCast_zmod_val x, map_natCast] at h1
      exact (ZMod.natCast_eq_zero_iff x.val d).mp h1
    have : NeZero M₀ := ⟨by omega⟩
    have hm₀_dvd : M₀ ∣ x.val :=
      hdvd_of_det_one (dvd_mul_right M₀ _) (by rw [hD_mod_M₀, Units.val_one, Matrix.det_one])
    have hq_dvd : ∀ q ∈ S, q ∣ x.val := by
      intro q hq
      have : Fact q.Prime := ⟨(hS q hq).1⟩
      let πq : GL (Fin 2) (ZMod M) →* GL (Fin 2) (ZMod q) :=
        Matrix.GeneralLinearGroup.map
          (ZMod.castHom (dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem id hq) M₀) (ZMod q))
      refine hdvd_of_det_one (dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem id hq) M₀) ?_
      have hD_eq : D = (A_target * (galRepGL W M b σ_base)⁻¹) * (galRepGL W M b σ_det)⁻¹ := by
        dsimp [D, σ₁]; rw [map_mul, mul_inv_rev, mul_assoc]
      have h4 : (πq ((galRepGL W M b σ_det)⁻¹)).val.det =
          ((πq (galRepGL W M b σ_det)).val.det)⁻¹ := by
        rw [map_inv, ← Matrix.GeneralLinearGroup.val_det_apply, map_inv, Units.val_inv_eq_inv_val]
        rfl
      rw [hD_eq, map_mul, Units.val_mul, Matrix.det_mul,
        show (πq (A_target * (galRepGL W M b σ_base)⁻¹)).val.det = (u_target q hq).1 from rfl,
        h4, hdet_S q hq, mul_inv_cancel₀ (u_target q hq).ne_zero]
    have hprod_dvd : (∏ q ∈ S, q) ∣ x.val := by
      have hT : ∀ T : Finset ℕ, (∀ q ∈ T, q.Prime ∧ q ∣ x.val) → (∏ q ∈ T, q) ∣ x.val := fun T ↦ by
        induction T using Finset.induction_on with
        | empty => intro _; simp
        | @insert q U hqU ih =>
          intro hTU
          rw [Finset.prod_insert hqU]
          exact (Nat.Coprime.prod_right fun r hr ↦
            (Nat.coprime_primes (hTU q (Finset.mem_insert_self q U)).1
              (hTU r (Finset.mem_insert_of_mem hr)).1).mpr
              (fun heq ↦ hqU (heq ▸ hr))).mul_dvd_of_dvd_of_dvd
            (hTU q (Finset.mem_insert_self q U)).2
            (ih fun r hr ↦ hTU r (Finset.mem_insert_of_mem hr))
      exact hT S fun q hq ↦ ⟨(hS q hq).1, hq_dvd q hq⟩
    have hcop : Nat.Coprime M₀ (∏ q ∈ S, q) := Nat.Coprime.prod_right fun q hq ↦
      ((hS q hq).1.coprime_iff_not_dvd.mpr fun h ↦
        Nat.not_le_of_gt (hS q hq).2 (hlt_M₀ q (hS q hq).1 h)).symm
    have hx_cast : (x.val : ZMod M) = 0 :=
      (ZMod.natCast_eq_zero_iff x.val M).mpr (hcop.mul_dvd_of_dvd_of_dvd hm₀_dvd hprod_dvd)
    rw [ZMod.natCast_zmod_val] at hx_cast
    exact sub_eq_zero.mp hx_cast
  let s : SL(2, ZMod M) := ⟨D.val, hD_det1⟩
  have hs_mod_M₀ :
      Matrix.SpecialLinearGroup.map (ZMod.castHom (hM_pow1 ▸ dvd_mul_right M₀ _) (ZMod M₀)) s = 1 := by
    ext i j
    exact congrArg (fun g : GL (Fin 2) (ZMod M₀) ↦ g.val i j) hD_mod_M₀
  have hsurj : ∀ q (hq : q ∈ S), ∀ sq : SL(2, ZMod q),
      sq.toGL ∈ (galRepGL W M b).range.map (Matrix.GeneralLinearGroup.map (ZMod.castHom
        (hM_pow1 ▸ dvd_mul_of_dvd_right
          (dvd_trans (dvd_pow_self q one_ne_zero) (Finset.dvd_prod_of_mem (fun r ↦ r ^ (1 : ℕ)) hq)) M₀)
        (ZMod q))) := by
    intro q hq sq
    have : Fact q.Prime := ⟨(hS q hq).1⟩
    have hdvd_q := hM_pow1 ▸ dvd_mul_of_dvd_right
      (dvd_trans (dvd_pow_self q one_ne_zero) (Finset.dvd_prod_of_mem (fun r ↦ r ^ (1 : ℕ)) hq)) M₀
    obtain ⟨b_q, hb_q⟩ := exists_basis_div_eq_map_galRepGL W hdvd_q b
    obtain ⟨σ_q, hσ_q⟩ : sq.toGL ∈ (galRepGL W q b_q).range :=
      (hB_serre q (lt_of_le_of_lt hB_serre_le (hS q hq).2) b_q).symm ▸ Subgroup.mem_top _
    exact Subgroup.mem_map.mpr ⟨galRepGL W M b σ_q, ⟨σ_q, rfl⟩, by rw [hb_q σ_q, hσ_q]⟩
  obtain ⟨σ_SL, hσ_SL⟩ : s.toGL ∈ (galRepGL W M b).range := by
    have hker : ∀ {M' : ℕ} (hM' : M' = M₀ * ∏ q ∈ S, q ^ (1 : ℕ))
        (G : Subgroup (GL (Fin 2) (ZMod M')))
        (_ : ∀ q (hq : q ∈ S), ∀ sq : SL(2, ZMod q),
          sq.toGL ∈ G.map (Matrix.GeneralLinearGroup.map (ZMod.castHom
            (hM' ▸ dvd_mul_of_dvd_right
              (dvd_trans (dvd_pow_self q one_ne_zero) (Finset.dvd_prod_of_mem (fun r ↦ r ^ (1 : ℕ)) hq)) M₀)
            (ZMod q))))
        (s' : SL(2, ZMod M'))
        (_ : Matrix.SpecialLinearGroup.map (ZMod.castHom (hM' ▸ dvd_mul_right M₀ _) (ZMod M₀)) s' = 1),
        s'.toGL ∈ G := by
      rintro M' rfl G hsurj' s' hs'
      exact goursat_gl2_sl_kernel hM₀ (e := fun _ ↦ 1)
        (fun q hq ↦ ⟨(hS q hq).1, by have := (hS q hq).2; have : 5 ≤ B_E := le_trans (le_max_right _ _) (le_max_left _ _); omega, le_rfl⟩)
        (fun q hq p hp hpdvd ↦ lt_of_le_of_lt (hlt_M₀ p hp hpdvd) (hS q hq).2) G hsurj' s' hs'
    exact hker hM_pow1 (galRepGL W M b).range hsurj s hs_mod_M₀
  refine ⟨σ_SL * σ₁, ?_⟩
  rw [map_mul, hσ_SL, show s.toGL = D from Units.ext rfl]
  change A_target * ((galRepGL W M b) σ₁)⁻¹ * (galRepGL W M b) σ₁ = A_target
  exact inv_mul_cancel_right _ _

end Kummer.Serre
