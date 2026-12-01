/-
Copyright (c) 2026 Kummer Formalisation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Kummer.Serre.BorelAndNonIntegral
public import Kummer.Serre.IsogenyFiniteness
public import Kummer.Serre.LocalInertia
public import Mathlib.NumberTheory.Padics.Hensel
public import TauCeti.AlgebraicGeometry.EllipticCurve.HasseBound
public import TauCeti.AlgebraicGeometry.EllipticCurve.TateModule.Basic
public import TauCeti.AlgebraicGeometry.EllipticCurve.TateModule.Galois
public import TauCeti.NumberTheory.Chebotarev.Density.Chebotarev
public import TauCeti.NumberTheory.NumberField.Ideal.IntegersRat

import TauCeti.AlgebraicGeometry.EllipticCurve.MinimalModel.Basic
import TauCeti.NumberTheory.NumberField.Frobenius

/-!
# Non-Split Cartan Exclusion for Integral `j`-Invariants

Rules out the possibility that an elliptic curve `E / ℚ` with `j(E) ∈ ℤ` and non-CM has
`im(ρ_{E,ℓ}) ≤ N_ns` (the normalizer of a non-split Cartan subgroup) with a fixed quadratic
splitting field `K` for infinitely many primes `ℓ`.

If this occurred, every good prime `p` inert in `K` would have Frobenius trace `a_p(E) = 0`.
Picking a good ordinary prime `q > 5` unramified in `K` (via Chebotarev on `E[3]`) and an
inertia element `σ₀ ∈ I_q ≤ G_K` with distinct eigenvalues mod `q` (lifted to `ℤ_q` via
Hensel's lemma), we deduce via pure 2×2 matrix algebra that `ρ_{E,q^∞}(G_K)` has a common
eigenvector in `ℚ_q²`, hence a `G_K`-stable cyclic subgroup chain `Φ i ≤ E[q^{i+1}]`,
contradicting `Kummer.Serre.not_infinite_prime_power_chain_isogenies_of_integral_j`.
-/

public section

noncomputable section

namespace Kummer.Serre

open WeierstrassCurve IntermediateField ValuativeRel IsLocalRing IsDedekindDomain Filter
open scoped Classical Matrix NumberField Pointwise Topology

/-! ### 2×2 matrix algebra and Hensel eigenvalue lemmas -/

/-- **2×2 Matrix Algebra Lemma**:
If `H ≤ G` has an element `σ₀ ∈ H` whose image under `ρ : G →* GL₂(F)` has distinct
eigenvalues `α ≠ β` in `F`, an element `g₀ ∉ H`, and `tr(ρ(g)) = 0` for all `g ∉ H`, then
all `h ∈ H` share a common nonzero eigenvector `v : Fin 2 → F`. -/
lemma exists_common_eigenvector_of_trace_zero_outside
    {G F : Type*} [Group G] [Field F]
    (H : Subgroup G) (ρ : G →* GL (Fin 2) F)
    {σ₀ g₀ : G} (hσ₀ : σ₀ ∈ H) (hg₀ : g₀ ∉ H)
    {α β : F} (hαβ : α ≠ β)
    (htr₀ : (ρ σ₀).val.trace = α + β)
    (hdet₀ : (ρ σ₀).val.det = α * β)
    (htr_out : ∀ g, g ∉ H → (ρ g).val.trace = 0) :
    ∃ v : Fin 2 → F, v ≠ 0 ∧ ∀ h ∈ H, ∃ c : F, (ρ h).val *ᵥ v = c • v := by
  let N : G → Matrix (Fin 2) (Fin 2) F := fun g ↦ (ρ g).val
  let B₁ : Matrix (Fin 2) (Fin 2) F := N σ₀ - α • 1
  let B₂ : Matrix (Fin 2) (Fin 2) F := N σ₀ - β • 1
  have hCH : B₁ * B₂ = 0 := by
    have htr' := htr₀; have hdet' := hdet₀
    simp only [Matrix.trace, Matrix.diag_apply, Fin.sum_univ_two, Matrix.det_fin_two] at htr' hdet'
    ext i j; fin_cases i <;> fin_cases j <;> simp [B₁, B₂, N, Matrix.mul_apply, Fin.sum_univ_two]
    · linear_combination (ρ σ₀).val 0 0 * htr' - hdet'
    · linear_combination (ρ σ₀).val 0 1 * htr'
    · linear_combination (ρ σ₀).val 1 0 * htr'
    · linear_combination (ρ σ₀).val 1 1 * htr' - hdet'
  have hB₂_ne : B₂ ≠ 0 := fun h0 ↦ hαβ <| by
    have htr_b : (N σ₀).trace = 2 * β := by simp [sub_eq_zero.mp h0, Matrix.trace]
    rw [htr₀] at htr_b; linear_combination htr_b
  have hB₁_ne : B₁ ≠ 0 := fun h0 ↦ hαβ <| by
    have htr_a : (N σ₀).trace = 2 * α := by simp [sub_eq_zero.mp h0, Matrix.trace]
    rw [htr₀] at htr_a; linear_combination -htr_a
  have exists_nz_col : ∀ M : Matrix (Fin 2) (Fin 2) F, M ≠ 0 → ∃ j : Fin 2, (fun i ↦ M i j) ≠ 0 :=
    fun M hM ↦ not_forall.mp fun h ↦ hM (Matrix.ext fun i j ↦ congrFun (h j) i)
  obtain ⟨j₁, hv₁_ne⟩ := exists_nz_col B₂ hB₂_ne
  obtain ⟨j₂, hv₂_ne⟩ := exists_nz_col B₁ hB₁_ne
  let v₁ : Fin 2 → F := fun i ↦ B₂ i j₁
  let v₂ : Fin 2 → F := fun i ↦ B₁ i j₂
  have hv₁_eig : N σ₀ *ᵥ v₁ = α • v₁ := by
    apply sub_eq_zero.mp; ext i
    have hi : (B₁ * B₂) i j₁ = 0 := by simp [hCH]
    fin_cases i <;>
      (simp [B₁, Matrix.mul_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two, v₁] at hi ⊢;
        linear_combination hi)
  have hv₂_eig : N σ₀ *ᵥ v₂ = β • v₂ := by
    have hCH' : B₂ * B₁ = 0 := by
      have hcomm : B₂ * B₁ = B₁ * B₂ := by
        ext i j
        fin_cases i <;> fin_cases j <;>
          (simp [B₁, B₂, Matrix.mul_apply, Fin.sum_univ_two]; ring)
      rw [hcomm, hCH]
    apply sub_eq_zero.mp; ext i
    have hi : (B₂ * B₁) i j₂ = 0 := by simp [hCH']
    fin_cases i <;>
      (simp [B₂, Matrix.mul_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two, v₂] at hi ⊢;
        linear_combination hi)
  let P : Matrix (Fin 2) (Fin 2) F := Matrix.of fun i j ↦ ![v₁, v₂] j i
  have hP_mul_e0 : P *ᵥ ![1, 0] = v₁ := by
    ext i; simp [P, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have hP_det : P.det ≠ 0 := fun hd ↦ by
    obtain ⟨c, hc_ne, hc0⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hd
    apply hc_ne
    have hcomb : c 0 • v₁ + c 1 • v₂ = 0 := by
      rwa [show P *ᵥ c = c 0 • v₁ + c 1 • v₂ from by
        ext i; simp [P, Matrix.mulVec, dotProduct, Fin.sum_univ_two, mul_comm]] at hc0
    have hB₂_comb := congrArg (B₂ *ᵥ ·) hcomb
    rw [Matrix.mulVec_zero, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul,
      show B₂ *ᵥ v₁ = (α - β) • v₁ by
        rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, hv₁_eig, sub_smul],
      show B₂ *ᵥ v₂ = 0 by
        rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, hv₂_eig, sub_self],
      smul_zero, add_zero, smul_smul] at hB₂_comb
    have hc0 : c 0 = 0 := by
      by_contra hnz
      exact hv₁_ne ((smul_eq_zero.mp hB₂_comb).resolve_left (mul_ne_zero hnz (sub_ne_zero.mpr hαβ)))
    have hc1 : c 1 = 0 := by
      rw [hc0, zero_smul, zero_add] at hcomb
      exact (smul_eq_zero.mp hcomb).resolve_right hv₂_ne
    ext i; fin_cases i <;> assumption
  let Pu : GL (Fin 2) F := Matrix.GeneralLinearGroup.mkOfDetNeZero P hP_det
  let A : G → Matrix (Fin 2) (Fin 2) F := fun g ↦ (Pu⁻¹ * ρ g * Pu).val
  have hPu_r : Pu.val * Pu⁻¹.val = 1 := Units.mul_inv Pu
  have hA_mul : ∀ g₁ g₂ : G, A (g₁ * g₂) = A g₁ * A g₂ := fun g₁ g₂ ↦ by
    simp only [A, map_mul, Units.val_mul, mul_assoc]
    rw [← mul_assoc Pu.val Pu⁻¹.val, hPu_r, one_mul]
  have hA_tr : ∀ g : G, (A g).trace = (ρ g).val.trace := fun g ↦ by
    simp only [A, Units.val_mul]; rw [Matrix.trace_mul_comm, ← mul_assoc, hPu_r, one_mul]
  have hA_σ₀ : A σ₀ = Matrix.diagonal ![α, β] := by
    have hPA : P * A σ₀ = N σ₀ * P := by
      change Pu.val * (Pu⁻¹.val * (ρ σ₀).val * Pu.val) = (ρ σ₀).val * Pu.val
      rw [← mul_assoc Pu.val, ← mul_assoc Pu.val, hPu_r, one_mul]
    have hPD : P * Matrix.diagonal ![α, β] = N σ₀ * P := by
      ext i j; fin_cases j
      · simpa [P, Matrix.mul_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two, mul_comm] using
          (congrFun hv₁_eig i).symm
      · simpa [P, Matrix.mul_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two, mul_comm] using
          (congrFun hv₂_eig i).symm
    have h := congrArg (Pu⁻¹.val * ·) (hPA.trans hPD.symm)
    change Pu⁻¹.val * (Pu.val * A σ₀) = Pu⁻¹.val * (Pu.val * Matrix.diagonal ![α, β]) at h
    simpa [← mul_assoc, Units.inv_mul Pu] using h
  have hdiag_out : ∀ g, g ∉ H → (A g) 0 0 = 0 ∧ (A g) 1 1 = 0 := fun g hg ↦ by
    have hgσ : g * σ₀ ∉ H := fun hmem ↦ hg (by simpa using H.mul_mem hmem (H.inv_mem hσ₀))
    have h1 : (A g) 0 0 + (A g) 1 1 = 0 := by
      have htr := htr_out g hg; rw [← hA_tr] at htr
      simpa [Matrix.trace, Fin.sum_univ_two] using htr
    have h2 : (A g) 0 0 * α + (A g) 1 1 * β = 0 := by
      have htr2 := htr_out (g * σ₀) hgσ; rw [← hA_tr, hA_mul, hA_σ₀] at htr2
      simpa [Matrix.trace, Matrix.mul_apply, Fin.sum_univ_two] using htr2
    have h00 : (A g) 0 0 = 0 :=
      (mul_eq_zero.mp (by linear_combination h2 - β * h1 : (A g) 0 0 * (α - β) = 0)).resolve_right
        (sub_ne_zero.mpr hαβ)
    exact ⟨h00, by linear_combination h1 - h00⟩
  obtain ⟨hg₀_00, hg₀_11⟩ := hdiag_out g₀ hg₀
  have hdet_g₀ : -(A g₀ 0 1 * A g₀ 1 0) ≠ 0 := by
    rw [← show (A g₀).det = -(A g₀ 0 1 * A g₀ 1 0) by simp [Matrix.det_fin_two, hg₀_00, hg₀_11]]
    exact Units.ne_zero (Pu⁻¹ * ρ g₀ * Pu).det
  refine ⟨v₁, hv₁_ne, fun h hh ↦ ?_⟩
  have hg₀h : g₀ * h ∉ H := fun hmem ↦ hg₀ (by simpa using H.mul_mem hmem (H.inv_mem hh))
  obtain ⟨h00', _⟩ := hdiag_out (g₀ * h) hg₀h
  rw [hA_mul] at h00'
  have hAh10 : A h 1 0 = 0 := (mul_eq_zero.mp (by
    simpa [Matrix.mul_apply, Fin.sum_univ_two, hg₀_00] using h00')).resolve_left
    fun h0 ↦ hdet_g₀ (by simp [h0])
  have hPAh : P *ᵥ (A h *ᵥ ![1, 0]) = N h *ᵥ v₁ := by
    have hmul : P * A h = N h * P := by
      change Pu.val * (Pu⁻¹.val * (ρ h).val * Pu.val) = (ρ h).val * Pu.val
      rw [← mul_assoc Pu.val, ← mul_assoc Pu.val, hPu_r, one_mul]
    rw [Matrix.mulVec_mulVec, hmul, ← Matrix.mulVec_mulVec, hP_mul_e0]
  have hAe0 : A h *ᵥ ![1, 0] = A h 0 0 • ![1, 0] := by
    ext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, hAh10]
  rw [hAe0, Matrix.mulVec_smul, hP_mul_e0] at hPAh
  exact ⟨A h 0 0, hPAh.symm⟩

/-- Over `ℤ_[q]`, a 2×2 matrix whose mod-`q` trace is `c + 1` and mod-`q` determinant is `c`
with `c ≠ 1` in `ZMod q` has two distinct roots `α ≠ β` of its characteristic polynomial in `ℤ_[q]`. -/
lemma exists_distinct_roots_of_mod_p_roots
    {q : ℕ} [hq : Fact q.Prime] (M : Matrix (Fin 2) (Fin 2) ℤ_[q])
    {c : ZMod q} (hc : c ≠ 1)
    (htr : PadicInt.toZMod M.trace = c + 1)
    (hdet : PadicInt.toZMod M.det = c) :
    ∃ α β : ℤ_[q], α ≠ β ∧ α + β = M.trace ∧ α * β = M.det := by
  let F : Polynomial ℤ_[q] :=
    Polynomial.X ^ 2 - Polynomial.C M.trace * Polynomial.X + Polynomial.C M.det
  have hmem_ker_iff (x : ℤ_[q]) : ‖x‖ < 1 ↔ PadicInt.toZMod x = 0 := by
    rw [PadicInt.norm_lt_one_iff_dvd, ← Ideal.mem_span_singleton,
      ← PadicInt.maximalIdeal_eq_span_p, ← PadicInt.ker_toZMod, RingHom.mem_ker]
  have hnorm_eval : ‖F.eval 1‖ < 1 := (hmem_ker_iff _).mpr <| by
    simp [F, htr, hdet]
  have hmod_deriv : PadicInt.toZMod (F.derivative.eval 1) ≠ 0 := by
    have hderiv1 : F.derivative.eval 1 = 2 - M.trace := by simp [F]; norm_num
    rw [hderiv1, map_sub, map_ofNat, htr]
    exact fun h0 ↦ hc (by linear_combination -h0)
  have hnorm_deriv : ‖F.derivative.eval 1‖ = 1 :=
    le_antisymm (PadicInt.norm_le_one _) (not_lt.mp fun hlt ↦ hmod_deriv ((hmem_ker_iff _).mp hlt))
  have hHensel_cond : ‖F.aeval (1 : ℤ_[q])‖ < ‖F.derivative.aeval (1 : ℤ_[q])‖ ^ 2 := by
    simpa [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map, Polynomial.map_id, hnorm_deriv]
      using hnorm_eval
  obtain ⟨α, hα_root, hα_close, _, _⟩ := hensels_lemma hHensel_cond
  have hα_eq : α ^ 2 - M.trace * α + M.det = 0 := by
    simpa [F, Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map, Polynomial.map_id] using hα_root
  have hα_mod : PadicInt.toZMod α = 1 := sub_eq_zero.mp <| by
    simpa [map_sub, map_one] using (hmem_ker_iff (α - 1)).mp (by simpa [hnorm_deriv] using hα_close)
  refine ⟨α, M.trace - α, fun heq ↦ hc ?_, by ring, by linear_combination -hα_eq⟩
  have hmod_eq := congrArg (PadicInt.toZMod (p := q)) heq
  rw [map_sub, htr, hα_mod] at hmod_eq
  linear_combination -hmod_eq

/-! ### Tate-module to mod-`q^n` matrix bridge -/

private lemma castHom_toZModPow_one {q : ℕ} [Fact q.Prime] (x : ℤ_[q]) :
    ZMod.castHom (by rw [pow_one]) (ZMod q) (PadicInt.toZModPow 1 x) = PadicInt.toZMod x := by
  let y := PadicInt.toZModPow 1 x
  have hy : x - (y.val : ℤ_[q]) ∈ RingHom.ker (PadicInt.toZModPow 1) := by
    rw [RingHom.mem_ker, map_sub, map_natCast, ZMod.natCast_zmod_val, sub_self]
  rw [PadicInt.ker_toZModPow, pow_one, ← PadicInt.maximalIdeal_eq_span_p, ← PadicInt.ker_toZMod,
    RingHom.mem_ker, map_sub, map_natCast] at hy
  rw [sub_eq_zero.mp hy, ZMod.castHom_apply]
  simp [y]

section TateBridge

variable {W : WeierstrassCurve ℚ} (q : ℕ) [hq : Fact q.Prime]
  (e_T : TauCeti.TateModule q (W ⁄ (AlgebraicClosure ℚ)).toAffine.Point ≃ₗ[ℤ_[q]] (Fin 2 → ℤ_[q]))

private def tateGalMat :
    (AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ) →* GL (Fin 2) ℤ_[q] :=
  let b := (Pi.basisFun ℤ_[q] (Fin 2)).map e_T.symm
  { toFun := fun σ ↦
      { val := LinearMap.toMatrix b b (W.tateModuleGaloisRepresentation q σ)
        inv := LinearMap.toMatrix b b (W.tateModuleGaloisRepresentation q σ⁻¹)
        val_inv := by
          change LinearMap.toMatrix b b (W.tateModuleGaloisRepresentation q σ) *
            LinearMap.toMatrix b b (W.tateModuleGaloisRepresentation q σ⁻¹) = 1
          rw [← LinearMap.toMatrix_mul, ← map_mul, mul_inv_cancel,
            map_one, Module.End.one_eq_id, LinearMap.toMatrix_id]
        inv_val := by
          change LinearMap.toMatrix b b (W.tateModuleGaloisRepresentation q σ⁻¹) *
            LinearMap.toMatrix b b (W.tateModuleGaloisRepresentation q σ) = 1
          rw [← LinearMap.toMatrix_mul, ← map_mul, inv_mul_cancel,
            map_one, Module.End.one_eq_id, LinearMap.toMatrix_id] }
    map_one' := Units.ext (by
      change LinearMap.toMatrix b b (W.tateModuleGaloisRepresentation q 1) = 1
      rw [map_one, Module.End.one_eq_id, LinearMap.toMatrix_id])
    map_mul' := fun σ τ ↦ Units.ext (by
      change LinearMap.toMatrix b b (W.tateModuleGaloisRepresentation q (σ * τ)) =
        LinearMap.toMatrix b b (W.tateModuleGaloisRepresentation q σ) *
          LinearMap.toMatrix b b (W.tateModuleGaloisRepresentation q τ)
      rw [map_mul, LinearMap.toMatrix_mul]) }

private lemma tateGalMat_eq_toMatrix (σ : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ) :
    (tateGalMat q e_T σ).val =
      LinearMap.toMatrix ((Pi.basisFun ℤ_[q] (Fin 2)).map e_T.symm)
        ((Pi.basisFun ℤ_[q] (Fin 2)).map e_T.symm) (W.tateModuleGaloisRepresentation q σ) :=
  rfl

section TateBridgeElliptic

variable [W.IsElliptic]

private def tateQuotBasis (n m : ℕ) (hm : m = q ^ n) :
    Module.Basis (Fin 2) (ZMod m)
      (AddSubgroup.torsionBy (W ⁄ (AlgebraicClosure ℚ)).toAffine.Point (m : ℤ)) := by
  subst hm
  let Ω := AlgebraicClosure ℚ
  let A := (W ⁄ Ω).toAffine.Point
  let T := AddSubgroup.torsionBy A ((q ^ n : ℕ) : ℤ)
  have hqn_nz : q ^ n ≠ 0 := pow_ne_zero n hq.out.ne_zero
  have : NeZero (q ^ n) := ⟨hqn_nz⟩
  let f : (Fin 2 → ZMod (q ^ n)) →ₗ[ZMod (q ^ n)] T :=
    { toFun := fun v ↦
        v 0 • TauCeti.TateModule.proj n (e_T.symm ![1, 0]) +
        v 1 • TauCeti.TateModule.proj n (e_T.symm ![0, 1])
      map_add' := fun u v ↦ by simp [Pi.add_apply, add_smul]; abel
      map_smul' := fun c v ↦ by simp [Pi.smul_apply, smul_add, smul_smul] }
  have hf_surj : Function.Surjective f := fun P ↦ by
    have hq_alg : ((q : ℕ) : Ω) ≠ 0 := by simp [hq.out.ne_zero]
    have hcard_lvl (k : ℕ) : Nat.card (TauCeti.TateModuleLevel q A k) = (q ^ k) ^ 2 := by
      simpa [TauCeti.TateModuleLevel] using (W ⁄ Ω).natCard_tateModuleLevel hq_alg k
    obtain ⟨t, rfl⟩ := TauCeti.TateModule.proj_surjective
      (TauCeti.TateModule.tateModuleTransition_surjective_of_natCard hq.out.ne_zero hcard_lvl) n P
    let w := e_T t
    have hw : t = w 0 • e_T.symm ![1, 0] + w 1 • e_T.symm ![0, 1] :=
      e_T.injective (by ext i; fin_cases i <;> simp [w])
    refine ⟨![PadicInt.toZModPow n (w 0), PadicInt.toZModPow n (w 1)], ?_⟩
    conv_rhs => rw [hw]
    simp [f, map_add, TauCeti.TateModule.proj_smul]
  have : Finite T := (W ⁄ Ω).finite_torsionBy (by exact_mod_cast hqn_nz)
  let _ : Fintype T := Fintype.ofFinite T
  have hcard_eq : Fintype.card (Fin 2 → ZMod (q ^ n)) = Fintype.card T := by
    have hT := (W ⁄ Ω).natCard_torsionBy (n := ((q ^ n : ℕ) : ℤ))
      (by simpa using (by exact_mod_cast hqn_nz : ((q ^ n : ℕ) : Ω) ≠ 0))
    rw [Int.natAbs_natCast, Nat.card_eq_fintype_card] at hT
    rw [Fintype.card_fun, Fintype.card_fin, ZMod.card, hT, sq]
  exact Module.Basis.ofEquivFun
    (LinearEquiv.ofBijective f ((Fintype.bijective_iff_surjective_and_card f).mpr ⟨hf_surj, hcard_eq⟩)).symm

private lemma tateQuotBasis_apply (n m : ℕ) (hm : m = q ^ n) (i : Fin 2) :
    (tateQuotBasis q e_T n m hm i : (W ⁄ (AlgebraicClosure ℚ)).toAffine.Point) =
      (TauCeti.TateModule.proj n (e_T.symm (Pi.single i 1)) :
        (W ⁄ (AlgebraicClosure ℚ)).toAffine.Point) := by
  subst hm
  dsimp only [tateQuotBasis]
  rw [Module.Basis.coe_ofEquivFun]
  dsimp only [LinearEquiv.symm_symm]
  fin_cases i <;>
    simp [LinearEquiv.ofBijective_apply,
      show (![1, 0] : Fin 2 → ℤ_[q]) = Pi.single 0 1 from by ext j; fin_cases j <;> rfl,
      show (![0, 1] : Fin 2 → ℤ_[q]) = Pi.single 1 1 from by ext j; fin_cases j <;> rfl]

private lemma tateGalMat_map (n m : ℕ) (hm : m = q ^ n) (f : ℤ_[q] →+* ZMod m)
    (hf : ∀ x : ℤ_[q], f x = ZMod.castHom hm.dvd (ZMod m) (PadicInt.toZModPow n x))
    (σ : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ) :
    (tateGalMat q e_T σ).val.map f =
      (galRepGL W m (tateQuotBasis q e_T n m hm) σ).val := by
  subst hm
  have hqn_nz : q ^ n ≠ 0 := pow_ne_zero n hq.out.ne_zero
  have : NeZero (q ^ n) := ⟨hqn_nz⟩
  let b := (Pi.basisFun ℤ_[q] (Fin 2)).map e_T.symm
  let bm := tateQuotBasis q e_T n (q ^ n) rfl
  have hbk (k : Fin 2) : b k = e_T.symm (Pi.single k 1) := by
    simp [b, Module.Basis.map_apply, Pi.basisFun_apply]
  ext i j
  rw [Matrix.map_apply, hf]
  have hcast_id : ∀ (h : q ^ n ∣ q ^ n) (y : ZMod (q ^ n)),
      ZMod.castHom h (ZMod (q ^ n)) y = y := fun h y ↦ by
    rw [← ZMod.natCast_zmod_val y, map_natCast]
  rw [hcast_id]
  have hdecomp : W.tateModuleGaloisRepresentation q σ (b j) =
      ∑ k : Fin 2, (tateGalMat q e_T σ).val k j • b k := by
    rw [tateGalMat_eq_toMatrix]
    exact (b.sum_repr _).symm.trans (Finset.sum_congr rfl fun k _ ↦ by rw [LinearMap.toMatrix_apply])
  have hproj := congrArg (TauCeti.TateModule.proj n) hdecomp
  have h_lhs : TauCeti.TateModule.proj n (W.tateModuleGaloisRepresentation q σ (b j)) =
      torsionLinearEquivOfAlgEquiv W (q ^ n) σ (bm j) := Subtype.ext <| by
    rw [W.coe_proj_tateModuleGaloisRepresentation, coe_torsionLinearEquivOfAlgEquiv_apply, hbk,
      ← tateQuotBasis_apply q e_T n (q ^ n) rfl j]
  have h_rhs : TauCeti.TateModule.proj n (∑ k : Fin 2, (tateGalMat q e_T σ).val k j • b k) =
      ∑ k : Fin 2, PadicInt.toZModPow n ((tateGalMat q e_T σ).val k j) • bm k := by
    rw [map_sum]
    refine Finset.sum_congr rfl fun k _ ↦ by
      rw [TauCeti.TateModule.proj_smul]
      exact congrArg _ (Subtype.ext (by rw [hbk, ← tateQuotBasis_apply q e_T n (q ^ n) rfl k]))
  rw [h_lhs, h_rhs] at hproj
  have hrepr := congrArg (fun x ↦ bm.repr x i) hproj
  rw [map_sum, Fin.sum_univ_two, Finsupp.coe_add, Pi.add_apply, map_smul, map_smul,
    Module.Basis.repr_self, Module.Basis.repr_self, Finsupp.smul_apply, Finsupp.smul_apply] at hrepr
  fin_cases i <;> (simp at hrepr; rw [coe_galRepGL, LinearMap.toMatrix_apply]; exact hrepr.symm)

end TateBridgeElliptic

end TateBridge

/-! ### Existence of a good ordinary prime outside `S_bad` -/

section OrdinaryPrime

private lemma zmod_ringEquiv_residueField_padic (q : ℕ) [hq : Fact q.Prime] :
    Nonempty (ZMod q ≃+* 𝓀[ℚ_[q]]) :=
  ⟨((IsLocalRing.ResidueField.mapEquiv (_root_.Padic.integerRingEquiv q)).trans
    PadicInt.residueField).symm⟩

private lemma frobeniusTrace_eq_of_ringEquiv {F K : Type*} [Field F] [Field K] [Finite F] [Finite K]
    (e : F ≃+* K) (W : WeierstrassCurve F) :
    (W.map e.toRingHom).frobeniusTrace = W.frobeniusTrace := by
  have hpc : (W.map e.toRingHom).pointCount = W.pointCount := by
    simp only [WeierstrassCurve.pointCount_def]
    congr 1
    refine Nat.card_congr
      { toFun := fun ⟨⟨x, y⟩, hxy⟩ ↦ ⟨⟨e.symm x, e.symm y⟩, by
          rw [WeierstrassCurve.Affine.equation_iff] at hxy ⊢
          apply e.injective
          simpa [WeierstrassCurve.map] using hxy⟩
        invFun := fun ⟨⟨x, y⟩, hxy⟩ ↦ ⟨⟨e x, e y⟩, by
          rw [WeierstrassCurve.Affine.equation_iff] at hxy ⊢
          simpa [WeierstrassCurve.map] using congrArg e hxy⟩
        left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ by simp
        right_inv := fun ⟨⟨_, _⟩, _⟩ ↦ by simp }
  have hcard : Nat.card K = Nat.card F := Nat.card_congr e.toEquiv.symm
  simp only [WeierstrassCurve.frobeniusTrace_def, hpc, hcard]

section OrdinaryPrimeModel

variable (E : EllipticModelℤ)

private lemma hasGoodOrdinaryReduction_minimal_of_frobeniusTrace
    (q : ℕ) [hq : Fact q.Prime]
    (hgood : E.HasGoodReductionAt q)
    (hndvd : ¬ (q : ℤ) ∣ E.frobeniusTrace q) :
    (((E.toWeierstrassCurve ℚ).baseChange ℚ_[q]).minimal 𝒪[ℚ_[q]]).HasGoodOrdinaryReduction
      𝒪[ℚ_[q]] q := by
  let W := E.toWeierstrassCurve ℚ
  have : W.IsElliptic := E.isElliptic_of_charZero
  let W_q := E.toWeierstrassCurve ℚ_[q]
  have hWbc : W.baseChange ℚ_[q] = W_q := E.toWeierstrassCurve_baseChange ℚ ℚ_[q]
  let W_int := E.toWeierstrassCurve 𝒪[ℚ_[q]]
  have hWint_bc : W_int.baseChange ℚ_[q] = W_q := E.toWeierstrassCurve_baseChange 𝒪[ℚ_[q]] ℚ_[q]
  have hΔ_unit : IsUnit W_int.Δ := by
    rw [E.toWeierstrassCurve_Δ]; exact _root_.Padic.isUnit_intCast_integerRing hgood.2
  have : W_q.IsElliptic := by rw [← hWbc]; infer_instance
  have : IsIntegral 𝒪[ℚ_[q]] W_q := ⟨W_int, hWint_bc⟩
  have hI_Wq : integralModel 𝒪[ℚ_[q]] W_q = W_int :=
    integralModel_eq_of_baseChange_eq hWint_bc
  have : W_q.HasGoodReduction 𝒪[ℚ_[q]] :=
    (WeierstrassCurve.hasGoodReduction_iff_isUnit_integralModel_Δ 𝒪[ℚ_[q]] W_q).mpr
      (by rwa [hI_Wq])
  obtain ⟨e⟩ := zmod_ringEquiv_residueField_padic q
  have hred_eq : W_q.reduction 𝒪[ℚ_[q]] = (E.toWeierstrassCurve (ZMod q)).map e.toRingHom := by
    rw [WeierstrassCurve.reduction, hI_Wq]
    refine WeierstrassCurve.ext ?_ ?_ ?_ ?_ ?_ <;>
      simp [W_int, EllipticModelℤ.toWeierstrassCurve, map_intCast]
  have htr_Wq : (W_q.reduction 𝒪[ℚ_[q]]).frobeniusTrace = E.frobeniusTrace q := by
    rw [hred_eq, frobeniusTrace_eq_of_ringEquiv e (E.toWeierstrassCurve (ZMod q))]
    simp [EllipticModelℤ.frobeniusTrace, hq.out, hgood]
  have : CharP 𝓀[ℚ_[q]] q := charP_residueField_of_valuativeExtension ℚ_[q]
  have : ExpChar 𝓀[ℚ_[q]] q := .prime hq.out
  have hord_Wq : W_q.HasGoodOrdinaryReduction 𝒪[ℚ_[q]] q :=
    (WeierstrassCurve.hasGoodOrdinaryReduction_iff_not_dvd_frobeniusTrace (R := 𝒪[ℚ_[q]])
      (W := W_q) (p := q)).mpr (htr_Wq ▸ hndvd)
  rw [show ((W.baseChange ℚ_[q]).minimal 𝒪[ℚ_[q]]) = W_q.minimal 𝒪[ℚ_[q]] by rw [hWbc]]
  exact hord_Wq.hasGoodOrdinaryReduction_minimal

/-- For any `EllipticModelℤ` and any finite set `S_bad` outside which `E` has good reduction,
there exists a good prime `q > 5`, `q ∉ S_bad`, at which `E` has good ordinary reduction. -/
lemma exists_good_ordinary_prime_notMem (S_bad : Finset ℕ)
    (hgood_out : ∀ p : ℕ, p.Prime → p ∉ S_bad → E.HasGoodReductionAt p) :
    ∃ (q : ℕ) (_ : Fact q.Prime), 5 < q ∧ q ∉ S_bad ∧ E.HasGoodReductionAt q ∧
      (((E.toWeierstrassCurve ℚ).baseChange ℚ_[q]).minimal 𝒪[ℚ_[q]]).HasGoodOrdinaryReduction
        𝒪[ℚ_[q]] q := by
  let W := E.toWeierstrassCurve ℚ
  have : W.IsElliptic := E.isElliptic_of_charZero
  let L := divisionField W 3
  have : FiniteDimensional ℚ L := finiteDimensional_divisionField W 3
  have : NumberField L := ⟨⟩
  have : IsGalois ℚ L := isGalois_divisionField W 3
  have hinf := NumberField.Chebotarev.infinite_frobeniusPrimeSet ℚ L (1 : ConjClasses (L ≃ₐ[ℚ] L))
  let S_excl : Set (HeightOneSpectrum (𝓞 ℚ)) :=
    {v | Ideal.absNorm v.asIdeal ≤ 5 ∨ Ideal.absNorm v.asIdeal ∈ S_bad}
  have hfin_excl : S_excl.Finite :=
    ((Set.finite_Iic 5).preimage Rat.HeightOneSpectrum.absNorm_asIdeal_injective.injOn).union
      (S_bad.finite_toSet.preimage Rat.HeightOneSpectrum.absNorm_asIdeal_injective.injOn)
  obtain ⟨v, hv_frob, hv_not⟩ := (hinf.sdiff hfin_excl).nonempty
  simp only [S_excl, Set.mem_ofPred_eq, not_or, not_le] at hv_not
  obtain ⟨hv_gt5, hv_bad⟩ := hv_not
  let q := Ideal.absNorm v.asIdeal
  have hq_prime : q.Prime := by
    rw [show q = Rat.HeightOneSpectrum.natGenerator v from Rat.HeightOneSpectrum.absNorm_asIdeal v]
    exact Rat.HeightOneSpectrum.prime_natGenerator v
  have hq_fact : Fact q.Prime := ⟨hq_prime⟩
  have hgood_q : E.HasGoodReductionAt q := hgood_out q hq_prime hv_bad
  have hq3 : ¬ q ∣ 3 := fun hd ↦ by have := Nat.le_of_dvd (by decide) hd; omega
  rw [ConjClasses.one_eq_mk_one] at hv_frob
  obtain ⟨Q_L, hQ_L⟩ := NumberField.Chebotarev.exists_isArithFrobAt_of_mem_frobeniusPrimeSet_mk hv_frob
  let Q : HeightOneSpectrum (𝓞 L) := ⟨Q_L.1, Q_L.2.1, Ideal.ne_bot_of_liesOver_of_ne_bot v.ne_bot Q_L.1⟩
  have : Q.asIdeal.LiesOver v.asIdeal := Q_L.2.2
  obtain ⟨b₃⟩ := WeierstrassCurve.nonempty_basis_torsionBy (W ⁄ (AlgebraicClosure ℚ)) 3 (by norm_num)
  have htr_mod3 : (E.frobeniusTrace q : ZMod 3) = 2 := by
    have h1 := (frobenius_charpoly_trace_det E 3 b₃ Q hQ_L hgood_q hq3).2.symm
    change (E.frobeniusTrace q : ZMod 3) = (1 : GL (Fin 2) (ZMod 3)).val.trace
    rw [h1]; simp [Matrix.trace]
  have htr_ne0 : E.frobeniusTrace q ≠ 0 := fun h0 ↦
    absurd (by simpa [h0] using htr_mod3) (by decide)
  have hhasse : (E.frobeniusTrace q) ^ 2 ≤ 4 * (q : ℤ) := by
    have hfb := (E.toWeierstrassCurve (ZMod q)).frobeniusTrace_sq_le_four_mul_card
    simpa [EllipticModelℤ.frobeniusTrace, hq_prime, hgood_q, Nat.card_zmod] using hfb
  have hndvd_q : ¬ (q : ℤ) ∣ E.frobeniusTrace q := by
    rintro ⟨k, hk⟩
    have hk_ne : k ≠ 0 := fun hk0 ↦ htr_ne0 (by simp [hk, hk0])
    have hk_sq : 1 ≤ k ^ 2 := by nlinarith [sq_abs k, Int.one_le_abs hk_ne]
    have hq_sq : (q : ℤ) ^ 2 ≤ (q : ℤ) ^ 2 * k ^ 2 := by nlinarith [sq_nonneg (q : ℤ)]
    have htr_sq : (E.frobeniusTrace q) ^ 2 = (q : ℤ) ^ 2 * k ^ 2 := by rw [hk]; ring
    nlinarith [show (5 : ℤ) < q from by exact_mod_cast hv_gt5]
  exact ⟨q, hq_fact, hv_gt5, hv_bad, hgood_q,
    hasGoodOrdinaryReduction_minimal_of_frobeniusTrace E q hgood_q hndvd_q⟩

end OrdinaryPrimeModel

end OrdinaryPrime

/-! ### Main Non-Split Cartan Exclusion Theorem -/

/-- If `E / ℚ` has `j(E) ∈ ℤ`, is non-CM, and `K / ℚ` is a quadratic field unramified outside
`S_bad` such that `a_p(E) = 0` for every good prime `p ∉ S_bad` inert in `K`, we derive a
contradiction by constructing a `Gal(ℚ̄/K)`-stable `q^n`-isogeny chain at an ordinary prime `q`. -/
theorem not_forall_inert_trace_zero
    (E : EllipticModelℤ)
    (hj : (E.toWeierstrassCurve ℚ).j.den = 1) (hncm : E.IsNonCM)
    (K : IntermediateField ℚ (AlgebraicClosure ℚ))
    [hK_fin : FiniteDimensional ℚ K] [NumberField K] [hK_gal : IsGalois ℚ K]
    (hK2 : Module.finrank ℚ K = 2)
    (S_bad : Finset ℕ)
    (hgood_out : ∀ p : ℕ, p.Prime → p ∉ S_bad → E.HasGoodReductionAt p)
    (hunr_K : ∀ (p : ℕ) [Fact p.Prime], p ∉ S_bad →
      ∀ (ι : AlgebraicClosure ℚ →ₐ[ℚ] AlgebraicClosure ℚ_[p])
        (σ : Field.absoluteGaloisGroup ℚ_[p]), σ ∈ TauCeti.inertiaSubgroup ℚ_[p] →
        ∀ x ∈ K, restrictAlgEquivFromLocal ι σ x = x)
    (hinert_tr : ∀ (v : HeightOneSpectrum (𝓞 ℚ)),
      Ideal.absNorm v.asIdeal ∉ S_bad →
      (∃ τ : K ≃ₐ[ℚ] K, τ ≠ 1 ∧
        v ∈ NumberField.Chebotarev.frobeniusPrimeSet ℚ K (ConjClasses.mk τ)) →
      E.frobeniusTrace (Ideal.absNorm v.asIdeal) = 0) :
    False := by
  let W := E.toWeierstrassCurve ℚ
  have : W.IsElliptic := E.isElliptic_of_charZero
  let Ω := AlgebraicClosure ℚ
  have hK_norm : Normal ℚ K := hK_gal.to_normal
  obtain ⟨q, hq_fact, hq5, hq_bad, hgood_q, hord_q⟩ :=
    exists_good_ordinary_prime_notMem E S_bad hgood_out
  have hq_prime : q.Prime := hq_fact.out
  have hq2 : q ≠ 2 := by omega
  obtain ⟨e_T⟩ := (W ⁄ Ω).nonempty_linearEquiv_tateModule (ℓ := q) (by simp [hq_prime.ne_zero])
  let ρT : (Ω ≃ₐ[ℚ] Ω) →* GL (Fin 2) ℤ_[q] := tateGalMat q e_T
  -- Step 1: Show tr(ρT σ) = 0 for every σ ∉ K.fixingSubgroup
  have htr_out : ∀ σ : Ω ≃ₐ[ℚ] Ω, σ ∉ K.fixingSubgroup → (ρT σ).val.trace = 0 := by
    intro σ hσ_not
    have hσ_res_K : σ.restrictNormal K ≠ 1 := fun h1 ↦ hσ_not <|
      (IntermediateField.mem_fixingSubgroup_iff K σ).mpr fun x hx ↦ by
        have h := AlgEquiv.restrictNormal_commutes σ K ⟨x, hx⟩
        rw [h1, AlgEquiv.one_apply] at h
        exact h.symm
    suffices hmod : ∀ n : ℕ, 1 ≤ n → PadicInt.toZModPow n (ρT σ).val.trace = 0 by
      have hnorm (n : ℕ) : ‖(ρT σ).val.trace‖ ≤ ((q : ℝ)⁻¹) ^ n := by
        rcases eq_or_ne n 0 with rfl | hn
        · simpa using PadicInt.norm_le_one _
        · have hker : (ρT σ).val.trace ∈ Ideal.span {((q : ℤ_[q]) ^ n)} := by
            rw [← PadicInt.ker_toZModPow]; exact hmod n (Nat.one_le_iff_ne_zero.mpr hn)
          obtain ⟨c, hc⟩ := Ideal.mem_span_singleton.mp hker
          rw [hc, norm_mul, norm_pow, PadicInt.norm_p]
          exact mul_le_of_le_one_right (by positivity) (PadicInt.norm_le_one _)
      by_contra hnz
      have htend : Filter.Tendsto (fun n : ℕ ↦ ((q : ℝ)⁻¹) ^ n) Filter.atTop (𝓝 0) :=
        tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity)
          (inv_lt_one_of_one_lt₀ (by exact_mod_cast hq_prime.one_lt))
      obtain ⟨n, hn⟩ := (htend.eventually (gt_mem_nhds (norm_pos_iff.mpr hnz))).exists
      linarith [hnorm n]
    intro n _hn1
    have : NeZero n := ⟨by omega⟩
    let M := q ^ n
    have : NeZero M := ⟨pow_ne_zero n hq_prime.ne_zero⟩
    let D_M := divisionField W M
    have : FiniteDimensional ℚ D_M := finiteDimensional_divisionField W M
    have : IsGalois ℚ D_M := isGalois_divisionField W M
    let L_n : IntermediateField ℚ Ω := K ⊔ D_M
    have : FiniteDimensional ℚ L_n := IntermediateField.finiteDimensional_sup K D_M
    have : NumberField L_n := ⟨⟩
    have : Normal ℚ L_n := by have := hK_norm; have := normal_divisionField W M; infer_instance
    have : IsGalois ℚ L_n := ⟨⟩
    let σ_L : L_n ≃ₐ[ℚ] L_n := σ.restrictNormal L_n
    have hinf := NumberField.Chebotarev.infinite_frobeniusPrimeSet ℚ L_n (ConjClasses.mk σ_L)
    let S_excl : Set (HeightOneSpectrum (𝓞 ℚ)) :=
      {v | Ideal.absNorm v.asIdeal ∈ S_bad ∨ Ideal.absNorm v.asIdeal = q}
    have hfin_excl : S_excl.Finite :=
      (S_bad.finite_toSet.preimage Rat.HeightOneSpectrum.absNorm_asIdeal_injective.injOn).union
        ((Set.finite_singleton q).preimage Rat.HeightOneSpectrum.absNorm_asIdeal_injective.injOn)
    obtain ⟨v, hv_L, hv_not⟩ := (hinf.sdiff hfin_excl).nonempty
    simp only [S_excl, Set.mem_ofPred_eq, not_or] at hv_not
    obtain ⟨hv_bad, hv_ne_q⟩ := hv_not
    let p := Ideal.absNorm v.asIdeal
    have hp_prime : p.Prime := by
      rw [show p = Rat.HeightOneSpectrum.natGenerator v from Rat.HeightOneSpectrum.absNorm_asIdeal v]
      exact Rat.HeightOneSpectrum.prime_natGenerator v
    have hgood_p : E.HasGoodReductionAt p := hgood_out p hp_prime hv_bad
    have hpM : ¬ p ∣ M := fun hd ↦ hv_ne_q
      ((Nat.prime_dvd_prime_iff_eq hp_prime hq_prime).mp (hp_prime.dvd_of_dvd_pow hd))
    have hres_sub : ∀ (F : IntermediateField ℚ Ω) [FiniteDimensional ℚ F] [NumberField F]
        [IsGalois ℚ F], F ≤ L_n →
        v ∈ NumberField.Chebotarev.frobeniusPrimeSet ℚ F (ConjClasses.mk (σ.restrictNormal F)) :=
      fun F _ _ _ hFL ↦ by
        let : Algebra F L_n := RingHom.toAlgebra (IntermediateField.inclusion hFL).toRingHom
        have : IsScalarTower ℚ F L_n := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
        have hres_eq : AlgEquiv.restrictNormalHom F σ_L = σ.restrictNormal F := by
          ext x
          exact ((congrArg L_n.val (AlgEquiv.restrictNormal_commutes σ_L F x)).trans
            (AlgEquiv.restrictNormal_commutes σ L_n (IntermediateField.inclusion hFL x))).trans
            (AlgEquiv.restrictNormal_commutes σ F x).symm
        simpa [hres_eq] using NumberField.Chebotarev.frobeniusPrimeSet_subset_map_restrictNormalHom
          (K := ℚ) (L := L_n) (M := F) (ConjClasses.mk σ_L) hv_L
    have htr_p : E.frobeniusTrace p = 0 :=
      hinert_tr v hv_bad ⟨σ.restrictNormal K, hσ_res_K, hres_sub K le_sup_left⟩
    obtain ⟨Q_D, hQ_D⟩ := NumberField.Chebotarev.exists_isArithFrobAt_of_mem_frobeniusPrimeSet_mk
      (hres_sub D_M le_sup_right)
    let Q : HeightOneSpectrum (𝓞 D_M) := ⟨Q_D.1, Q_D.2.1, Ideal.ne_bot_of_liesOver_of_ne_bot v.ne_bot Q_D.1⟩
    have : Q.asIdeal.LiesOver v.asIdeal := Q_D.2.2
    have hfc := frobenius_charpoly_trace_det E M (tateQuotBasis q e_T n M rfl) Q hQ_D hgood_p hpM
    have htr_DM : (galRepGL W M (tateQuotBasis q e_T n M rfl) σ).val.trace = 0 := by
      rw [galRepGL_eq_divisionFieldRepGL_comp,
        show (restrictToDivisionField W M σ) = σ.restrictNormal D_M from rfl]
      exact hfc.2.trans (by rw [htr_p, Int.cast_zero])
    rw [← tateGalMat_map q e_T n M rfl (PadicInt.toZModPow n) (fun x ↦ by simp [ZMod.castHom_apply]) σ]
      at htr_DM
    simpa [Matrix.trace, Matrix.diag_apply] using htr_DM
  -- Step 2: Obtain σ₀ ∈ I_q ≤ K.fixingSubgroup with distinct eigenvalues mod q
  let ι_q : Ω →ₐ[ℚ] AlgebraicClosure ℚ_[q] := IsAlgClosed.lift
  obtain ⟨τ₀, hτ₀_in, hτ₀_val⟩ := surjective_localCyclotomicCharacter_on_inertia q (-1 : ℤ_[q]ˣ)
  have h1_ne_neg1 : (-1 : ZMod q) ≠ 1 := fun h0 ↦ by
    have hd := (ZMod.natCast_eq_zero_iff 2 q).mp (by linear_combination -h0 : (2 : ZMod q) = 0)
    have := Nat.le_of_dvd (by decide) hd; omega
  let σ₀ : Ω ≃ₐ[ℚ] Ω := restrictAlgEquivFromLocal ι_q τ₀
  have hσ₀_in : σ₀ ∈ K.fixingSubgroup :=
    (IntermediateField.mem_fixingSubgroup_iff K σ₀).mpr (hunr_K q hq_bad ι_q τ₀ hτ₀_in)
  let b1 := tateQuotBasis q e_T 1 q (pow_one q).symm
  obtain ⟨g_q, hg_q⟩ := ordinary_inertia_upper_triangular W q ι_q hord_q b1
  obtain ⟨h10, h11, h00⟩ := hg_q τ₀ hτ₀_in
  let U_q := g_q * (localGalRepGL W q b1 ι_q τ₀) * g_q⁻¹
  have hτ₀_mod : PadicInt.toZMod ((TauCeti.localCyclotomicCharacter q ℚ_[q] τ₀ : ℤ_[q])) = (-1 : ZMod q) := by
    rw [hτ₀_val]; simp
  have hU_tr : U_q.val.trace = (-1 : ZMod q) + 1 := by
    simp only [U_q, Matrix.trace, Matrix.diag_apply, Fin.sum_univ_two, h00, h11, hτ₀_mod]
  have hU_det : U_q.val.det = (-1 : ZMod q) := by
    rw [Matrix.det_fin_two, h00, h11, h10, hτ₀_mod]; ring
  have hmap_zmod := tateGalMat_map q e_T 1 q (pow_one q).symm PadicInt.toZMod
    (fun x ↦ (castHom_toZModPow_one x).symm) σ₀
  have hmod_tr : PadicInt.toZMod (ρT σ₀).val.trace = (-1 : ZMod q) + 1 := by
    have htr_conj : U_q.val.trace = (galRepGL W q b1 σ₀).val.trace := by
      change (g_q.val * (localGalRepGL W q b1 ι_q τ₀).val * g_q⁻¹.val).trace = _
      rw [Matrix.trace_mul_comm, ← mul_assoc, Units.inv_mul, one_mul, localGalRepGL_apply]
    have hmap' : PadicInt.toZMod (ρT σ₀).val.trace = ((ρT σ₀).val.map PadicInt.toZMod).trace := by
      simp [Matrix.trace, Matrix.diag_apply]
    rw [hmap', congrArg Matrix.trace hmap_zmod, ← htr_conj, hU_tr]
  have hmod_det : PadicInt.toZMod (ρT σ₀).val.det = (-1 : ZMod q) := by
    have hdet_conj : U_q.val.det = (galRepGL W q b1 σ₀).val.det := by
      change (g_q.val * (localGalRepGL W q b1 ι_q τ₀).val * g_q⁻¹.val).det = _
      rw [Matrix.det_mul, Matrix.det_mul, mul_right_comm, ← Matrix.det_mul, Units.mul_inv,
        Matrix.det_one, one_mul, localGalRepGL_apply]
    have hmap' : PadicInt.toZMod (ρT σ₀).val.det = ((ρT σ₀).val.map PadicInt.toZMod).det := by
      rw [← RingHom.mapMatrix_apply, RingHom.map_det]
    rw [hmap', congrArg Matrix.det hmap_zmod, ← hdet_conj, hU_det]
  obtain ⟨α, β, hαβ, hsum, hprod⟩ :=
    exists_distinct_roots_of_mod_p_roots (ρT σ₀).val h1_ne_neg1 hmod_tr hmod_det
  -- Step 3: Pick g₀ ∉ K.fixingSubgroup and apply 2×2 Matrix Algebra Lemma over ℚ_[q]
  have hex_g₀ : ∃ g₀ : Ω ≃ₐ[ℚ] Ω, g₀ ∉ K.fixingSubgroup := by
    have hne : Nontrivial (K ≃ₐ[ℚ] K) := Finite.one_lt_card_iff_nontrivial.mp
      (by rw [IsGalois.card_aut_eq_finrank, hK2]; decide)
    obtain ⟨τ, hτ_ne⟩ := exists_ne (1 : K ≃ₐ[ℚ] K)
    obtain ⟨x, hx⟩ : ∃ x : K, τ x ≠ x := by
      by_contra hall; push Not at hall; exact hτ_ne (AlgEquiv.ext hall)
    obtain ⟨g₀, hg₀_hom⟩ := exists_algHom_comp_eq_of_isAlgClosed K.val (K.val.comp τ.toAlgHom)
    refine ⟨g₀, fun hmem ↦ hx (Subtype.ext ?_)⟩
    have h1 := AlgHom.congr_fun hg₀_hom x
    change g₀ x.1 = (τ x : Ω) at h1
    rw [(IntermediateField.mem_fixingSubgroup_iff K g₀).mp hmem x.1 x.2] at h1
    exact h1.symm
  obtain ⟨g₀, hg₀⟩ := hex_g₀
  let ι_p : ℤ_[q] →+* ℚ_[q] := algebraMap ℤ_[q] ℚ_[q]
  let ρQ : (Ω ≃ₐ[ℚ] Ω) →* GL (Fin 2) ℚ_[q] := (Matrix.GeneralLinearGroup.map ι_p).comp ρT
  have htr₀_Q : (ρQ σ₀).val.trace = (α : ℚ_[q]) + (β : ℚ_[q]) := by
    simpa [ρQ, ι_p, Matrix.trace, Matrix.diag_apply, map_sum] using (congrArg ι_p hsum).symm
  have hdet₀_Q : (ρQ σ₀).val.det = (α : ℚ_[q]) * (β : ℚ_[q]) := by
    simpa [ρQ, ι_p, RingHom.map_det] using (congrArg ι_p hprod).symm
  have htr_out_Q : ∀ g : Ω ≃ₐ[ℚ] Ω, g ∉ K.fixingSubgroup → (ρQ g).val.trace = 0 := fun g hg ↦ by
    simpa [ρQ, ι_p, Matrix.trace, Matrix.diag_apply, map_sum] using congrArg ι_p (htr_out g hg)
  obtain ⟨v, hv_ne, hv_eig⟩ := exists_common_eigenvector_of_trace_zero_outside
    K.fixingSubgroup ρQ hσ₀_in hg₀ (fun h ↦ hαβ (Subtype.ext h)) htr₀_Q hdet₀_Q htr_out_Q
  -- Step 4: Scale v to a primitive vector w : Fin 2 → ℤ_[q] with w 0 = 1 ∨ w 1 = 1
  have hv_case : ∃ i₀ : Fin 2, v i₀ ≠ 0 ∧ ‖v (1 - i₀)‖ ≤ ‖v i₀‖ := by
    by_cases h01 : ‖v 1‖ ≤ ‖v 0‖
    · refine ⟨0, fun hv0 ↦ hv_ne (funext fun j ↦ ?_), h01⟩
      fin_cases j
      · exact hv0
      · exact norm_le_zero_iff.mp (by rwa [hv0, norm_zero] at h01)
    · exact ⟨1, fun hv1 ↦ h01 (by simp [hv1]), by simpa using le_of_not_ge h01⟩
  obtain ⟨i₀, hvi₀, hnorm_le⟩ := hv_case
  let u_vec : Fin 2 → ℚ_[q] := fun i ↦ v i / v i₀
  have hu_le : ∀ i : Fin 2, ‖u_vec i‖ ≤ 1 := fun i ↦ by
    by_cases hi : i = i₀
    · subst hi; simp [u_vec, div_self hvi₀]
    · have hi_eq : 1 - i₀ = i := by fin_cases i <;> fin_cases i₀ <;> first | exact absurd rfl hi | rfl
      rw [← hi_eq]; dsimp only [u_vec]
      rwa [norm_div, div_le_one (norm_pos_iff.mpr hvi₀)]
  let w : Fin 2 → ℤ_[q] := fun i ↦ ⟨u_vec i, hu_le i⟩
  have hw_i₀ : w i₀ = 1 := Subtype.ext (div_self hvi₀)
  have hw_stab : ∀ σ : AlgebraicClosure ℚ ≃ₐ[K] AlgebraicClosure ℚ,
      ∃ c : ℤ_[q], (ρT (σ.restrictScalars ℚ)).val *ᵥ w = c • w := fun σ ↦ by
    let σℚ := σ.restrictScalars ℚ
    obtain ⟨cQ, hcQ⟩ := hv_eig σℚ ((IntermediateField.mem_fixingSubgroup_iff K σℚ).mpr fun x hx ↦ σ.commutes ⟨x, hx⟩)
    have hmul_u : (ρQ σℚ).val *ᵥ u_vec = cQ • u_vec := by
      have : u_vec = (v i₀)⁻¹ • v := by ext j; simp [u_vec, div_eq_inv_mul]
      rw [this, Matrix.mulVec_smul, hcQ, smul_comm]
    have hcoe_mulVec (M : Matrix (Fin 2) (Fin 2) ℤ_[q]) (z : Fin 2 → ℤ_[q]) (i : Fin 2) :
        ((M *ᵥ z) i : ℚ_[q]) = ((M.map ι_p) *ᵥ (fun j ↦ (z j : ℚ_[q]))) i := by
      simp [ι_p, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    let c : ℤ_[q] := ((ρT σℚ).val *ᵥ w) i₀
    have hc_eq : (c : ℚ_[q]) = cQ := by
      have hi₀ := congrFun hmul_u i₀
      rw [Pi.smul_apply, smul_eq_mul, show u_vec i₀ = 1 from div_self hvi₀, mul_one] at hi₀
      exact (hcoe_mulVec (ρT σℚ).val w i₀).trans hi₀
    refine ⟨c, funext fun i ↦ Subtype.ext ?_⟩
    have hi := congrFun hmul_u i
    exact (hcoe_mulVec (ρT σℚ).val w i).trans
      (hi.trans (by rw [Pi.smul_apply, smul_eq_mul, Pi.smul_apply, smul_eq_mul, PadicInt.coe_mul, hc_eq]))
  -- Step 5: Construct cyclic chain Φ i ≤ W[q^{i+1}] and apply Mode B
  let t : TauCeti.TateModule q (W ⁄ Ω).toAffine.Point := e_T.symm w
  let P_pt : ℕ → (W ⁄ Ω).toAffine.Point := fun i ↦ (TauCeti.TateModule.proj (i + 1) t).1
  let Φ : ℕ → AddSubgroup (W ⁄ Ω).toAffine.Point := fun i ↦ AddSubgroup.zmultiples (P_pt i)
  have hΦ_card : ∀ i, Nat.card (Φ i) = q ^ (i + 1) := fun i ↦ by
    have : NeZero (i + 1) := ⟨Nat.succ_ne_zero i⟩
    let bn := tateQuotBasis q e_T (i + 1) (q ^ (i + 1)) rfl
    have hPi_repr : bn.repr (TauCeti.TateModule.proj (i + 1) t) i₀ = 1 := by
      have hw_t : t = w 0 • e_T.symm (Pi.single 0 1) + w 1 • e_T.symm (Pi.single 1 1) :=
        e_T.injective (by ext j; fin_cases j <;> simp [t])
      have hproj_eq : TauCeti.TateModule.proj (i + 1) t =
          PadicInt.toZModPow (i + 1) (w 0) • bn 0 + PadicInt.toZModPow (i + 1) (w 1) • bn 1 := by
        conv_lhs => rw [hw_t]
        rw [map_add, TauCeti.TateModule.proj_smul, TauCeti.TateModule.proj_smul]
        congr 2 <;> exact Subtype.ext (tateQuotBasis_apply q e_T (i + 1) (q ^ (i + 1)) rfl _).symm
      rw [hproj_eq, map_add, map_smul, map_smul, Module.Basis.repr_self, Module.Basis.repr_self,
        Finsupp.coe_add, Pi.add_apply, Finsupp.smul_apply, Finsupp.smul_apply, smul_eq_mul, smul_eq_mul]
      fin_cases i₀
      · simp [show w 0 = 1 from hw_i₀]
      · simp [show w 1 = 1 from hw_i₀]
    have hord_dvd : q ^ (i + 1) ∣ addOrderOf (P_pt i) := by
      have hr := congrArg (fun x ↦ bn.repr x i₀)
        (Subtype.ext (addOrderOf_nsmul_eq_zero (x := P_pt i)) :
          addOrderOf (P_pt i) • TauCeti.TateModule.proj (i + 1) t = 0)
      simp only [map_nsmul, Finsupp.smul_apply, hPi_repr, nsmul_eq_mul, mul_one, map_zero,
        Finsupp.zero_apply] at hr
      have : NeZero (q ^ (i + 1)) := ⟨pow_ne_zero _ hq_prime.ne_zero⟩
      exact (ZMod.natCast_eq_zero_iff _ _).mp hr
    have hdvd_ord : addOrderOf (P_pt i) ∣ q ^ (i + 1) := addOrderOf_dvd_of_nsmul_eq_zero <| by
      rw [← natCast_zsmul]; exact (TauCeti.TateModule.proj (i + 1) t).2
    rw [Nat.card_zmultiples, Nat.dvd_antisymm hdvd_ord hord_dvd]
  have hΦ_mono : ∀ i, Φ i ≤ Φ (i + 1) := fun i ↦ AddSubgroup.zmultiples_le.mpr ⟨(q : ℤ), by
    simpa only [natCast_zsmul, TauCeti.tateModuleTransition_apply] using
      congrArg Subtype.val (TauCeti.TateModule.proj_succ t (i + 1))⟩
  have hΦ_stab : ∀ i (σ : Ω ≃ₐ[K] Ω) (P : (W ⁄ Ω).toAffine.Point),
      P ∈ Φ i → Affine.Point.map σ.toAlgHom P ∈ Φ i := fun i σ P hP ↦ by
    obtain ⟨k, rfl⟩ := AddSubgroup.mem_zmultiples_iff.mp hP
    obtain ⟨c, hc⟩ := hw_stab σ
    have hproj_eq : Affine.Point.map σ.toAlgHom (P_pt i) =
        ((PadicInt.toZModPow (i + 1) c).val : ℤ) • P_pt i := by
      have hmap_pt : Affine.Point.map σ.toAlgHom (P_pt i) =
          Affine.Point.map (σ.restrictScalars ℚ).toAlgHom (P_pt i) := by cases P_pt i <;> rfl
      have h1 : TauCeti.TateModule.proj (i + 1) (W.tateModuleGaloisRepresentation q (σ.restrictScalars ℚ) t) =
          TauCeti.TateModule.proj (i + 1) (c • t) := by
        congr 1
        let b := (Pi.basisFun ℤ_[q] (Fin 2)).map e_T.symm
        have hm := LinearMap.toMatrix_mulVec_repr b b
          (W.tateModuleGaloisRepresentation q (σ.restrictScalars ℚ)) t
        have hsum : W.tateModuleGaloisRepresentation q (σ.restrictScalars ℚ) t =
            e_T.symm ((ρT (σ.restrictScalars ℚ)).val *ᵥ w) := by
          apply b.repr.injective; ext r
          rw [← congrFun hm r, ← tateGalMat_eq_toMatrix]
          simp [b, Module.Basis.map_repr, t, ρT,
            show ⇑((Pi.basisFun ℤ_[q] (Fin 2)).repr w) = w from
              funext (Pi.basisFun_repr ℤ_[q] (Fin 2) w)]
        rw [hsum, hc, map_smul]
      have h2 := congrArg Subtype.val h1
      rw [W.coe_proj_tateModuleGaloisRepresentation, TauCeti.TateModule.proj_smul,
        TauCeti.TateModule.coe_zmod_smul, ← natCast_zsmul] at h2
      exact hmap_pt.trans h2
    rw [map_zsmul, hproj_eq, ← mul_zsmul]
    exact AddSubgroup.mem_zmultiples_iff.mpr ⟨k * (PadicInt.toZModPow (i + 1) c).val, rfl⟩
  have : ∀ i : ℕ, Finite (Φ i) := fun i ↦
    Nat.finite_of_card_ne_zero (by rw [hΦ_card]; exact pow_ne_zero _ hq_prime.ne_zero)
  exact not_infinite_prime_power_chain_isogenies_of_integral_j W hj hncm K q hq2 Φ
    hΦ_card hΦ_mono hΦ_stab

end Kummer.Serre
