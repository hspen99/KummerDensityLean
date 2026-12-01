/-
Copyright (c) 2026 Kummer Formalisation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Kummer.External
public import Kummer.Preliminaries.TwoDescentAndCM
public import Kummer.Schoof.ClassPolyBound
public import Kummer.Schoof.LiftModP
public import TauCeti.AlgebraicGeometry.EllipticCurve.PointCount
public import TauCeti.AlgebraicGeometry.EllipticCurve.HasseBound
public import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Differential
public import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Separability
public import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Factorisation
public import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.PointHom.Kernel
public import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Velu.Exhaustive
public import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.MulByInt.Hom
public import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.MulByInt.Kernel
public import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.MulByInt.Separability
public import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.MulByInt.IsSepClosed
public import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.MulByInt.Degree
public import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Frobenius.Trace
public import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Frobenius.Iteration
public import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Frobenius.Differential
public import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Hom.Basic
public import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Hom.Differential
public import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Hom.PointMap
public import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Hom.Ring
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Schoof's Uniform Exponent Lower Bound on Quadratic Twists

Formalises the proof of Schoof's discriminant / exponent lower bound (`[20, Cor. 2.4 & Thm. 1.1]`):
for any non-CM elliptic curve `E / ℚ`, there exist constants `C > 0` and `P₀` such that for all
primes `p ≥ P₀` of good reduction and every twist parameter `d ∈ 𝔽_p^×`,
```
exp(E_d(𝔽_p)) ≥ C √p log p / (log log p)².
```
This eliminates the external hypothesis `SchoofDiscriminantBound`.
-/

noncomputable section

public section

namespace Kummer

open WeierstrassCurve TauCeti TauCeti.Isogeny
open scoped Polynomial

/-! ## Section 1: Elementary Group Structure and Analytic Helpers -/

section GroupHelpers

variable {G : Type*} [AddCommGroup G] {d₁ d₂ : ℕ}
  (hd₁ : 0 < d₁) (hd₂ : 0 < d₂) (hdvd : d₁ ∣ d₂) (e : G ≃+ ZMod d₁ × ZMod d₂)
include hd₁ hd₂ hdvd e

private lemma exponent_of_equiv_prod_zmod :
    AddMonoid.exponent G = d₂ := by
  have : NeZero d₁ := ⟨hd₁.ne'⟩
  have : NeZero d₂ := ⟨hd₂.ne'⟩
  refine Nat.dvd_antisymm (AddMonoid.exponent_dvd_of_forall_nsmul_eq_zero fun g => e.injective (by
    rcases hdvd with ⟨k, hk⟩
    rw [map_nsmul, map_zero, Prod.smul_mk]
    ext
    · simp only [nsmul_eq_mul, Prod.fst_zero]
      rw [show (d₂ : ZMod d₁) = ((d₁ * k : ℕ) : ZMod d₁) from congrArg Nat.cast hk,
        Nat.cast_mul, ZMod.natCast_self, zero_mul, zero_mul]
    · simp [nsmul_eq_mul])) ?_
  have hx := AddMonoid.exponent_nsmul_eq_zero (e.symm ((0 : ZMod d₁), (1 : ZMod d₂)))
  have hx' : (AddMonoid.exponent G) • ((0 : ZMod d₁), (1 : ZMod d₂)) = 0 := by
    calc (AddMonoid.exponent G) • ((0 : ZMod d₁), (1 : ZMod d₂))
        = e ((AddMonoid.exponent G) • e.symm ((0 : ZMod d₁), (1 : ZMod d₂))) := by
            rw [map_nsmul, e.apply_symm_apply]
      _ = 0 := by rw [hx, map_zero]
  exact (ZMod.natCast_eq_zero_iff (AddMonoid.exponent G) d₂).mp
    (by simpa [nsmul_eq_mul] using congrArg Prod.snd hx')

private lemma sq_le_natCard_torsionBy_of_equiv_prod_zmod :
    d₁ ^ 2 ≤ Nat.card (AddSubgroup.torsionBy G (d₁ : ℤ)) := by
  have : NeZero d₁ := ⟨hd₁.ne'⟩
  have : NeZero d₂ := ⟨hd₂.ne'⟩
  have : Finite G := Finite.of_equiv _ e.symm.toEquiv
  let k : ℕ := d₂ / d₁
  have hk_mul : d₁ * k = d₂ := Nat.mul_div_cancel' hdvd
  have hk_pos : 0 < k := Nat.pos_of_ne_zero fun hk0 => by rw [hk0, mul_zero] at hk_mul; omega
  let f : Fin d₁ × Fin d₁ → AddSubgroup.torsionBy G (d₁ : ℤ) := fun p =>
    ⟨e.symm ((p.1.1 : ZMod d₁), ((k * p.2.1 : ℕ) : ZMod d₂)), by
      simp only [AddSubgroup.torsionBy, Submodule.mem_toAddSubgroup, Submodule.mem_torsionBy_iff]
      apply e.injective
      rw [map_zsmul, e.apply_symm_apply, map_zero, natCast_zsmul, Prod.smul_mk]
      ext <;> simp only [Prod.fst_zero, Prod.snd_zero, nsmul_eq_mul, ZMod.natCast_self, zero_mul]
      rw [← Nat.cast_mul, show d₁ * (k * p.2.1) = d₂ * p.2.1 by rw [← mul_assoc, hk_mul],
        Nat.cast_mul, ZMod.natCast_self, zero_mul]⟩
  have hf_inj : Function.Injective f := fun p q hpq => by
    have hval := congrArg (fun x => e x.1) hpq
    dsimp [f] at hval
    rw [e.apply_symm_apply, e.apply_symm_apply] at hval
    have h1 := congrArg ZMod.val (congrArg Prod.fst hval)
    have h2 := congrArg ZMod.val (congrArg Prod.snd hval)
    rw [ZMod.val_natCast_of_lt p.1.2, ZMod.val_natCast_of_lt q.1.2] at h1
    rw [ZMod.val_natCast_of_lt ((Nat.mul_lt_mul_of_pos_left p.2.2 hk_pos).trans_eq
        (hk_mul ▸ mul_comm _ _)),
      ZMod.val_natCast_of_lt ((Nat.mul_lt_mul_of_pos_left q.2.2 hk_pos).trans_eq
        (hk_mul ▸ mul_comm _ _))] at h2
    exact Prod.ext (Fin.ext h1) (Fin.ext (Nat.eq_of_mul_eq_mul_left hk_pos h2))
  simpa only [Nat.card_prod, Nat.card_fin, sq] using Nat.card_le_card_of_injective f hf_inj

end GroupHelpers

section AnalyticHelpers

private lemma not_both_isSquare_of_add_le_two {a b : ℕ} (ha : 1 ≤ a) (hab : a < b)
    (hba : b ≤ a + 2) : ¬ (IsSquare a ∧ IsSquare b) := by
  rintro ⟨⟨u, rfl⟩, ⟨v, rfl⟩⟩
  have huv : u + 1 ≤ v := by nlinarith
  have hgap : (u + 1) * (u + 1) ≤ v * v := Nat.mul_le_mul huv huv
  nlinarith

private lemma real_log_le_sqrt_of_ge_1000 {p : ℕ} (hp : 1000 ≤ p) :
    Real.log p ≤ Real.sqrt p := by
  let u : ℝ := Real.sqrt (Real.sqrt p)
  have hp_real : (1000 : ℝ) ≤ p := by exact_mod_cast hp
  have hsqrt_pos : 0 < Real.sqrt p := Real.sqrt_pos.mpr (by linarith)
  have hu_fourth : u ^ 4 = p := by
    calc u ^ 4 = (u ^ 2) ^ 2 := by ring
      _ = (Real.sqrt p) ^ 2 := by rw [Real.sq_sqrt hsqrt_pos.le]
      _ = p := Real.sq_sqrt (by linarith)
  have hu_pos : 0 < u := Real.sqrt_pos.mpr hsqrt_pos
  have hu_ge4 : 4 ≤ u := by
    by_contra! hlt
    have h4 : u ^ 4 < (4 : ℝ) ^ 4 := pow_lt_pow_left₀ hlt hu_pos.le (by decide)
    linarith [show (4 : ℝ) ^ 4 = 256 by norm_num]
  have hlog_u := Real.log_le_sub_one_of_pos hu_pos
  have hlog_p : Real.log p = 4 * Real.log u := by rw [← hu_fourth, Real.log_pow]; norm_num
  have h4u : 4 * (u - 1) ≤ u ^ 2 := by nlinarith
  linarith [Real.sq_sqrt hsqrt_pos.le]

private lemma one_lt_real_log_log_of_ge_1000 {p : ℕ} (hp : 1000 ≤ p) :
    1 < Real.log (Real.log p) := by
  have hp_real : (1000 : ℝ) ≤ p := by exact_mod_cast hp
  have hexp4 : Real.exp 4 < 100 := by
    have h1 : Real.exp 1 < 2.72 := Real.exp_one_lt_d9.trans (by norm_num)
    rw [show Real.exp 4 = Real.exp 1 ^ 4 by rw [← Real.exp_nat_mul]; norm_num]
    calc Real.exp 1 ^ 4 < (2.72 : ℝ) ^ 4 := by gcongr
      _ < 100 := by norm_num
  have hlogp_ge4 : 4 ≤ Real.log p := (Real.le_log_iff_exp_le (by linarith)).mpr (by linarith)
  have h4gt : Real.exp 1 < 4 := Real.exp_one_lt_d9.trans (by norm_num)
  exact (Real.lt_log_iff_exp_lt (by linarith)).mpr (by linarith)

end AnalyticHelpers

/-! ## Section 2: Geometric Isogeny Step over `𝔽_p̄` -/

section IsogenyStep

open scoped Classical

private lemma surjective_of_injective_of_le_card {α β : Type*} [Finite β]
    (f : α → β) (hf : Function.Injective f) (hcard : Nat.card β ≤ Nat.card α) :
    Function.Surjective f := by
  have : Finite α := Finite.of_injective f hf
  let _ := Fintype.ofFinite α
  let _ := Fintype.ofFinite β
  have hft : Fintype.card β ≤ Fintype.card α := by simpa only [← Nat.card_eq_fintype_card] using hcard
  exact ((Fintype.bijective_iff_injective_and_card f).mpr
    ⟨hf, le_antisymm (Fintype.card_le_of_injective f hf) hft⟩).2

private lemma pullback_baseChangeFrobenius_add_zsmul_id_ne_zero {p : ℕ} [Fact p.Prime]
    (W : WeierstrassCurve (ZMod p)) [W.IsElliptic] (c : ℤ)
    (hc : ((c : ℤ) : AlgebraicClosure (ZMod p)) ≠ 0) :
    (Hom.ofIsogeny (baseChangeFrobenius (AlgebraicClosure (ZMod p)) W) +
      c • Hom.id (W.baseChange (AlgebraicClosure (ZMod p))).toAffine).pullbackDifferential
        (Affine.invariantDifferential (W.baseChange (AlgebraicClosure (ZMod p))).toAffine) ≠ 0 := by
  let k := AlgebraicClosure (ZMod p)
  let W₀ := (W.baseChange k).toAffine
  have hpull_π : (Hom.ofIsogeny (baseChangeFrobenius k W)).pullbackDifferential
      (Affine.invariantDifferential W₀) = 0 := by
    rw [Hom.pullbackDifferential_ofIsogeny]
    exact pullbackDifferential_baseChangeFrobenius_invariantDifferential (K := k) W.toAffine
  rw [Hom.pullbackDifferential_add_invariantDifferential, hpull_π, zero_add,
    Hom.pullbackDifferential_zsmul_id_invariantDifferential, ← Int.cast_smul_eq_zsmul k]
  exact smul_ne_zero hc (Affine.invariantDifferential_ne_zero W₀)

private lemma schoof_trace_and_d1_bounds {p : ℕ} [Fact p.Prime] (hp1000 : 1000 ≤ p)
    (W : WeierstrassCurve (ZMod p)) [W.IsElliptic] {d₁ d₂ : ℕ} (hd₁_pos : 0 < d₁)
    (hd₂_pos : 0 < d₂) (hd_dvd : d₁ ∣ d₂) (hcard_W : Nat.card W.toAffine.Point = d₁ * d₂)
    (hm_lt : (d₂ : ℝ) < (p : ℝ) / 100) :
    (d₁ : ℤ) * d₂ = (p : ℤ) + 1 - W.frobeniusTrace ∧
      W.frobeniusTrace ^ 2 < 4 * (p : ℤ) ∧
      (p : ℝ) / 2 ≤ (d₁ : ℝ) * d₂ ∧
      50 < d₁ ∧ ¬ p ∣ d₁ := by
  let a : ℤ := W.frobeniusTrace
  have ha_card : (d₁ : ℤ) * d₂ = (p : ℤ) + 1 - a := by
    have htr := W.frobeniusTrace_eq_card_point (F := ZMod p)
    rw [Nat.card_zmod p, hcard_W] at htr
    change a = (p : ℤ) + 1 - ((d₁ * d₂ : ℕ) : ℤ) at htr
    push_cast at htr; linarith only [htr]
  have ha_sq_le : a ^ 2 ≤ 4 * (p : ℤ) := by
    simpa [a, Nat.card_zmod] using W.frobeniusTrace_sq_le_four_mul_card
  have ha_sq_lt : a ^ 2 < 4 * (p : ℤ) := lt_of_le_of_ne ha_sq_le fun heq => by
    have hp_int_prime : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp Fact.out
    rcases hp_int_prime.dvd_of_dvd_pow ⟨4, (by linarith only [heq] : a ^ 2 = (p : ℤ) * 4)⟩ with ⟨r, hr⟩
    have hp_ne : (p : ℤ) ≠ 0 := by positivity
    have hmul : (p : ℤ) * r ^ 2 = 4 := by
      have h1 : (p : ℤ) * ((p : ℤ) * r ^ 2 - 4) = 0 := by rw [hr] at heq; linarith only [heq]
      linarith only [(mul_eq_zero.mp h1).resolve_left hp_ne]
    rcases eq_or_ne r 0 with rfl | hr_ne
    · norm_num at hmul
    · have hpZ : (1000 : ℤ) ≤ p := by exact_mod_cast hp1000
      nlinarith only [hmul, sq_pos_of_ne_zero hr_ne, hpZ]
  have hpZ : (1000 : ℤ) ≤ p := by exact_mod_cast hp1000
  have hp_real_le_2dm : (p : ℝ) / 2 ≤ (d₁ : ℝ) * d₂ := by
    have h2a_lt : 2 * a < (p : ℤ) := by nlinarith only [ha_sq_lt, hpZ]
    have hpm : (p : ℝ) ≤ 2 * ((d₁ : ℝ) * d₂) := by exact_mod_cast (by linarith only [ha_card, h2a_lt] :
      (p : ℤ) ≤ 2 * ((d₁ : ℤ) * d₂))
    linarith only [hpm]
  have hd₁_gt50 : 50 < d₁ := by
    have h50 : (50 : ℝ) < d₁ := by
      have hp_pos : (0 : ℝ) < p := by positivity
      nlinarith only [hm_lt, hp_real_le_2dm,
        (Nat.cast_nonneg d₂ : (0 : ℝ) ≤ d₂), (Nat.cast_nonneg d₁ : (0 : ℝ) ≤ d₁), hp_pos]
    exact_mod_cast h50
  have hd₁_lt_p : d₁ < p := by
    have ha_gt : -((p : ℤ) - 2) < a := by nlinarith only [ha_sq_lt, hpZ]
    have hprod_lt : d₁ * d₂ < 2 * p := by exact_mod_cast (by linarith only [ha_card, ha_gt] :
      (d₁ : ℤ) * d₂ < 2 * (p : ℤ))
    have hd₁_sq_lt := (Nat.mul_le_mul_left d₁ (Nat.le_of_dvd hd₂_pos hd_dvd)).trans_lt hprod_lt
    nlinarith only [hd₁_sq_lt, hp1000]
  exact ⟨ha_card, ha_sq_lt, hp_real_le_2dm, hd₁_gt50, Nat.not_dvd_of_pos_of_lt hd₁_pos hd₁_lt_p⟩

private lemma exists_alpha_of_torsion_emb {p : ℕ} [Fact p.Prime]
    (W : WeierstrassCurve (ZMod p)) [W.IsElliptic] {d₁ d₂ : ℕ} (hd₁_pos : 0 < d₁)
    (hd₂_pos : 0 < d₂) (hd_dvd : d₁ ∣ d₂) (eW : W.toAffine.Point ≃+ ZMod d₁ × ZMod d₂)
    (ha_card : (d₁ : ℤ) * d₂ = (p : ℤ) + 1 - W.frobeniusTrace) (hp_ndvd_d₁ : ¬ p ∣ d₁) :
    ∃ α : Hom (W.baseChange (AlgebraicClosure (ZMod p))).toAffine
        (W.baseChange (AlgebraicClosure (ZMod p))).toAffine,
      (d₁ : ℤ) • α = Hom.ofIsogeny (baseChangeFrobenius (AlgebraicClosure (ZMod p)) W) -
        Hom.id (W.baseChange (AlgebraicClosure (ZMod p))).toAffine := by
  let k := AlgebraicClosure (ZMod p)
  let W₀ : WeierstrassCurve.Affine k := (W.baseChange k).toAffine
  let π : Hom W₀ W₀ := Hom.ofIsogeny (baseChangeFrobenius k W)
  let φ : Hom W₀ W₀ := π - Hom.id W₀
  have hdeg_φ : (φ.degree : ℤ) = (d₁ : ℤ) * d₂ := by
    have h1 := Hom.degree_zsmul_ofIsogeny_baseChangeFrobenius_sub_zsmul_id_eq_frobeniusTrace
      (K := k) W 1 1
    rw [one_zsmul, one_zsmul, Nat.card_zmod p] at h1
    linarith only [h1, ha_card]
  have hφ_nz : φ ≠ 0 := fun h0 => by
    rw [h0, Hom.degree_zero] at hdeg_φ
    have : (0 : ℤ) < (d₁ : ℤ) * d₂ := by positivity
    omega
  let φ_iso : Isogeny W₀ W₀ := Hom.toIsogeny hφ_nz
  have hφ_pull_ne : φ_iso.pullbackDifferential (Affine.invariantDifferential W₀) ≠ 0 := by
    have hhom := pullback_baseChangeFrobenius_add_zsmul_id_ne_zero W (-1) (by norm_num)
    rw [show Hom.ofIsogeny (baseChangeFrobenius k W) + (-1 : ℤ) • Hom.id W₀ = φ by
      dsimp [φ, π]; abel] at hhom
    rwa [← Hom.pullbackDifferential_ofIsogeny φ_iso, Hom.ofIsogeny_toIsogeny hφ_nz]
  have : Algebra.IsSeparable φ_iso.fieldPullback.fieldRange W₀.FunctionField :=
    (φ_iso.isSeparable_iff_pullbackDifferential_ne_zero).mpr hφ_pull_ne
  have hd₁_nz : (d₁ : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr hd₁_pos.ne'
  have hd₁_k : ((d₁ : ℤ) : k) ≠ 0 := by
    have h1 : ((d₁ : ℤ) : ZMod p) ≠ 0 := fun h0 =>
      hp_ndvd_d₁ ((ZMod.natCast_eq_zero_iff d₁ p).mp (by simpa using h0))
    simpa [Int.cast_natCast] using (map_ne_zero (algebraMap (ZMod p) k)).mpr h1
  let md₁ : Isogeny W₀ W₀ := mulByIntIsogenyOfNeZero W₀ hd₁_nz
  have : Algebra.IsSeparable md₁.fieldPullback.fieldRange W₀.FunctionField :=
    (isSeparable_mulByIntIsogeny_iff W₀ _).mpr hd₁_k
  have hmd₁_card : Nat.card md₁.ker = md₁.degree := md₁.card_ker_eq_degree
  have hmd₁_card_eq : Nat.card md₁.ker = d₁ ^ 2 := hmd₁_card.trans (by simp [md₁])
  have : Finite md₁.ker := Nat.finite_of_card_ne_zero (by rw [hmd₁_card_eq]; positivity)
  let base : W₀.Point ≃+ (W₀ ⁄ k).toAffine.Point := Affine.Point.equivBaseChangeSelf W₀
  let ι₀ : W.toAffine.Point →+ W₀.Point :=
    (Affine.Point.baseChange (W' := W.toAffine) (ZMod p) k).comp
      (Affine.Point.equivBaseChangeSelf W.toAffine).toAddMonoidHom
  let emb : AddSubgroup.torsionBy W.toAffine.Point (d₁ : ℤ) → md₁.ker := fun P =>
    ⟨base (ι₀ P.1), by
      have hP2 := P.2
      simp only [AddSubgroup.torsionBy, Submodule.mem_toAddSubgroup, Submodule.mem_torsionBy_iff] at hP2
      rw [mem_ker_mulByIntIsogenyOfNeZero_iff W₀ hd₁_nz, ← map_zsmul, ← map_zsmul,
        hP2, map_zero, map_zero]⟩
  have hemb_inj : Function.Injective emb := fun _ _ hPQ => Subtype.ext
    (((Affine.Point.map_injective _).comp (Affine.Point.equivBaseChangeSelf W.toAffine).injective)
      (base.injective (congrArg Subtype.val hPQ)))
  have hemb_surj := surjective_of_injective_of_le_card emb hemb_inj
    (hmd₁_card_eq.symm ▸ sq_le_natCard_torsionBy_of_equiv_prod_zmod hd₁_pos hd₂_pos hd_dvd eW)
  have hker_md₁_le_φ : md₁.ker ≤ φ_iso.ker := fun Q hQ => by
    obtain ⟨P, hPQ⟩ := hemb_surj ⟨Q, hQ⟩
    have hPQ' : base (ι₀ P.1) = Q := congrArg Subtype.val hPQ
    rw [← hPQ', mem_ker_iff_toPointHom_eq_zero,
      ← Hom.pointMap_ofIsogeny_eq_toPointHom φ_iso, Hom.ofIsogeny_toIsogeny hφ_nz]
    dsimp [φ]
    rw [Hom.sub_pointMap, Hom.id_pointMap, sub_eq_zero]
    have hfix : (π ^ 1).pointMap (ι₀ P.1) = ι₀ P.1 := by
      rw [Hom.pow_ofIsogeny_baseChangeFrobenius_pointMap_eq_self_iff]
      simp only [pow_one, Nat.card_zmod p]
      have hx : (ι₀ P.1).xCoord = algebraMap (ZMod p) k P.1.xCoord := by
        dsimp [ι₀]; rw [Affine.Point.xCoord_map, Affine.Point.xCoord_equivBaseChangeSelf]; rfl
      have hy : (ι₀ P.1).yCoord = algebraMap (ZMod p) k P.1.yCoord := by
        dsimp [ι₀]; rw [Affine.Point.yCoord_map, Affine.Point.yCoord_equivBaseChangeSelf]; rfl
      rw [hx, hy, ← map_pow, ← map_pow, ZMod.pow_card P.1.xCoord, ZMod.pow_card P.1.yCoord]
      exact ⟨rfl, rfl⟩
    simpa [pow_one] using hfix
  obtain ⟨α_iso, hα_comp, -⟩ :=
    (existsUnique_comp_eq_iff_ker_le (W₁ := W₀) hmd₁_card φ_iso).mpr hker_md₁_le_φ
  refine ⟨Hom.ofIsogeny α_iso, ?_⟩
  have h1 := congrArg Hom.ofIsogeny hα_comp
  rwa [← Hom.ofIsogeny_comp_ofIsogeny, ofIsogeny_mulByIntIsogeny W₀ _, Hom.comp_zsmul,
    Hom.comp_id, Hom.ofIsogeny_toIsogeny hφ_nz] at h1

private lemma exists_nonSquare_separable_end {p : ℕ} [Fact p.Prime]
    (W : WeierstrassCurve (ZMod p)) [W.IsElliptic] {d₁ d₂ : ℕ} (hd₁_gt50 : 50 < d₁)
    (hp_ndvd_d₁ : ¬ p ∣ d₁) (ha_card : (d₁ : ℤ) * d₂ = (p : ℤ) + 1 - W.frobeniusTrace)
    (ha_sq_lt : W.frobeniusTrace ^ 2 < 4 * (p : ℤ))
    (α : Hom (W.baseChange (AlgebraicClosure (ZMod p))).toAffine
      (W.baseChange (AlgebraicClosure (ZMod p))).toAffine)
    (hd₁_smul_α : (d₁ : ℤ) • α =
      Hom.ofIsogeny (baseChangeFrobenius (AlgebraicClosure (ZMod p)) W) -
        Hom.id (W.baseChange (AlgebraicClosure (ZMod p))).toAffine) :
    ∃ (β : Hom (W.baseChange (AlgebraicClosure (ZMod p))).toAffine
        (W.baseChange (AlgebraicClosure (ZMod p))).toAffine)
      (hβ_nz : β ≠ 0) (Δ_α : ℤ),
      0 < Δ_α ∧ (d₁ : ℤ) ^ 2 * Δ_α = 4 * (p : ℤ) - W.frobeniusTrace ^ 2 ∧
      1 ≤ β.degree ∧ (β.degree : ℤ) ≤ Δ_α ∧ ¬ IsSquare β.degree ∧ ¬ p ∣ β.degree ∧
      Algebra.IsSeparable (Hom.toIsogeny hβ_nz).fieldPullback.fieldRange
        (W.baseChange (AlgebraicClosure (ZMod p))).toAffine.FunctionField := by
  let k := AlgebraicClosure (ZMod p)
  let W₀ : WeierstrassCurve.Affine k := (W.baseChange k).toAffine
  let π : Hom W₀ W₀ := Hom.ofIsogeny (baseChangeFrobenius k W)
  let a : ℤ := W.frobeniusTrace
  have hd₁_pos : 0 < d₁ := by omega
  have hd₁_nz : (d₁ : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr hd₁_pos.ne'
  have hdeg_form_pre : ∀ s : ℤ, (d₁ : ℤ) ^ 2 * ((α + s • Hom.id W₀).degree : ℤ) =
      (d₁ : ℤ) * d₂ + (a - 2) * (d₁ : ℤ) * s + (d₁ : ℤ) ^ 2 * s ^ 2 := fun s => by
    have hsm : (d₁ : ℤ) • (α + s • Hom.id W₀) =
        (1 : ℤ) • π - (1 - (d₁ : ℤ) * s) • Hom.id W₀ := by
      rw [smul_add, hd₁_smul_α, smul_smul, one_zsmul, sub_smul, one_zsmul]; abel
    have hL : (((d₁ : ℤ) • (α + s • Hom.id W₀)).degree : ℤ) =
        (d₁ : ℤ) ^ 2 * ((α + s • Hom.id W₀).degree : ℤ) := by
      have := Hom.degree_zsmul (d₁ : ℤ) (α + s • Hom.id W₀)
      rw [Int.natAbs_natCast] at this
      exact_mod_cast this
    have hR := Hom.degree_zsmul_ofIsogeny_baseChangeFrobenius_sub_zsmul_id_eq_frobeniusTrace
      (K := k) W 1 (1 - (d₁ : ℤ) * s)
    rw [Nat.card_zmod p] at hR
    have hdeg_eq := congrArg (fun x => (x.degree : ℤ)) hsm
    rw [hL] at hdeg_eq
    change _ = (((1 : ℤ) • Hom.ofIsogeny (baseChangeFrobenius k W) -
      (1 - (d₁ : ℤ) * s) • Hom.id (W.baseChange k).toAffine).degree : ℤ) at hdeg_eq
    rw [hR] at hdeg_eq
    rw [hdeg_eq, ha_card]
    dsimp [a]; ring
  let n_α : ℕ := α.degree
  have hn_α_rel : (d₁ : ℤ) * n_α = d₂ := by
    have h0 := hdeg_form_pre 0
    simp only [zero_smul, add_zero, mul_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow] at h0
    have h1 : (d₁ : ℤ) * ((d₁ : ℤ) * n_α - d₂) = 0 := by linarith only [h0]
    exact sub_eq_zero.mp ((mul_eq_zero.mp h1).resolve_left hd₁_nz)
  have hd1_sq : (d₁ : ℤ) ^ 2 * (n_α : ℤ) = (d₁ : ℤ) * d₂ := by
    calc (d₁ : ℤ) ^ 2 * (n_α : ℤ) = (d₁ : ℤ) * ((d₁ : ℤ) * n_α) := by ring
      _ = (d₁ : ℤ) * d₂ := by rw [hn_α_rel]
  let t : ℤ := ((α + Hom.id W₀).degree : ℤ) - (n_α : ℤ) - 1
  have ha2_eq : a - 2 = (d₁ : ℤ) * t := by
    have h1 := hdeg_form_pre 1; rw [one_zsmul] at h1
    have hmul : (d₁ : ℤ) * ((a - 2) - (d₁ : ℤ) * t) = 0 := by
      calc (d₁ : ℤ) * ((a - 2) - (d₁ : ℤ) * t)
          = (d₁ : ℤ) * d₂ + (a - 2) * (d₁ : ℤ) * 1 + (d₁ : ℤ) ^ 2 * 1 ^ 2 -
              (d₁ : ℤ) ^ 2 * ((α + Hom.id W₀).degree : ℤ) := by dsimp [t]; rw [← hd1_sq]; ring
        _ = 0 := by linarith only [h1]
    exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left hd₁_nz)
  have hdeg_form : ∀ s : ℤ, ((α + s • Hom.id W₀).degree : ℤ) = (n_α : ℤ) + t * s + s ^ 2 := fun s => by
    have hs := hdeg_form_pre s
    have hmul : (d₁ : ℤ) ^ 2 * (((α + s • Hom.id W₀).degree : ℤ) - ((n_α : ℤ) + t * s + s ^ 2)) = 0 := by
      calc (d₁ : ℤ) ^ 2 * (((α + s • Hom.id W₀).degree : ℤ) - ((n_α : ℤ) + t * s + s ^ 2))
          = (d₁ : ℤ) ^ 2 * ((α + s • Hom.id W₀).degree : ℤ) -
              ((d₁ : ℤ) * d₂ + (a - 2) * (d₁ : ℤ) * s + (d₁ : ℤ) ^ 2 * s ^ 2) := by
                rw [ha2_eq, ← hd1_sq]; ring
        _ = 0 := by linarith only [hs]
    exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left (pow_ne_zero 2 hd₁_nz))
  let Δ_α : ℤ := 4 * (n_α : ℤ) - t ^ 2
  have hΔ_α_rel : (d₁ : ℤ) ^ 2 * Δ_α = 4 * (p : ℤ) - a ^ 2 := by
    calc (d₁ : ℤ) ^ 2 * Δ_α = 4 * ((d₁ : ℤ) ^ 2 * (n_α : ℤ)) - ((d₁ : ℤ) * t) ^ 2 := by dsimp [Δ_α]; ring
      _ = 4 * ((d₁ : ℤ) * d₂) - (a - 2) ^ 2 := by rw [hd1_sq, ← ha2_eq]
      _ = 4 * ((p : ℤ) + 1 - a) - (a - 2) ^ 2 := by rw [ha_card]
      _ = 4 * (p : ℤ) - a ^ 2 := by ring
  have hΔ_α_pos : 0 < Δ_α :=
    pos_of_mul_pos_right (show 0 < (d₁ : ℤ) ^ 2 * Δ_α by linarith only [ha_sq_lt, hΔ_α_rel])
      (sq_nonneg _)
  have hΔ_α_lt_p : Δ_α < p := by
    have hd₁_sq_ge : (2601 : ℤ) ≤ (d₁ : ℤ) ^ 2 := by
      calc (2601 : ℤ) = 51 ^ 2 := by norm_num
        _ ≤ (d₁ : ℤ) ^ 2 := by gcongr; exact_mod_cast hd₁_gt50
    have h4p : (d₁ : ℤ) ^ 2 * Δ_α ≤ 4 * (p : ℤ) := by rw [hΔ_α_rel]; linarith only [sq_nonneg a]
    linarith only [mul_le_mul_of_nonneg_right hd₁_sq_ge hΔ_α_pos.le, h4p, hΔ_α_pos]
  let s₀ : ℤ := -(t / 2)
  have hmod_ge0 : 0 ≤ t % 2 := Int.emod_nonneg t (by decide)
  have hmod_lt2 : t % 2 < 2 := Int.emod_lt_of_pos t (by decide)
  have hfour_s₀ : 4 * ((α + s₀ • Hom.id W₀).degree : ℤ) = (t % 2) ^ 2 + Δ_α := by
    rw [hdeg_form s₀]
    have hlin : 2 * s₀ + t = t % 2 := by dsimp [s₀]; omega
    calc 4 * ((n_α : ℤ) + t * s₀ + s₀ ^ 2) = (2 * s₀ + t) ^ 2 + (4 * (n_α : ℤ) - t ^ 2) := by ring
      _ = (t % 2) ^ 2 + Δ_α := by rw [hlin]
  have hfour_s₁ : 4 * ((α + (s₀ + 1) • Hom.id W₀).degree : ℤ) = (t % 2 + 2) ^ 2 + Δ_α := by
    rw [hdeg_form (s₀ + 1)]
    have hlin : 2 * (s₀ + 1) + t = t % 2 + 2 := by dsimp [s₀]; omega
    calc 4 * ((n_α : ℤ) + t * (s₀ + 1) + (s₀ + 1) ^ 2)
        = (2 * (s₀ + 1) + t) ^ 2 + (4 * (n_α : ℤ) - t ^ 2) := by ring
      _ = (t % 2 + 2) ^ 2 + Δ_α := by rw [hlin]
  have hs₀_pos : 1 ≤ (α + s₀ • Hom.id W₀).degree := by
    have : (0 : ℤ) < 4 * ((α + s₀ • Hom.id W₀).degree : ℤ) := by
      nlinarith only [hfour_s₀, hΔ_α_pos, sq_nonneg (t % 2)]
    omega
  have hs₁_lt : (α + s₀ • Hom.id W₀).degree < (α + (s₀ + 1) • Hom.id W₀).degree := by
    have : 4 * ((α + s₀ • Hom.id W₀).degree : ℤ) < 4 * ((α + (s₀ + 1) • Hom.id W₀).degree : ℤ) := by
      nlinarith only [hfour_s₀, hfour_s₁, hmod_ge0]
    omega
  have hs₁_le_add2 : (α + (s₀ + 1) • Hom.id W₀).degree ≤ (α + s₀ • Hom.id W₀).degree + 2 := by
    have : 4 * ((α + (s₀ + 1) • Hom.id W₀).degree : ℤ) ≤
        4 * ((α + s₀ • Hom.id W₀).degree : ℤ) + 8 := by nlinarith only [hfour_s₀, hfour_s₁, hmod_lt2]
    omega
  have hs₀_le_Δ : ((α + s₀ • Hom.id W₀).degree : ℤ) ≤ Δ_α := by
    linarith only [hfour_s₀, (by nlinarith only [hmod_ge0, hmod_lt2] : (t % 2) ^ 2 ≤ 1), hΔ_α_pos]
  have hs₁_le_Δ : ((α + (s₀ + 1) • Hom.id W₀).degree : ℤ) ≤ Δ_α := by
    rcases (show t % 2 = 0 ∨ t % 2 = 1 by omega) with h0 | h1
    · rw [h0] at hfour_s₀ hfour_s₁; omega
    · rw [h1] at hfour_s₀ hfour_s₁; omega
  have hns_exists : ∃ s ∈ ({s₀, s₀ + 1} : Finset ℤ), ¬ IsSquare (α + s • Hom.id W₀).degree := by
    by_contra hAll; push Not at hAll
    exact not_both_isSquare_of_add_le_two hs₀_pos hs₁_lt hs₁_le_add2 ⟨hAll s₀ (by simp), hAll (s₀ + 1) (by simp)⟩
  obtain ⟨s, hs_mem, hβ_ns⟩ := hns_exists
  let β : Hom W₀ W₀ := α + s • Hom.id W₀
  have hβ_deg_pos : 1 ≤ β.degree := by
    rcases Finset.mem_insert.mp hs_mem with rfl | hs1
    · exact hs₀_pos
    · dsimp [β]; rw [Finset.mem_singleton.mp hs1]; omega
  have hβ_deg_le_Δ : (β.degree : ℤ) ≤ Δ_α := by
    rcases Finset.mem_insert.mp hs_mem with rfl | hs1
    · exact hs₀_le_Δ
    · dsimp [β]; rw [Finset.mem_singleton.mp hs1]; exact hs₁_le_Δ
  have hp_ndvd_β : ¬ p ∣ β.degree :=
    Nat.not_dvd_of_pos_of_lt hβ_deg_pos (by exact_mod_cast hβ_deg_le_Δ.trans_lt hΔ_α_lt_p)
  have hβ_nz : β ≠ 0 := fun h0 => by rw [h0, Hom.degree_zero] at hβ_deg_pos; omega
  have hp_ndvd_coeff : ¬ ((p : ℤ) ∣ 1 - (d₁ : ℤ) * s) := fun hdvd => by
    have h_eq : (d₁ : ℤ) ^ 2 * (β.degree : ℤ) =
        (p : ℤ) - a * (1 - (d₁ : ℤ) * s) + (1 - (d₁ : ℤ) * s) ^ 2 := by
      have h1 : (p : ℤ) - a * (1 - (d₁ : ℤ) * s) + (1 - (d₁ : ℤ) * s) ^ 2 =
          ((p : ℤ) + 1 - a) + (a - 2) * (d₁ : ℤ) * s + (d₁ : ℤ) ^ 2 * s ^ 2 := by ring
      rw [h1, ← ha_card]; exact hdeg_form_pre s
    have hp_dvd_lhs : (p : ℤ) ∣ (d₁ : ℤ) ^ 2 * (β.degree : ℤ) := by
      rw [h_eq]; exact dvd_add (dvd_sub dvd_rfl (dvd_mul_of_dvd_right hdvd a)) (dvd_pow hdvd two_ne_zero)
    have hp_int_prime : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp Fact.out
    rcases hp_int_prime.dvd_or_dvd hp_dvd_lhs with hd1_sq | hdeg_dvd
    · exact hp_ndvd_d₁ (Int.ofNat_dvd.mp (hp_int_prime.dvd_of_dvd_pow hd1_sq))
    · exact hp_ndvd_β (Int.ofNat_dvd.mp hdeg_dvd)
  have hcoeff_k_ne : (((d₁ : ℤ) * s - 1 : ℤ) : k) ≠ 0 := by
    have hnd : ¬ ((p : ℤ) ∣ (d₁ : ℤ) * s - 1) := fun hd =>
      hp_ndvd_coeff (by simpa only [neg_sub] using dvd_neg.mpr hd)
    have hZ : (((d₁ : ℤ) * s - 1 : ℤ) : ZMod p) ≠ 0 := fun h0 =>
      hnd ((ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp h0)
    rw [← map_intCast (algebraMap (ZMod p) k)]
    exact (map_ne_zero (algebraMap (ZMod p) k)).mpr hZ
  have hβ_pull_ne : (Hom.toIsogeny hβ_nz).pullbackDifferential (Affine.invariantDifferential W₀) ≠ 0 := by
    have hsm : (d₁ : ℤ) • β = π + ((d₁ : ℤ) * s - 1) • Hom.id W₀ := by
      dsimp [β]; rw [smul_add, hd₁_smul_α, smul_smul, sub_smul, one_zsmul]; abel
    have hpull_eq : (d₁ : ℤ) • β.pullbackDifferential (Affine.invariantDifferential W₀) =
        (π + ((d₁ : ℤ) * s - 1) • Hom.id W₀).pullbackDifferential
          (Affine.invariantDifferential W₀) := by
      rw [← Hom.pullbackDifferential_zsmul_invariantDifferential, hsm]
    have hβ_hom_ne : β.pullbackDifferential (Affine.invariantDifferential W₀) ≠ 0 := fun h0 => by
      rw [h0, smul_zero] at hpull_eq
      exact pullback_baseChangeFrobenius_add_zsmul_id_ne_zero W _ hcoeff_k_ne hpull_eq.symm
    rwa [← Hom.pullbackDifferential_ofIsogeny (Hom.toIsogeny hβ_nz), Hom.ofIsogeny_toIsogeny hβ_nz]
  exact ⟨β, hβ_nz, Δ_α, hΔ_α_pos, hΔ_α_rel, hβ_deg_pos, hβ_deg_le_Δ, hβ_ns, hp_ndvd_β,
    ((Hom.toIsogeny hβ_nz).isSeparable_iff_pullbackDifferential_ne_zero).mpr hβ_pull_ne⟩

private lemma exists_cyclic_subgp_of_separable_end {p : ℕ} [Fact p.Prime]
    (W : WeierstrassCurve (ZMod p)) [W.IsElliptic]
    (β_iso : Isogeny (W.baseChange (AlgebraicClosure (ZMod p))).toAffine
      (W.baseChange (AlgebraicClosure (ZMod p))).toAffine)
    [Algebra.IsSeparable β_iso.fieldPullback.fieldRange
      (W.baseChange (AlgebraicClosure (ZMod p))).toAffine.FunctionField]
    (hβ_deg_pos : 1 ≤ β_iso.degree) (hβ_ns : ¬ IsSquare β_iso.degree) (hp_ndvd_β : ¬ p ∣ β_iso.degree) :
    ∃ (N : ℕ) (Ψ : AddSubgroup ((W.baseChange (AlgebraicClosure (ZMod p))).toAffine ⁄
        (AlgebraicClosure (ZMod p))).toAffine.Point) (_ : Finite Ψ),
      IsAddCyclic Ψ ∧ 0 < N ∧ N ≤ β_iso.degree ∧ ¬ p ∣ N ∧ ¬ IsSquare N ∧
      Nat.card Ψ = N ∧
      ((W.baseChange (AlgebraicClosure (ZMod p))).toAffine.veluCurve Ψ).j =
        (W.baseChange (AlgebraicClosure (ZMod p))).j := by
  let k := AlgebraicClosure (ZMod p)
  let W_k := W.baseChange k
  let W₀ := W_k.toAffine
  have hβ_card : Nat.card β_iso.ker = β_iso.degree := β_iso.card_ker_eq_degree
  have : Finite β_iso.ker := Nat.finite_of_card_ne_zero (by rw [hβ_card]; omega)
  have hℓ_bound : ∀ ℓ : ℕ, ℓ.Prime →
      Nat.card (AddSubgroup.torsionBy β_iso.ker (ℓ : ℤ)) ≤ ℓ ^ 2 := fun ℓ hℓ => by
    by_cases hℓp : ℓ = p
    · rw [hℓp]
      have hcard_le1 : Nat.card (AddSubgroup.torsionBy β_iso.ker (p : ℤ)) ≤ 1 := by
        by_contra! hgt
        obtain ⟨x, hx⟩ : ∃ x : AddSubgroup.torsionBy β_iso.ker (p : ℤ), x ≠ 0 := by
          by_contra! hAll
          have : Subsingleton (AddSubgroup.torsionBy β_iso.ker (p : ℤ)) :=
            ⟨fun x y => by rw [hAll x, hAll y]⟩
          let _ : Unique (AddSubgroup.torsionBy β_iso.ker (p : ℤ)) := uniqueOfSubsingleton 0
          have h1 := Nat.card_unique (α := AddSubgroup.torsionBy β_iso.ker (p : ℤ))
          omega
        have hx_p : (p : ℤ) • x.1 = 0 := by
          have hx2 := x.2
          simp only [AddSubgroup.torsionBy, Submodule.mem_toAddSubgroup, Submodule.mem_torsionBy_iff,
            natCast_zsmul] at hx2
          rw [natCast_zsmul]; exact Subtype.ext (congrArg Subtype.val hx2)
        have hcop : Nat.Coprime p (Nat.card β_iso.ker) :=
          (Fact.out : p.Prime).coprime_iff_not_dvd.mpr (by rwa [hβ_card])
        have hbez : (1 : ℤ) = (p : ℤ) * Nat.gcdA p (Nat.card β_iso.ker) +
            (Nat.card β_iso.ker : ℤ) * Nat.gcdB p (Nat.card β_iso.ker) := by
          have hgcd := Nat.gcd_eq_gcd_ab p (Nat.card β_iso.ker)
          rwa [hcop.gcd_eq_one, Nat.cast_one] at hgcd
        have h1 : (1 : ℤ) • x.1 = 0 := by
          rw [hbez, add_smul, mul_comm (p : ℤ), mul_smul,
            mul_comm ((Nat.card β_iso.ker : ℕ) : ℤ), mul_smul, hx_p,
            show ((Nat.card β_iso.ker : ℕ) : ℤ) • x.1 = 0 by rw [natCast_zsmul]; exact card_nsmul_eq_zero',
            smul_zero, smul_zero, add_zero]
        exact hx (Subtype.ext (by simpa using h1))
      exact hcard_le1.trans (Nat.one_le_pow 2 p (Fact.out : p.Prime).pos)
    · have hℓ_mod : (ℓ : ZMod p) ≠ 0 := fun h0 => hℓp
        ((Nat.Prime.eq_one_or_self_of_dvd hℓ p ((ZMod.natCast_eq_zero_iff ℓ p).mp h0)).resolve_left
          (Fact.out : p.Prime).ne_one).symm
      have hℓ_k : ((ℓ : ℤ) : k) ≠ 0 := by
        rw [Int.cast_natCast, ← map_natCast (algebraMap (ZMod p) k)]
        exact (map_ne_zero (algebraMap (ZMod p) k)).mpr hℓ_mod
      have hcard_tor := W₀.natCard_torsionBy (n := (ℓ : ℤ)) hℓ_k
      rw [Int.natAbs_natCast] at hcard_tor
      have : Finite (AddSubgroup.torsionBy (W₀ ⁄ k).toAffine.Point (ℓ : ℤ)) :=
        Nat.finite_of_card_ne_zero (by rw [hcard_tor]; exact pow_ne_zero 2 hℓ.ne_zero)
      let emb : AddSubgroup.torsionBy β_iso.ker (ℓ : ℤ) →
          AddSubgroup.torsionBy (W₀ ⁄ k).toAffine.Point (ℓ : ℤ) := fun x =>
        ⟨x.1.1, by
          have hx2 := x.2
          simp only [AddSubgroup.torsionBy, Submodule.mem_toAddSubgroup, Submodule.mem_torsionBy_iff]
            at hx2 ⊢
          exact congrArg Subtype.val hx2⟩
      exact (Nat.card_le_card_of_injective emb fun _ _ h =>
        Subtype.ext (Subtype.ext (congrArg (fun z => z.1) h))).trans_eq hcard_tor
  obtain ⟨e₁, e₂, he₁_pos, he_dvd, ⟨eβ⟩⟩ :=
    finite_addCommGroup_rank_le_two_structure β_iso.ker hℓ_bound
  have hβ_card_prod : e₁ * e₂ = β_iso.degree := by
    have h1 := Nat.card_congr eβ.toEquiv
    rw [Nat.card_prod, Nat.card_zmod, Nat.card_zmod, hβ_card] at h1
    exact h1.symm
  have he₂_pos : 0 < e₂ := Nat.pos_of_mul_pos_left (hβ_card_prod.symm ▸ hβ_deg_pos)
  let N : ℕ := e₂ / e₁
  have he₂_eq : e₁ * N = e₂ := Nat.mul_div_cancel' he_dvd
  have hβ_deg_factor : e₁ ^ 2 * N = β_iso.degree := by
    calc e₁ ^ 2 * N = e₁ * (e₁ * N) := by ring
      _ = e₁ * e₂ := by rw [he₂_eq]
      _ = β_iso.degree := hβ_card_prod
  have hN_pos : 0 < N := Nat.pos_of_ne_zero fun hN0 => by rw [hN0, mul_zero] at hβ_deg_factor; omega
  have hN_le : N ≤ β_iso.degree := by
    calc N = 1 * N := (one_mul N).symm
      _ ≤ e₁ ^ 2 * N := Nat.mul_le_mul_right N (Nat.one_le_pow 2 e₁ he₁_pos)
      _ = β_iso.degree := hβ_deg_factor
  have hp_ndvd_e₁ : ¬ p ∣ e₁ := fun hd =>
    hp_ndvd_β (hβ_deg_factor ▸ dvd_mul_of_dvd_left (dvd_pow hd two_ne_zero) N)
  have hp_ndvd_N : ¬ p ∣ N := fun hd =>
    hp_ndvd_β (hβ_deg_factor ▸ dvd_mul_of_dvd_right hd (e₁ ^ 2))
  have hN_ns : ¬ IsSquare N := fun ⟨u, hu⟩ => hβ_ns ⟨e₁ * u, by rw [← hβ_deg_factor, hu]; ring⟩
  have he₁_nz : (e₁ : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr he₁_pos.ne'
  have he₁_k : ((e₁ : ℤ) : k) ≠ 0 := by
    have h1 : (e₁ : ZMod p) ≠ 0 := fun h0 => hp_ndvd_e₁ ((ZMod.natCast_eq_zero_iff e₁ p).mp h0)
    rw [Int.cast_natCast, ← map_natCast (algebraMap (ZMod p) k)]
    exact (map_ne_zero (algebraMap (ZMod p) k)).mpr h1
  let me₁ : Isogeny W₀ W₀ := mulByIntIsogenyOfNeZero W₀ he₁_nz
  have : Algebra.IsSeparable me₁.fieldPullback.fieldRange W₀.FunctionField :=
    (isSeparable_mulByIntIsogeny_iff W₀ _).mpr he₁_k
  have hme₁_card : Nat.card me₁.ker = me₁.degree := me₁.card_ker_eq_degree
  have hme₁_deg : me₁.degree = e₁ ^ 2 := by simp [me₁]
  have hme₁_card_eq : Nat.card me₁.ker = e₁ ^ 2 := hme₁_card.trans hme₁_deg
  have : Finite me₁.ker := Nat.finite_of_card_ne_zero (by rw [hme₁_card_eq]; positivity)
  let emb_tor : AddSubgroup.torsionBy β_iso.ker (e₁ : ℤ) → me₁.ker := fun x =>
    ⟨x.1.1, by
      have hx2 := x.2
      simp only [AddSubgroup.torsionBy, Submodule.mem_toAddSubgroup, Submodule.mem_torsionBy_iff] at hx2
      rw [mem_ker_mulByIntIsogenyOfNeZero_iff W₀ he₁_nz]; exact congrArg Subtype.val hx2⟩
  have hemb_tor_inj : Function.Injective emb_tor := fun _ _ hxy =>
    Subtype.ext (Subtype.ext (congrArg (fun z => z.1) hxy))
  have htor_ge : e₁ ^ 2 ≤ Nat.card (AddSubgroup.torsionBy β_iso.ker (e₁ : ℤ)) :=
    sq_le_natCard_torsionBy_of_equiv_prod_zmod he₁_pos he₂_pos he_dvd eβ
  have htor_eq_e₁sq : Nat.card (AddSubgroup.torsionBy β_iso.ker (e₁ : ℤ)) = e₁ ^ 2 :=
    le_antisymm ((Nat.card_le_card_of_injective emb_tor hemb_tor_inj).trans_eq hme₁_card_eq) htor_ge
  have hemb_tor_surj := surjective_of_injective_of_le_card emb_tor hemb_tor_inj
    (hme₁_card_eq.symm ▸ htor_ge)
  have hker_me₁_le_β : me₁.ker ≤ β_iso.ker := fun Q hQ => by
    obtain ⟨x, hx⟩ := hemb_tor_surj ⟨Q, hQ⟩
    have hx' : x.1.1 = Q := congrArg Subtype.val hx
    rw [← hx']; exact x.1.2
  obtain ⟨γ_iso, hγ_comp, -⟩ :=
    (existsUnique_comp_eq_iff_ker_le (W₁ := W₀) hme₁_card β_iso).mpr hker_me₁_le_β
  have hγ_sep : Algebra.IsSeparable γ_iso.fieldPullback.fieldRange W₀.FunctionField :=
    ((isSeparable_comp_iff γ_iso me₁).mp (by rw [hγ_comp]; infer_instance)).1
  have hγ_deg : γ_iso.degree = N := by
    have h1 := congrArg Isogeny.degree hγ_comp
    rw [Isogeny.degree_comp, hme₁_deg, ← hβ_deg_factor, mul_comm γ_iso.degree] at h1
    exact Nat.eq_of_mul_eq_mul_left (pow_pos he₁_pos 2) h1
  let Ψ : AddSubgroup (W₀ ⁄ k).toAffine.Point := γ_iso.ker
  have hΨ_card : Nat.card Ψ = N := γ_iso.card_ker_eq_degree.trans hγ_deg
  have : Finite Ψ := Nat.finite_of_card_ne_zero (by rw [hΨ_card]; omega)
  have hΨ_mem : ∀ P ∈ β_iso.ker, (e₁ : ℤ) • P ∈ Ψ := fun P hP => by
    let base : W₀.Point ≃+ (W₀ ⁄ k).toAffine.Point := Affine.Point.equivBaseChangeSelf W₀
    let Q : W₀.Point := base.symm P
    rw [(base.apply_symm_apply P).symm] at hP ⊢
    rw [mem_ker_iff_toPointHom_eq_zero, ← Hom.pointMap_ofIsogeny_eq_toPointHom β_iso, ← hγ_comp,
      ← Hom.ofIsogeny_comp_ofIsogeny, Hom.comp_pointMap,
      show (Hom.ofIsogeny me₁).pointMap Q = (e₁ : ℤ) • Q by
        rw [ofIsogeny_mulByIntIsogeny W₀ _, Hom.zsmul_pointMap, Hom.id_pointMap],
      Hom.pointMap_ofIsogeny_eq_toPointHom γ_iso] at hP
    rwa [← map_zsmul, mem_ker_iff_toPointHom_eq_zero]
  let h_hom : β_iso.ker →+ Ψ :=
    { toFun := fun P => ⟨(e₁ : ℤ) • P.1, hΨ_mem P.1 P.2⟩
      map_zero' := Subtype.ext (zsmul_zero (e₁ : ℤ) : (e₁ : ℤ) • (0 : (W₀ ⁄ k).toAffine.Point) = 0)
      map_add' := fun P Q => Subtype.ext (smul_add (e₁ : ℤ) P.1 Q.1) }
  have hh_ker_eq : h_hom.ker = AddSubgroup.torsionBy β_iso.ker (e₁ : ℤ) := by
    ext P; simp only [AddMonoidHom.mem_ker, Subtype.ext_iff, AddSubgroup.coe_zero,
      AddSubgroup.torsionBy, Submodule.mem_toAddSubgroup, Submodule.mem_torsionBy_iff]; rfl
  have hh_surj : Function.Surjective h_hom := AddMonoidHom.surjective_of_card_ker_le_div h_hom
    (by rw [hh_ker_eq, htor_eq_e₁sq, hβ_card, hΨ_card, ← hβ_deg_factor, Nat.mul_div_cancel _ hN_pos])
  let g_hom : ZMod e₂ →+ Ψ :=
    { toFun := fun y => h_hom (eβ.symm (0, y))
      map_zero' := by rw [show ((0 : ZMod e₁), (0 : ZMod e₂)) = 0 from rfl, map_zero, map_zero]
      map_add' := fun y₁ y₂ => by
        rw [show ((0 : ZMod e₁), y₁ + y₂) = (0, y₁) + (0, y₂) by ext <;> simp, map_add, map_add] }
  have hg_surj : Function.Surjective g_hom := fun Q => by
    obtain ⟨P, rfl⟩ := hh_surj Q
    refine ⟨(eβ P).2, Subtype.ext ?_⟩
    have hsm : (e₁ : ℤ) • eβ.symm (0, (eβ P).2) = (e₁ : ℤ) • P := by
      apply eβ.injective; rw [map_zsmul, eβ.apply_symm_apply, map_zsmul]
      ext <;> [simp [smul_zero]; rfl]
    exact congrArg (fun z : β_iso.ker => (z : (W₀ ⁄ k).toAffine.Point)) hsm
  have : IsAddCyclic Ψ := isAddCyclic_of_surjective g_hom hg_surj
  have hΨ_j : (W_k.toAffine.veluCurve Ψ).j = W_k.j := by
    obtain ⟨C, ⟨hC, -⟩, -⟩ :=
      WeierstrassCurve.Affine.existsUnique_variableChangeIsogeny_comp_veluIsogeny_eq_of_isSeparable γ_iso
    have : (W_k.toAffine.veluCurve Ψ).IsElliptic := by
      change ((W_k.toAffine.veluCurve Ψ).toAffine).IsElliptic; infer_instance
    rw [← WeierstrassCurve.variableChange_j (W_k.toAffine.veluCurve Ψ) C]
    exact Schoof.j_congr hC
  exact ⟨N, Ψ, ‹Finite Ψ›, ‹IsAddCyclic Ψ›, hN_pos, hN_le, hp_ndvd_N, hN_ns, hΨ_card, hΨ_j⟩

private lemma schoof_exponent_lower_bound_case2 (E : EllipticModelℤ) (hNonCM : E.IsNonCM)
    (p : ℕ) [Fact p.Prime] (hp1000 : 1000 ≤ p) (hp_good : E.HasGoodReductionAt p)
    (d : (ZMod p)ˣ) (c : ℝ)
    (hClassBound : ∀ (D : ℕ) [NeZero D] (H : ℤ[X]),
      H.map (Int.castRingHom ℂ) = TauCeti.BinaryQuadraticForm.hilbertClassPolynomial D →
      Schoof.ratClearedEval H (Schoof.jNum E) (Schoof.jDen E) ≠ 0 →
      (p : ℤ) ∣ Schoof.ratClearedEval H (Schoof.jNum E) (Schoof.jDen E) →
      c * Real.log p / (Real.log (Real.log p)) ^ 2 ≤ Real.sqrt D)
    (hm_lt :
      haveI : (E.twistCurve (d : ZMod p)).IsElliptic := E.isElliptic_twist_zmod hp_good d.ne_zero
      (AddMonoid.exponent (E.twistCurve (d : ZMod p)).toAffine.Point : ℝ) < (p : ℝ) / 100) :
    haveI : (E.twistCurve (d : ZMod p)).IsElliptic := E.isElliptic_twist_zmod hp_good d.ne_zero
    (c / 8) * Real.sqrt p * Real.log p / (Real.log (Real.log p)) ^ 2 ≤
      (AddMonoid.exponent (E.twistCurve (d : ZMod p)).toAffine.Point : ℝ) := by
  have : (E.twistCurve (d : ZMod p)).IsElliptic := E.isElliptic_twist_zmod hp_good d.ne_zero
  let W : WeierstrassCurve (ZMod p) := E.twistCurve (d : ZMod p)
  let m : ℕ := AddMonoid.exponent W.toAffine.Point
  obtain ⟨d₁, d₂, hd₁_pos, hd_dvd, ⟨eW⟩⟩ := elliptic_zmod_structure (by omega : 3 ≤ p) W
  have hcard_pos : 0 < Nat.card W.toAffine.Point := by
    rw [← W.pointCount_eq_card_point, WeierstrassCurve.pointCount_def]; positivity
  have : Finite W.toAffine.Point := Nat.finite_of_card_ne_zero hcard_pos.ne'
  have hcard_W : Nat.card W.toAffine.Point = d₁ * d₂ := by
    rw [Nat.card_congr eW.toEquiv, Nat.card_prod, Nat.card_zmod, Nat.card_zmod]
  have hd₂_pos : 0 < d₂ := Nat.pos_of_mul_pos_left (hcard_W ▸ hcard_pos)
  have hm_eq : m = d₂ := exponent_of_equiv_prod_zmod hd₁_pos hd₂_pos hd_dvd eW
  obtain ⟨ha_card, ha_sq_lt, hp_real_le_2dm, hd₁_gt50, hp_ndvd_d₁⟩ :=
    schoof_trace_and_d1_bounds hp1000 W hd₁_pos hd₂_pos hd_dvd hcard_W (hm_eq ▸ hm_lt)
  obtain ⟨α, hd₁_smul_α⟩ :=
    exists_alpha_of_torsion_emb W hd₁_pos hd₂_pos hd_dvd eW ha_card hp_ndvd_d₁
  obtain ⟨β, hβ_nz, Δ_α, hΔ_α_pos, hΔ_α_rel, hβ_deg_pos, hβ_deg_le_Δ, hβ_ns, hp_ndvd_β, hβ_sep⟩ :=
    exists_nonSquare_separable_end W hd₁_gt50 hp_ndvd_d₁ ha_card ha_sq_lt α hd₁_smul_α
  let β_iso := Hom.toIsogeny hβ_nz
  have hβ_iso_deg : β_iso.degree = β.degree := by
    rw [← Hom.degree_ofIsogeny β_iso, Hom.ofIsogeny_toIsogeny hβ_nz]
  obtain ⟨N, Ψ, _, _, hN_pos, hN_le, hp_ndvd_N, hN_ns, hΨ_card, hΨ_j⟩ :=
    exists_cyclic_subgp_of_separable_end W β_iso (hβ_iso_deg ▸ hβ_deg_pos) (hβ_iso_deg ▸ hβ_ns)
      (hβ_iso_deg ▸ hp_ndvd_β)
  obtain ⟨D, hD_nz, hD_le, H, hH_eq, hcleared_nz, hcleared_dvd⟩ :=
    Schoof.exists_hilbertClassPoly_dvd_of_cyclic_isogeny_mod_p E hNonCM p hp_good d N hN_pos
      hp_ndvd_N hN_ns Ψ hΨ_card hΨ_j
  have hClass := hClassBound D H hH_eq hcleared_nz hcleared_dvd
  have hp_real_pos : (0 : ℝ) < p := by positivity
  have hd₁_real_pos : (0 : ℝ) < d₁ := by exact_mod_cast hd₁_pos
  have hsqrt_pos : 0 < Real.sqrt p := Real.sqrt_pos.mpr hp_real_pos
  have hD_le_upper : (D : ℝ) ≤ (4 * Real.sqrt p / d₁) ^ 2 := by
    have hD_le_4Δ : (D : ℝ) ≤ 4 * (Δ_α : ℝ) := by
      have : (D : ℤ) ≤ 4 * Δ_α := by
        have hD_z : (D : ℤ) ≤ 4 * (N : ℤ) := by exact_mod_cast hD_le
        have hN_z : (N : ℤ) ≤ Δ_α := (by exact_mod_cast hN_le.trans_eq hβ_iso_deg :
          (N : ℤ) ≤ β.degree).trans hβ_deg_le_Δ
        linarith only [hD_z, hN_z]
      exact_mod_cast this
    have hd₁_Δ : (d₁ : ℝ) ^ 2 * (Δ_α : ℝ) ≤ 4 * p := by
      exact_mod_cast (by rw [hΔ_α_rel]; linarith only [sq_nonneg W.frobeniusTrace] :
        (d₁ : ℤ) ^ 2 * Δ_α ≤ 4 * (p : ℤ))
    calc (D : ℝ) ≤ 4 * (Δ_α : ℝ) := hD_le_4Δ
      _ = 4 * ((d₁ : ℝ) ^ 2 * (Δ_α : ℝ)) / (d₁ : ℝ) ^ 2 := by field_simp [hd₁_real_pos.ne']
      _ ≤ 4 * (4 * (p : ℝ)) / (d₁ : ℝ) ^ 2 := by gcongr
      _ = (4 * Real.sqrt p / d₁) ^ 2 := by rw [div_pow, mul_pow, Real.sq_sqrt hp_real_pos.le]; ring
  have hsqrtD_le : Real.sqrt D ≤ 4 * Real.sqrt p / d₁ := Real.sqrt_le_iff.mpr ⟨by positivity, hD_le_upper⟩
  have h4sqrt_le : 4 * Real.sqrt p / d₁ ≤ 8 * (m : ℝ) / Real.sqrt p := by
    rw [div_le_div_iff₀ hd₁_real_pos hsqrt_pos]
    calc 4 * Real.sqrt p * Real.sqrt p = 4 * p := by rw [mul_assoc, Real.mul_self_sqrt hp_real_pos.le]
      _ = 8 * ((p : ℝ) / 2) := by ring
      _ ≤ 8 * ((d₁ : ℝ) * m) := by rw [← hm_eq] at hp_real_le_2dm; gcongr
      _ = 8 * (m : ℝ) * d₁ := by ring
  have hcomb := hClass.trans (hsqrtD_le.trans h4sqrt_le)
  calc (c / 8) * Real.sqrt p * Real.log p / (Real.log (Real.log p)) ^ 2
      = (c * Real.log p / (Real.log (Real.log p)) ^ 2) * (Real.sqrt p / 8) := by ring
    _ ≤ (8 * (m : ℝ) / Real.sqrt p) * (Real.sqrt p / 8) := by gcongr
    _ = m := by field_simp [hsqrt_pos.ne']

end IsogenyStep

/-! ## Section 3: Main Uniform Exponent Lower Bound -/

section MainBound

/-- **Schoof's exponent lower bound**: for any non-CM elliptic curve `E / ℚ`, there exist
`C > 0` and `P₀` such that for all good primes `p ≥ P₀` and every twist parameter `d ∈ (ZMod p)ˣ`,
`C * √p * log p / (log log p)² ≤ AddMonoid.exponent ((E.twistCurve d)(𝔽_p))`. -/
theorem schoof_exponent_lower_bound (E : EllipticModelℤ) (hNonCM : E.IsNonCM) :
    ∃ C : ℝ, 0 < C ∧ ∃ P₀ : ℕ,
      ∀ (p : ℕ) [Fact p.Prime], P₀ ≤ p → ∀ (hp_good : E.HasGoodReductionAt p),
        ∀ d : (ZMod p)ˣ,
          haveI : (E.twistCurve (d : ZMod p)).IsElliptic :=
            E.isElliptic_twist_zmod hp_good d.ne_zero
          C * Real.sqrt p * Real.log p / (Real.log (Real.log p)) ^ 2 ≤
            (AddMonoid.exponent (E.twistCurve (d : ZMod p)).toAffine.Point : ℝ) := by
  obtain ⟨c, hc_pos, P₁, _, hClassBound⟩ :=
    Schoof.sqrt_disc_lower_bound_of_prime_dvd_hilbertClassPolynomial (Schoof.jNum E)
      (Schoof.jDen_pos E)
  refine ⟨min (1 / 100 : ℝ) (c / 8), lt_min (by norm_num) (by linarith), max P₁ 1000,
    fun p _ hp_ge hp_good d => ?_⟩
  have hp1000 : 1000 ≤ p := (le_max_right P₁ 1000).trans hp_ge
  have hpP₁ : P₁ ≤ p := (le_max_left P₁ 1000).trans hp_ge
  by_cases hm : (p : ℝ) / 100 ≤
      (AddMonoid.exponent (E.twistCurve (d : ZMod p)).toAffine.Point : ℝ)
  · have hC_le : min (1 / 100 : ℝ) (c / 8) ≤ 1 / 100 := min_le_left _ _
    have hp_pos : (0 : ℝ) < p := by positivity
    have hlogp_pos := Real.log_pos (by exact_mod_cast (by omega : 1 < p) : (1 : ℝ) < p)
    have hllp_sq_ge1 : 1 ≤ (Real.log (Real.log p)) ^ 2 :=
      one_le_pow₀ (one_lt_real_log_log_of_ge_1000 hp1000).le
    have hlog_le_sqrt := real_log_le_sqrt_of_ge_1000 hp1000
    calc min (1 / 100 : ℝ) (c / 8) * Real.sqrt p * Real.log p / (Real.log (Real.log p)) ^ 2
        ≤ (1 / 100 : ℝ) * Real.sqrt p * Real.log p / (Real.log (Real.log p)) ^ 2 := by gcongr
      _ ≤ (1 / 100 : ℝ) * Real.sqrt p * Real.log p := div_le_self (by positivity) hllp_sq_ge1
      _ ≤ (1 / 100 : ℝ) * Real.sqrt p * Real.sqrt p := by gcongr
      _ = (p : ℝ) / 100 := by rw [mul_assoc, Real.mul_self_sqrt hp_pos.le]; ring
      _ ≤ (AddMonoid.exponent (E.twistCurve (d : ZMod p)).toAffine.Point : ℝ) := hm
  · push Not at hm
    have hcase2 := schoof_exponent_lower_bound_case2 E hNonCM p hp1000 hp_good d c
      (fun D _ H hH hnz hdvd => hClassBound p Fact.out hpP₁ D H hH hnz hdvd) hm
    have hC_le : min (1 / 100 : ℝ) (c / 8) ≤ c / 8 := min_le_right _ _
    have : (0 : ℝ) ≤ Real.sqrt p * Real.log p :=
      mul_nonneg (Real.sqrt_nonneg p) (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ p)))
    exact (by gcongr : min (1 / 100 : ℝ) (c / 8) * Real.sqrt p * Real.log p /
        (Real.log (Real.log p)) ^ 2 ≤
        (c / 8) * Real.sqrt p * Real.log p / (Real.log (Real.log p)) ^ 2).trans hcase2

end MainBound

end Kummer
