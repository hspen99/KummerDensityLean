/-
Copyright (c) 2026 Kummer Formalisation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Kummer.External
public import Kummer.Preliminaries.CurvesAndCovers
public import Kummer.Preliminaries.TwoDescentAndCM
public import Kummer.Preliminaries.WeilBound
public import Kummer.Preliminaries.PlaceCounts
public import Kummer.AppendixA
public import Kummer.Section2.Twists
import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.FunctionField.Finrank
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Neg
import TauCeti.FieldTheory.FunctionField.ConstantField
import TauCeti.FieldTheory.FunctionField.Different.Basic
import TauCeti.FieldTheory.FunctionField.Different.Hurwitz
import TauCeti.FieldTheory.FunctionField.Different.Radical
import TauCeti.FieldTheory.FunctionField.Divisor.Automorphism
import TauCeti.FieldTheory.FunctionField.Divisor.ProductFormula
import TauCeti.FieldTheory.FunctionField.Place.ConstantField
import TauCeti.FieldTheory.FunctionField.Place.Extension.Existence
import TauCeti.FieldTheory.FunctionField.Place.Extension.Fibre
import TauCeti.FieldTheory.FunctionField.Place.Extension.Splitting.Basic
import TauCeti.FieldTheory.FunctionField.Place.Map
import TauCeti.FieldTheory.FunctionField.Place.RatFunc.Order
import TauCeti.FieldTheory.IntermediateField.LinearDisjoint
import TauCeti.FieldTheory.IntermediateField.Quadratic
import TauCeti.FieldTheory.Kummer.Cyclic
import TauCeti.FieldTheory.RatFunc.Automorphism

/-!
# Section 8 (part 1): Rubin–Silverberg curve, three morphisms, 2-descent, and genus-17 cover

This file formalizes §8.1 (Lemmas 8.1–8.4) and the Hasse–Weil / 2-descent results of §8.2
(Lemmas 8.7–8.8) from `p_adic_Kummer_density_v2-2.pdf` for `cmCurve : y² = x³ - x` and the
Rubin–Silverberg curve

`C : w² = 6 (t¹² - 33 t⁸ - 33 t⁴ + 1) = 6 A₀(t) A₁(t) A₋₁(t)`.

## Main contents

* **Lemma 8.1**: `rubinSilverbergCurve : HyperellipticCurveData` of genus `5`, squarefree over any
  field of characteristic `≠ 2, 3` (`A₀, A₁, A₋₁` pairwise coprime and squarefree), giving `(H0)` and
  good reduction for all primes `p > 3`.
* **Lemma 8.2**: `rsMorphism₁`, `rsMorphism₂`, `rsMorphism₃ : OddMorphismData cmCurve rubinSilverbergG`,
  degree `4`, good reduction at all primes `p > 3`, `ι` anti-commutation, giving `(H1)`.
* **Lemma 8.3**: Automorphisms `rsTau` and `rsSigma` on `K(C_d)`, invariance/anti-invariance of
  `rsMorphism₁..₃`, and quadratic degree formula `deg(a₁ ϕ₁ + a₂ ϕ₂ + a₃ ϕ₃) = 4 (a₁² + a₂² + a₃²)`.
* **Lemma 8.4**: Over `𝔽̄_p` (`p > 3`), for any distinct `i, j ∈ {0, 1, 2}`, `(H2)` holds for
  `(rsMorphism i, rsMorphism j)` with `ker(u) ⊆ E[2]²`, `ker(u) ≃+ ZMod 2 × ZMod 2`, `v` surjective,
  packaged into `rsHypothesesH0ToH2` (`P₀ = 5`, `c_ker = 4`).
* **Lemma 8.7**: Explicit 2-descent image calculation on `cmCurve.twistCurve d` (`G / 2G ≅ 𝔽₂²`)
  and spanning criterion away from at most one class `(α, β) ∈ 𝔽₂²`.
* **Lemma 8.8**: Unramified `(ℤ/2ℤ)²` cover `W_{δ,δ'} = 𝔽_p(C_d)(√(δ A₀), √(δ' A₋₁))` of
  genus `17`, geometrically irreducible over `𝔽_p`, yielding the Hasse–Weil bound
  `≤ (p + 1) / 8 + (17 / 4) √p`.
-/

@[expose] public section

open Polynomial WeierstrassCurve WeierstrassCurve.Affine
open scoped Classical IntermediateField RatFunc WithZero

namespace Kummer

/-! ## Section 8.1: Polynomial Identities and Lemma 8.1 -/

section Lemma81

/-- Expanded form `g(t) = 6 (t¹² - 33 t⁸ - 33 t⁴ + 1)` of `rubinSilverbergG`. -/
theorem rubinSilverbergG_eq_expanded :
    rubinSilverbergG =
      (6 : Polynomial ℤ) * (X ^ 12 - 33 * X ^ 8 - 33 * X ^ 4 + 1) := by
  unfold rubinSilverbergG rsA0 rsA1 rsAm1
  ring

theorem rsG_even : rubinSilverbergG.comp (-X) = rubinSilverbergG := by
  rw [rubinSilverbergG_eq_expanded]
  simp only [Polynomial.mul_comp, Polynomial.add_comp, Polynomial.sub_comp, Polynomial.pow_comp,
    Polynomial.X_comp, Polynomial.ofNat_comp, Polynomial.one_comp]
  ring

/-! ### Explicit `ℤ[X]` Bezout identities for `rsA0, rsA1, rsAm1` -/

theorem rsA0_rsA1_bezout :
    X ^ 2 * rsA0 + (6 - X ^ 2) * rsA1 = (6 : Polynomial ℤ) := by
  unfold rsA0 rsA1; ring

theorem rsA1_rsAm1_bezout :
    (6 + X ^ 2) * rsA1 + (-X ^ 2) * rsAm1 = (6 : Polynomial ℤ) := by
  unfold rsA1 rsAm1; ring

theorem rsA0_rsAm1_bezout :
    (6 + X ^ 2) * rsA0 + (6 - X ^ 2) * rsAm1 = (12 : Polynomial ℤ) := by
  unfold rsA0 rsAm1; ring

theorem rsA0_deriv_bezout :
    (32 - 12 * X ^ 2) * rsA0 + (3 * X ^ 3 - 17 * X) * Polynomial.derivative rsA0 =
      (32 : Polynomial ℤ) := by
  unfold rsA0
  simp only [derivative_add, derivative_sub, derivative_X_pow, derivative_mul,
    derivative_ofNat, derivative_one, zero_mul, add_zero, zero_add,
    Nat.cast_ofNat, Polynomial.C_ofNat]
  ring

theorem rsA1_deriv_bezout :
    (4 : Polynomial ℤ) * rsA1 + (-X) * Polynomial.derivative rsA1 = (4 : Polynomial ℤ) := by
  unfold rsA1
  simp only [derivative_add, derivative_X_pow, derivative_one, add_zero,
    Nat.cast_ofNat, Polynomial.C_ofNat]
  ring

theorem rsAm1_deriv_bezout :
    (32 + 12 * X ^ 2) * rsAm1 + (-3 * X ^ 3 - 17 * X) * Polynomial.derivative rsAm1 =
      (32 : Polynomial ℤ) := by
  unfold rsAm1
  simp only [derivative_add, derivative_X_pow, derivative_mul,
    derivative_ofNat, derivative_one, zero_mul, add_zero, zero_add,
    Nat.cast_ofNat, Polynomial.C_ofNat]
  ring

theorem rsA0_xDen1_bezout :
    rsA0 - (X ^ 2 - 7) * (X ^ 2 + 1) = (8 : Polynomial ℤ) := by
  unfold rsA0; ring

theorem rsAm1_xDen2_bezout :
    rsAm1 - (X ^ 2 + 7) * (X ^ 2 - 1) = (8 : Polynomial ℤ) := by
  unfold rsAm1; ring

theorem rsA1_X_bezout :
    rsA1 - X ^ 3 * X = (1 : Polynomial ℤ) := by
  unfold rsA1; ring

private lemma isCoprime_of_int_bezout {K : Type*} [Field K] {A B U V : Polynomial ℤ} {c : ℕ}
    (hc : (c : K) ≠ 0) (h : U * A + V * B = (c : Polynomial ℤ)) :
    IsCoprime (A.map (Int.castRingHom K)) (B.map (Int.castRingHom K)) := by
  refine ⟨C (c : K)⁻¹ * U.map (Int.castRingHom K), C (c : K)⁻¹ * V.map (Int.castRingHom K), ?_⟩
  have hmap := congrArg (Polynomial.map (Int.castRingHom K)) h
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_natCast] at hmap
  calc
    C (c : K)⁻¹ * U.map (Int.castRingHom K) * A.map (Int.castRingHom K) +
        C (c : K)⁻¹ * V.map (Int.castRingHom K) * B.map (Int.castRingHom K)
      = C (c : K)⁻¹ * (U.map (Int.castRingHom K) * A.map (Int.castRingHom K) +
          V.map (Int.castRingHom K) * B.map (Int.castRingHom K)) := by ring
    _ = C (c : K)⁻¹ * C (c : K) := by rw [hmap, Polynomial.C_eq_natCast]
    _ = 1 := by rw [← map_mul, inv_mul_cancel₀ hc, map_one]

section Lemma81Field

variable {K : Type*} [Field K]

private lemma separable_mul_of_isCoprime {p q : K[X]}
    (hp : p.Separable) (hq : q.Separable) (hpq : IsCoprime p q) :
    (p * q).Separable := by
  rw [Polynomial.Separable] at hp hq ⊢
  rw [Polynomial.derivative_mul]
  obtain ⟨a₁, b₁, h₁⟩ := hp.mul_right hpq
  obtain ⟨a₂, b₂, h₂⟩ := hpq.symm.mul_right hq
  exact IsCoprime.mul_left ⟨a₁ - b₁ * q.derivative, b₁, by linear_combination h₁⟩
    ⟨a₂ - b₂ * p.derivative, b₂, by linear_combination h₂⟩

theorem rubinSilverbergG_map_eq_expanded :
    rubinSilverbergG.map (Int.castRingHom K) =
      C (6 : K) * (X ^ 12 - C (33 : K) * X ^ 8 - C (33 : K) * X ^ 4 + 1) := by
  rw [rubinSilverbergG_eq_expanded]
  simp [Polynomial.map_sub, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow,
    Polynomial.C_ofNat]

section Lemma81CharNe2

variable (h2 : (2 : K) ≠ 0)
include h2

theorem separable_rsA0 : (rsA0.map (Int.castRingHom K)).Separable := by
  rw [Polynomial.Separable, Polynomial.derivative_map]
  exact isCoprime_of_int_bezout (c := 32)
    (by rw [Nat.cast_ofNat, show (32 : K) = (2 : K) ^ 5 by norm_num]; exact pow_ne_zero 5 h2)
    (by simpa using rsA0_deriv_bezout)

theorem separable_rsA1 : (rsA1.map (Int.castRingHom K)).Separable := by
  rw [Polynomial.Separable, Polynomial.derivative_map]
  exact isCoprime_of_int_bezout (c := 4) (U := 4) (V := -X)
    (by rw [Nat.cast_ofNat, show (4 : K) = (2 : K) ^ 2 by norm_num]; exact pow_ne_zero 2 h2)
    (by rw [Nat.cast_ofNat]; exact rsA1_deriv_bezout)

theorem separable_rsAm1 : (rsAm1.map (Int.castRingHom K)).Separable := by
  rw [Polynomial.Separable, Polynomial.derivative_map]
  exact isCoprime_of_int_bezout (c := 32)
    (by rw [Nat.cast_ofNat, show (32 : K) = (2 : K) ^ 5 by norm_num]; exact pow_ne_zero 5 h2)
    (by simpa using rsAm1_deriv_bezout)

section Lemma81CharNe23

variable (h3 : (3 : K) ≠ 0)
include h3

private lemma not_zero_of_two_three : (6 : K) ≠ 0 := by
  rw [show (6 : K) = 2 * 3 by norm_num]
  exact mul_ne_zero h2 h3

theorem isCoprime_rsA0_rsA1 :
    IsCoprime (rsA0.map (Int.castRingHom K)) (rsA1.map (Int.castRingHom K)) :=
  isCoprime_of_int_bezout (c := 6) (by simpa using not_zero_of_two_three h2 h3)
    (by simpa using rsA0_rsA1_bezout)

theorem isCoprime_rsA1_rsAm1 :
    IsCoprime (rsA1.map (Int.castRingHom K)) (rsAm1.map (Int.castRingHom K)) :=
  isCoprime_of_int_bezout (c := 6) (U := 6 + X ^ 2) (V := -X ^ 2)
    (by simpa using not_zero_of_two_three h2 h3)
    (by rw [Nat.cast_ofNat]; linear_combination rsA1_rsAm1_bezout)

theorem isCoprime_rsA0_rsAm1 :
    IsCoprime (rsA0.map (Int.castRingHom K)) (rsAm1.map (Int.castRingHom K)) :=
  isCoprime_of_int_bezout (c := 12)
    (by rw [Nat.cast_ofNat, show (12 : K) = 2 * (2 * 3) by norm_num]; exact mul_ne_zero h2 (mul_ne_zero h2 h3))
    (by simpa using rsA0_rsAm1_bezout)

theorem squarefree_rubinSilverbergG_map :
    Squarefree (rubinSilverbergG.map (Int.castRingHom K)) := by
  have h01 : (rsA0.map (Int.castRingHom K) * rsA1.map (Int.castRingHom K)).Separable :=
    separable_mul_of_isCoprime (separable_rsA0 h2) (separable_rsA1 h2)
      (isCoprime_rsA0_rsA1 h2 h3)
  have h01_m1 : IsCoprime (rsA0.map (Int.castRingHom K) * rsA1.map (Int.castRingHom K))
      (rsAm1.map (Int.castRingHom K)) :=
    (isCoprime_rsA0_rsAm1 h2 h3).mul_left (isCoprime_rsA1_rsAm1 h2 h3)
  have hprod : Squarefree (rsA0.map (Int.castRingHom K) * rsA1.map (Int.castRingHom K) *
      rsAm1.map (Int.castRingHom K)) :=
    (separable_mul_of_isCoprime h01 (separable_rsAm1 h2) h01_m1).squarefree
  have hsplit : rubinSilverbergG.map (Int.castRingHom K) =
      C (6 : K) * (rsA0.map (Int.castRingHom K) * rsA1.map (Int.castRingHom K) *
        rsAm1.map (Int.castRingHom K)) := by
    unfold rubinSilverbergG
    simp only [Polynomial.map_mul, Polynomial.map_ofNat, Polynomial.C_ofNat]; ring
  rw [hsplit]
  rintro d ⟨k, hk⟩
  refine hprod d ⟨C (6 : K)⁻¹ * k, ?_⟩
  have hinv : C (6 : K)⁻¹ * C (6 : K) = (1 : K[X]) := by
    rw [← map_mul, inv_mul_cancel₀ (not_zero_of_two_three h2 h3), map_one]
  calc rsA0.map (Int.castRingHom K) * rsA1.map (Int.castRingHom K) * rsAm1.map (Int.castRingHom K)
      = (C (6 : K)⁻¹ * C (6 : K)) * (rsA0.map (Int.castRingHom K) * rsA1.map (Int.castRingHom K) *
          rsAm1.map (Int.castRingHom K)) := by rw [hinv, one_mul]
    _ = C (6 : K)⁻¹ * (C (6 : K) * (rsA0.map (Int.castRingHom K) * rsA1.map (Int.castRingHom K) *
          rsAm1.map (Int.castRingHom K))) := by ring
    _ = C (6 : K)⁻¹ * (d * d * k) := by rw [hk]
    _ = d * d * (C (6 : K)⁻¹ * k) := by ring

theorem rubinSilverbergG_map_natDegree :
    (rubinSilverbergG.map (Int.castRingHom K)).natDegree = 12 := by
  rw [rubinSilverbergG_map_eq_expanded, natDegree_C_mul (not_zero_of_two_three h2 h3)]
  compute_degree!

end Lemma81CharNe23

end Lemma81CharNe2

end Lemma81Field

theorem rubinSilverbergG_natDegree_int :
    rubinSilverbergG.natDegree = 12 := by
  rw [rubinSilverbergG_eq_expanded, show (6 : Polynomial ℤ) = C 6 from rfl,
    natDegree_C_mul (by norm_num : (6 : ℤ) ≠ 0)]
  compute_degree!

theorem rubinSilverbergG_leadingCoeff_int :
    rubinSilverbergG.leadingCoeff = 6 := by
  rw [rubinSilverbergG_eq_expanded, Polynomial.leadingCoeff,
    show (6 : Polynomial ℤ) = C 6 from rfl,
    natDegree_C_mul (by norm_num : (6 : ℤ) ≠ 0)]
  have hdeg : (X ^ 12 - 33 * X ^ 8 - 33 * X ^ 4 + 1 : Polynomial ℤ).natDegree = 12 := by
    compute_degree!
  rw [hdeg]
  compute_degree!

/-- **Lemma 8.1**: the Rubin–Silverberg curve `C / ℚ : w² = 6 (t¹² - 33 t⁸ - 33 t⁴ + 1)` of genus `5`,
satisfying hypothesis `(H0)`. -/
noncomputable def rubinSilverbergCurve : HyperellipticCurveData where
  g := rubinSilverbergG
  genus := 5
  genus_ge_two := by norm_num
  sqfree_rat := squarefree_rubinSilverbergG_map (K := ℚ) (by norm_num) (by norm_num)
  deg_range := Or.inr rubinSilverbergG_natDegree_int

@[simp]
theorem rubinSilverbergCurve_g : rubinSilverbergCurve.g = rubinSilverbergG := rfl

@[simp]
theorem rubinSilverbergCurve_genus : rubinSilverbergCurve.genus = 5 := rfl

/-- Helper: in any commutative ring `K` of characteristic `p > 3`, `3 ≠ 0`. -/
theorem algebra_three_ne_zero {p : ℕ} (K : Type*) [CommRing K] [CharP K p]
    (hp3 : 3 < p) : (3 : K) ≠ 0 := by
  intro h
  have hdvd : p ∣ 3 := (CharP.cast_eq_zero_iff K p 3).mp (by simpa using h)
  exact absurd (Nat.le_of_dvd (by norm_num) hdvd) (by omega)

theorem zmod_three_ne_zero {p : ℕ} (hp3 : 3 < p) : (3 : ZMod p) ≠ 0 :=
  algebra_three_ne_zero (ZMod p) hp3

/-- **Lemma 8.1 (good reduction)**: for every prime `p > 3`, `rubinSilverbergCurve` has good
reduction at `p`, and `g mod p` has degree `12` and is squarefree. -/
theorem rubinSilverbergCurve_hasGoodReductionAt {p : ℕ} (hp : p.Prime) (hp3 : 3 < p) :
    rubinSilverbergCurve.HasGoodReductionAt p := by
  have : Fact p.Prime := ⟨hp⟩
  refine ⟨hp, by omega, ?_, ?_⟩
  · rw [rubinSilverbergCurve_g, rubinSilverbergG_leadingCoeff_int]
    intro hdvd
    have h6 : p ∣ 2 * 3 := by exact_mod_cast hdvd
    rcases hp.dvd_mul.mp h6 with h | h <;> exact absurd (Nat.le_of_dvd (by norm_num) h) (by omega)
  · rw [HyperellipticCurveData.polyK, rubinSilverbergCurve_g]
    exact squarefree_rubinSilverbergG_map (K := ZMod p)
      (two_ne_zero_zmod (by omega)) (zmod_three_ne_zero hp3)

theorem cmCurve_hasGoodReductionAt {p : ℕ} (hp : p.Prime) (hp2 : 2 < p) :
    cmCurve.HasGoodReductionAt p := by
  refine ⟨hp, ?_⟩
  rw [show cmCurve.discr = 64 from rfl]
  intro hdvd
  have h64 : p ∣ 2 ^ 6 := by exact_mod_cast hdvd
  have := Nat.le_of_dvd (by norm_num) (hp.dvd_of_dvd_pow h64)
  omega

end Lemma81

/-! ## Section 8.1: Lemma 8.2 (Three Degree-4 Odd Morphisms) -/

section Lemma82

/-- Helper proving `xNum / xDen` in `ℚ(X)` is nonconstant from an evaluation discrepancy at `2` vs `t₀`. -/
lemma x_nonconst_of_eval_ne {xNum xDen : Polynomial ℤ}
    (hxDen : xDen ≠ 0) (t₀ : ℚ)
    (h1 : (xNum.map (Int.castRingHom ℚ)).eval 2 * (xDen.map (Int.castRingHom ℚ)).eval t₀ ≠
      (xNum.map (Int.castRingHom ℚ)).eval t₀ * (xDen.map (Int.castRingHom ℚ)).eval 2) :
    ∀ c : ℚ, (algebraMap ℚ[X] (RatFunc ℚ)) (xNum.map (Int.castRingHom ℚ)) /
      (algebraMap ℚ[X] (RatFunc ℚ)) (xDen.map (Int.castRingHom ℚ)) ≠ RatFunc.C c := by
  intro c h
  have hxDenQ : xDen.map (Int.castRingHom ℚ) ≠ 0 := fun h0 =>
    hxDen (Polynomial.map_injective (Int.castRingHom ℚ) Int.cast_injective (by simpa using h0))
  have hden0 : (algebraMap ℚ[X] (RatFunc ℚ)) (xDen.map (Int.castRingHom ℚ)) ≠ 0 :=
    RatFunc.algebraMap_ne_zero hxDenQ
  rw [div_eq_iff hden0, ← RatFunc.algebraMap_C c, ← map_mul] at h
  have hpoly : xNum.map (Int.castRingHom ℚ) = Polynomial.C c * xDen.map (Int.castRingHom ℚ) :=
    RatFunc.algebraMap_injective ℚ h
  have e2 := congrArg (Polynomial.eval 2) hpoly
  have e0 := congrArg (Polynomial.eval t₀) hpoly
  simp only [Polynomial.eval_mul, Polynomial.eval_C] at e2 e0
  apply h1
  rw [e2, e0]
  ring

/-- Helper proving `OddMorphismData.mor_eq` for `cmCurve` (`a = -1, b = 0`) from an `ℤ[X]`
polynomial identity `xNum^3 * rDen^2 - xNum * xDen^2 * rDen^2 = rNum^2 * rubinSilverbergG * xDen^3`. -/
lemma cmCurve_mor_eq_of_intPoly (xNum xDen rNum rDen : Polynomial ℤ)
    (hxDen : xDen ≠ 0) (hrDen : rDen ≠ 0)
    (hint : xNum ^ 3 * rDen ^ 2 - xNum * xDen ^ 2 * rDen ^ 2 =
      rNum ^ 2 * rubinSilverbergG * xDen ^ 3) :
    let xR : RatFunc ℚ := (algebraMap ℚ[X] (RatFunc ℚ)) (xNum.map (Int.castRingHom ℚ)) /
      (algebraMap ℚ[X] (RatFunc ℚ)) (xDen.map (Int.castRingHom ℚ))
    let rR : RatFunc ℚ := (algebraMap ℚ[X] (RatFunc ℚ)) (rNum.map (Int.castRingHom ℚ)) /
      (algebraMap ℚ[X] (RatFunc ℚ)) (rDen.map (Int.castRingHom ℚ))
    xR ^ 3 + RatFunc.C (cmCurve.a : ℚ) * xR + RatFunc.C (cmCurve.b : ℚ) =
      (algebraMap ℚ[X] (RatFunc ℚ)) (rubinSilverbergG.map (Int.castRingHom ℚ)) * rR ^ 2 := by
  intro xR rR
  have hxDenQ : xDen.map (Int.castRingHom ℚ) ≠ 0 := fun h0 =>
    hxDen (Polynomial.map_injective (Int.castRingHom ℚ) Int.cast_injective (by simpa using h0))
  have hrDenQ : rDen.map (Int.castRingHom ℚ) ≠ 0 := fun h0 =>
    hrDen (Polynomial.map_injective (Int.castRingHom ℚ) Int.cast_injective (by simpa using h0))
  have hx0 : (algebraMap ℚ[X] (RatFunc ℚ)) (xDen.map (Int.castRingHom ℚ)) ≠ 0 :=
    RatFunc.algebraMap_ne_zero hxDenQ
  have hr0 : (algebraMap ℚ[X] (RatFunc ℚ)) (rDen.map (Int.castRingHom ℚ)) ≠ 0 :=
    RatFunc.algebraMap_ne_zero hrDenQ
  have hcast : cmCurve.a = -1 ∧ cmCurve.b = 0 := ⟨rfl, rfl⟩
  rw [hcast.1, hcast.2]
  simp only [Int.cast_neg, Int.cast_one, Int.cast_zero, map_neg, map_one, map_zero, add_zero]
  dsimp only [xR, rR]
  field_simp [hx0, hr0]
  have hmap := congrArg (fun p : Polynomial ℤ ↦
    (algebraMap ℚ[X] (RatFunc ℚ)) (p.map (Int.castRingHom ℚ))) hint
  simp only [Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_pow,
    map_sub, map_mul, map_pow] at hmap
  linear_combination hmap

/-- Witness that an integer polynomial is nonzero from a nonzero evaluation. -/
lemma poly_int_ne_zero_of_eval {p : Polynomial ℤ} (t : ℤ) (ht : p.eval t ≠ 0) : p ≠ 0 :=
  fun h => ht (h ▸ eval_zero)

/-- First degree-4 odd morphism `ϕ₁(t, w) = (-(t⁴ - 6t² + 1) / (3(t² + 1)²), 2 w / (9(t² + 1)³))`
from `rubinSilverbergCurve` to `cmCurve`. -/
noncomputable def rsMorphism₁ : OddMorphismData cmCurve rubinSilverbergG where
  xNum := -rsA0
  xDen := 3 * (X ^ 2 + 1) ^ 2
  rNum := 2
  rDen := 9 * (X ^ 2 + 1) ^ 3
  xDen_ne_zero := poly_int_ne_zero_of_eval 0 (by norm_num)
  rDen_ne_zero := poly_int_ne_zero_of_eval 0 (by norm_num)
  x_nonconst := x_nonconst_of_eval_ne (poly_int_ne_zero_of_eval 0 (by norm_num)) 0 (by
    unfold rsA0; simp; norm_num)
  mor_eq := cmCurve_mor_eq_of_intPoly (-rsA0) (3 * (X ^ 2 + 1) ^ 2) 2 (9 * (X ^ 2 + 1) ^ 3)
    (poly_int_ne_zero_of_eval 0 (by norm_num)) (poly_int_ne_zero_of_eval 0 (by norm_num))
    (by unfold rubinSilverbergG rsA0 rsA1 rsAm1; ring)

/-- Second degree-4 odd morphism `ϕ₂(t, w) = (-(t⁴ + 6t² + 1) / (3(t² - 1)²), 2 w / (9(t² - 1)³))`
from `rubinSilverbergCurve` to `cmCurve`. -/
noncomputable def rsMorphism₂ : OddMorphismData cmCurve rubinSilverbergG where
  xNum := -rsAm1
  xDen := 3 * (X ^ 2 - 1) ^ 2
  rNum := 2
  rDen := 9 * (X ^ 2 - 1) ^ 3
  xDen_ne_zero := poly_int_ne_zero_of_eval 0 (by norm_num)
  rDen_ne_zero := poly_int_ne_zero_of_eval 0 (by norm_num)
  x_nonconst := x_nonconst_of_eval_ne (poly_int_ne_zero_of_eval 0 (by norm_num)) 0 (by
    unfold rsAm1; simp; norm_num)
  mor_eq := cmCurve_mor_eq_of_intPoly (-rsAm1) (3 * (X ^ 2 - 1) ^ 2) 2 (9 * (X ^ 2 - 1) ^ 3)
    (poly_int_ne_zero_of_eval 0 (by norm_num)) (poly_int_ne_zero_of_eval 0 (by norm_num))
    (by unfold rubinSilverbergG rsA0 rsA1 rsAm1; ring)

/-- Third degree-4 odd morphism `ϕ₃(t, w) = ((t⁴ + 1) / (6 t²), w / (36 t³))`
from `rubinSilverbergCurve` to `cmCurve`. -/
noncomputable def rsMorphism₃ : OddMorphismData cmCurve rubinSilverbergG where
  xNum := rsA1
  xDen := 6 * X ^ 2
  rNum := 1
  rDen := 36 * X ^ 3
  xDen_ne_zero := poly_int_ne_zero_of_eval 1 (by norm_num)
  rDen_ne_zero := poly_int_ne_zero_of_eval 1 (by norm_num)
  x_nonconst := x_nonconst_of_eval_ne (poly_int_ne_zero_of_eval 1 (by norm_num)) 1 (by
    unfold rsA1; simp; norm_num)
  mor_eq := cmCurve_mor_eq_of_intPoly rsA1 (6 * X ^ 2) 1 (36 * X ^ 3)
    (poly_int_ne_zero_of_eval 1 (by norm_num)) (poly_int_ne_zero_of_eval 1 (by norm_num))
    (by unfold rubinSilverbergG rsA0 rsA1 rsAm1; ring)

/-- Indexed family `rsMorphism : Fin 3 → OddMorphismData cmCurve rubinSilverbergCurve.g` of the
three Rubin–Silverberg morphisms (`0 ↦ ϕ₁`, `1 ↦ ϕ₂`, `2 ↦ ϕ₃`). -/
noncomputable def rsMorphism : Fin 3 → OddMorphismData cmCurve rubinSilverbergCurve.g
  | 0 => rsMorphism₁
  | 1 => rsMorphism₂
  | 2 => rsMorphism₃

@[simp] theorem rsMorphism_zero : rsMorphism 0 = rsMorphism₁ := rfl
@[simp] theorem rsMorphism_one : rsMorphism 1 = rsMorphism₂ := rfl
@[simp] theorem rsMorphism_two : rsMorphism 2 = rsMorphism₃ := rfl

section Lemma82Field

variable {K : Type*} [Field K]

private lemma isCoprime_C_left_of_ne_zero {c : K} (hc : c ≠ 0) (p : K[X]) :
    IsCoprime p (C c) :=
  ⟨0, C c⁻¹, by rw [zero_mul, zero_add, ← map_mul, inv_mul_cancel₀ hc, map_one]⟩

variable (h2 : (2 : K) ≠ 0) (h3 : (3 : K) ≠ 0)
include h2 h3

lemma rsMorphism_coprime_any (i : Fin 3) :
    IsCoprime ((rsMorphism i).xNumK K) ((rsMorphism i).xDenK K) := by
  have h8 : (8 : K) ≠ 0 := by rw [show (8 : K) = 2 ^ 3 by norm_num]; exact pow_ne_zero 3 h2
  fin_cases i <;> simp only [rsMorphism, OddMorphismData.xNumK, OddMorphismData.xDenK,
    rsMorphism₁, rsMorphism₂, rsMorphism₃, Polynomial.map_neg, Polynomial.map_mul,
    Polynomial.map_ofNat, Polynomial.map_pow]
  · refine ((isCoprime_C_left_of_ne_zero h3 _).mul_right (.pow_right ?_)).neg_left
    exact isCoprime_of_int_bezout (c := 8) (A := rsA0) (B := X ^ 2 + 1) (U := 1) (V := -(X ^ 2 - 7))
      (by simpa using h8) (by rw [Nat.cast_ofNat]; linear_combination rsA0_xDen1_bezout)
  · refine ((isCoprime_C_left_of_ne_zero h3 _).mul_right (.pow_right ?_)).neg_left
    exact isCoprime_of_int_bezout (c := 8) (A := rsAm1) (B := X ^ 2 - 1) (U := 1) (V := -(X ^ 2 + 7))
      (by simpa using h8) (by rw [Nat.cast_ofNat]; linear_combination rsAm1_xDen2_bezout)
  · refine (isCoprime_C_left_of_ne_zero (not_zero_of_two_three h2 h3) _).mul_right (.pow_right ?_)
    exact isCoprime_of_int_bezout (c := 1) (A := rsA1) (B := X) (U := 1) (V := -X ^ 3)
      (by rw [Nat.cast_one]; exact one_ne_zero) (by rw [Nat.cast_one]; linear_combination rsA1_X_bezout)

lemma rsMorphism_max_natDegree_any (i : Fin 3) :
    max ((rsMorphism i).xNumK K).natDegree ((rsMorphism i).xDenK K).natDegree = 4 := by
  fin_cases i <;> simp only [rsMorphism, OddMorphismData.xNumK, OddMorphismData.xDenK,
    rsMorphism₁, rsMorphism₂, rsMorphism₃, rsA0, rsA1, rsAm1, Polynomial.map_neg, natDegree_neg,
    Polynomial.map_add, Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X,
    Polynomial.map_mul, Polynomial.map_ofNat, Polynomial.map_one]
  · rw [show (3 : K[X]) * (X ^ 2 + 1) ^ 2 = C (3 : K) * (X ^ 4 + C (2 : K) * X ^ 2 + 1) by
        simp only [Polynomial.C_ofNat]; ring, natDegree_C_mul h3]
    rw [show (X ^ 4 - 6 * X ^ 2 + 1 : K[X]).natDegree = 4 by compute_degree!,
      show (X ^ 4 + C (2 : K) * X ^ 2 + 1 : K[X]).natDegree = 4 by compute_degree!, max_self]
  · rw [show (3 : K[X]) * (X ^ 2 - 1) ^ 2 = C (3 : K) * (X ^ 4 - C (2 : K) * X ^ 2 + 1) by
        simp only [Polynomial.C_ofNat]; ring, natDegree_C_mul h3]
    rw [show (X ^ 4 + 6 * X ^ 2 + 1 : K[X]).natDegree = 4 by compute_degree!,
      show (X ^ 4 - C (2 : K) * X ^ 2 + 1 : K[X]).natDegree = 4 by compute_degree!, max_self]
  · rw [show (6 : K[X]) * X ^ 2 = C (6 : K) * X ^ 2 by simp [Polynomial.C_ofNat],
      natDegree_C_mul (not_zero_of_two_three h2 h3)]
    rw [show (X ^ 4 + 1 : K[X]).natDegree = 4 by compute_degree!,
      show (X ^ 2 : K[X]).natDegree = 2 by compute_degree!]
    norm_num

end Lemma82Field

private lemma not_dvd_coeff_of_gt3 {p : ℕ} (hp : p.Prime) (hp3 : 3 < p) :
    (¬ (p : ℤ) ∣ 3) ∧ (¬ (p : ℤ) ∣ 9) ∧ (¬ (p : ℤ) ∣ 6) ∧ (¬ (p : ℤ) ∣ 36) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> intro hd
  · have h1 : p ∣ 3 := by exact_mod_cast hd
    have := Nat.le_of_dvd (by norm_num) h1; omega
  · have h1 : p ∣ 3 ^ 2 := by exact_mod_cast hd
    have := Nat.le_of_dvd (by norm_num) (hp.dvd_of_dvd_pow h1); omega
  · have h1 : p ∣ 2 * 3 := by exact_mod_cast hd
    rcases hp.dvd_mul.mp h1 with h | h <;> exact absurd (Nat.le_of_dvd (by norm_num) h) (by omega)
  · have h1 : p ∣ 6 ^ 2 := by exact_mod_cast hd
    have h6 : p ∣ 2 * 3 := hp.dvd_of_dvd_pow h1
    rcases hp.dvd_mul.mp h6 with h | h <;> exact absurd (Nat.le_of_dvd (by norm_num) h) (by omega)

private lemma xDen_leadingCoeff_rsMorphism (i : Fin 3) :
    ((rsMorphism i).xDen.leadingCoeff = 3 ∧ i ≠ 2) ∨
      ((rsMorphism i).xDen.leadingCoeff = 6 ∧ i = 2) := by
  fin_cases i
  · refine Or.inl ⟨?_, by decide⟩
    dsimp [rsMorphism, rsMorphism₁]
    rw [show (3 * (X ^ 2 + 1) ^ 2 : Polynomial ℤ) = 3 * X ^ 4 + 6 * X ^ 2 + 3 by ring,
      Polynomial.leadingCoeff, show (3 * X ^ 4 + 6 * X ^ 2 + 3 : Polynomial ℤ).natDegree = 4 by compute_degree!]
    compute_degree!
  · refine Or.inl ⟨?_, by decide⟩
    dsimp [rsMorphism, rsMorphism₂]
    rw [show (3 * (X ^ 2 - 1) ^ 2 : Polynomial ℤ) = 3 * X ^ 4 - 6 * X ^ 2 + 3 by ring,
      Polynomial.leadingCoeff, show (3 * X ^ 4 - 6 * X ^ 2 + 3 : Polynomial ℤ).natDegree = 4 by compute_degree!]
    compute_degree!
  · refine Or.inr ⟨?_, rfl⟩
    dsimp [rsMorphism, rsMorphism₃]
    rw [Polynomial.leadingCoeff, show (6 * X ^ 2 : Polynomial ℤ).natDegree = 2 by compute_degree!]
    compute_degree!

private lemma rDen_leadingCoeff_rsMorphism (i : Fin 3) :
    ((rsMorphism i).rDen.leadingCoeff = 9 ∧ i ≠ 2) ∨
      ((rsMorphism i).rDen.leadingCoeff = 36 ∧ i = 2) := by
  fin_cases i
  · refine Or.inl ⟨?_, by decide⟩
    dsimp [rsMorphism, rsMorphism₁]
    rw [show (9 * (X ^ 2 + 1) ^ 3 : Polynomial ℤ) = 9 * X ^ 6 + 27 * X ^ 4 + 27 * X ^ 2 + 9 by ring,
      Polynomial.leadingCoeff,
      show (9 * X ^ 6 + 27 * X ^ 4 + 27 * X ^ 2 + 9 : Polynomial ℤ).natDegree = 6 by compute_degree!]
    compute_degree!
  · refine Or.inl ⟨?_, by decide⟩
    dsimp [rsMorphism, rsMorphism₂]
    rw [show (9 * (X ^ 2 - 1) ^ 3 : Polynomial ℤ) = 9 * X ^ 6 - 27 * X ^ 4 + 27 * X ^ 2 - 9 by ring,
      Polynomial.leadingCoeff,
      show (9 * X ^ 6 - 27 * X ^ 4 + 27 * X ^ 2 - 9 : Polynomial ℤ).natDegree = 6 by compute_degree!]
    compute_degree!
  · refine Or.inr ⟨?_, rfl⟩
    dsimp [rsMorphism, rsMorphism₃]
    rw [Polynomial.leadingCoeff, show (36 * X ^ 3 : Polynomial ℤ).natDegree = 3 by compute_degree!]
    compute_degree!

/-- **Lemma 8.2 (good reduction)**: for every prime `p > 3` and every `i : Fin 3`,
`rsMorphism i` has good reduction at `p` and satisfies `(H1)`. -/
theorem rsMorphism_hasGoodReductionAt (i : Fin 3) {p : ℕ} (hp : p.Prime) (hp3 : 3 < p) :
    (rsMorphism i).HasGoodReductionAt (C := rubinSilverbergCurve) p := by
  have : Fact p.Prime := ⟨hp⟩
  have h2Z : (2 : ZMod p) ≠ 0 := two_ne_zero_zmod (by omega)
  have h3Z : (3 : ZMod p) ≠ 0 := zmod_three_ne_zero hp3
  have hnd := not_dvd_coeff_of_gt3 hp hp3
  exact
    { elliptic_good := cmCurve_hasGoodReductionAt hp (by omega)
      curve_good := rubinSilverbergCurve_hasGoodReductionAt hp hp3
      xDen_lc_not_dvd := by
        rcases xDen_leadingCoeff_rsMorphism i with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h]
        exacts [hnd.1, hnd.2.2.1]
      rDen_lc_not_dvd := by
        rcases rDen_leadingCoeff_rsMorphism i with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h]
        exacts [hnd.2.1, hnd.2.2.2]
      coprime_rat := rsMorphism_coprime_any (K := ℚ) (by norm_num) (by norm_num) i
      coprime_zmod := rsMorphism_coprime_any (K := ZMod p) h2Z h3Z i
      max_natDegree_eq := by
        rw [rsMorphism_max_natDegree_any (K := ZMod p) h2Z h3Z i,
          rsMorphism_max_natDegree_any (K := ℚ) (by norm_num) (by norm_num) i] }

end Lemma82

/-! ## Section 8.1: Nonsquareness, Degree 4, and Compatibility with `rsPoint` -/

section Lemma82More

section Lemma82ImplicitK

variable {K : Type*} [Field K]

/-- If `p ∈ K[X]` is squarefree of positive degree and `c ∈ Kˣ`, then `c * p` is not a square in
`K(X)`. -/
theorem not_isSquare_const_mul_squarefree_ratFunc {c : K} (hc : c ≠ 0)
    {p : K[X]} (hp : Squarefree p) (hdeg : 0 < p.natDegree) :
    ¬ IsSquare (RatFunc.C c * algebraMap K[X] (RatFunc K) p) := by
  rintro ⟨r, hr⟩
  obtain ⟨q, hq, hqdvd⟩ := WfDvdMonoid.exists_irreducible_factor
    (Polynomial.not_isUnit_of_natDegree_pos p hdeg) hp.ne_zero
  let P := TauCeti.Place.adicOfIrreducible hq
  have hc0 : (RatFunc.C c : RatFunc K) ≠ 0 := by
    rw [← RatFunc.algebraMap_C c]; exact RatFunc.algebraMap_ne_zero (C_ne_zero.mpr hc)
  have hord_lhs : P.ord (RatFunc.C c * algebraMap K[X] (RatFunc K) p) = 1 := by
    rw [P.ord_mul hc0 (RatFunc.algebraMap_ne_zero hp.ne_zero),
      P.ord_eq_zero_of_isAlgebraic (by rw [← RatFunc.algebraMap_eq_C]; exact isAlgebraic_algebraMap c),
      zero_add, TauCeti.Place.ord_adicOfIrreducible_algebraMap_of_squarefree hq hp]
    simp [hqdvd]
  have hord_rhs : P.ord (r * r) = 2 * P.ord r := by rw [← sq, P.ord_pow]; simp
  rw [hr, hord_rhs] at hord_lhs
  omega

section Lemma82CharNe2

variable (h2 : (2 : K) ≠ 0)
include h2

/-- Over any field `K` of characteristic not `2` or `3` and any `d ∈ Kˣ`, `cmCurve.twistCurve d`
is an elliptic curve. -/
theorem rsTwist_isElliptic {d : K} (hd : d ≠ 0) : (cmCurve.twistCurve d).IsElliptic :=
  cmCurve_twist_isElliptic h2 hd

section Lemma82CharNe23

variable (h3 : (3 : K) ≠ 0)
include h3

/-- Over any field `K` of characteristic not `2` or `3` and any `d ∈ Kˣ`, `twistCurvePoly K gK d`
is irreducible over `K(t)`. -/
theorem irreducible_twistCurvePoly_rubinSilverberg {d : K} (hd : d ≠ 0) :
    Irreducible (twistCurvePoly K (rubinSilverbergCurve.g.map (Int.castRingHom K)) d) :=
  irreducible_twistCurvePoly K (squarefree_rubinSilverbergG_map h2 h3)
    (by rw [rubinSilverbergG_map_natDegree h2 h3]; omega) hd

theorem rsMorphism_xDenK_ne_zero (i : Fin 3) : (rsMorphism i).xDenK K ≠ 0 := by
  fin_cases i
  · intro h0; have := congrArg (Polynomial.eval 0) h0
    simp [OddMorphismData.xDenK, rsMorphism₁, h3] at this
  · intro h0; have := congrArg (Polynomial.eval 0) h0
    simp [OddMorphismData.xDenK, rsMorphism₂, h3] at this
  · intro h0; have := congrArg (Polynomial.eval 1) h0
    simp [OddMorphismData.xDenK, rsMorphism₃, not_zero_of_two_three h2 h3] at this

theorem rsMorphism_rDenK_ne_zero (i : Fin 3) : (rsMorphism i).rDenK K ≠ 0 := by
  fin_cases i
  · intro h0; have := congrArg (Polynomial.eval 0) h0
    simp [OddMorphismData.rDenK, rsMorphism₁] at this
    exact h3 (mul_self_eq_zero.mp (by linear_combination this))
  · intro h0; have := congrArg (Polynomial.eval 0) h0
    simp [OddMorphismData.rDenK, rsMorphism₂] at this
    exact h3 (mul_self_eq_zero.mp (by linear_combination this))
  · intro h0; have := congrArg (Polynomial.eval 1) h0
    simp [OddMorphismData.rDenK, rsMorphism₃] at this
    exact mul_ne_zero h2 h3 (mul_self_eq_zero.mp (by linear_combination this))

theorem rsMorphism_xRat_ne_C (i : Fin 3) (c : K) :
    (rsMorphism i).xRat K ≠ RatFunc.C c := by
  intro h
  have hxden_rf : algebraMap K[X] (RatFunc K) ((rsMorphism i).xDenK K) ≠ 0 :=
    RatFunc.algebraMap_ne_zero (rsMorphism_xDenK_ne_zero h2 h3 i)
  rw [OddMorphismData.xRat, div_eq_iff hxden_rf, ← RatFunc.algebraMap_C c, ← map_mul] at h
  have hpoly : (rsMorphism i).xNumK K = C c * (rsMorphism i).xDenK K :=
    RatFunc.algebraMap_injective K h
  obtain ⟨u, v, huv⟩ := rsMorphism_coprime_any h2 h3 i
  have hdeg_den : ((rsMorphism i).xDenK K).natDegree = 0 :=
    natDegree_eq_zero_of_isUnit (isUnit_of_dvd_one ⟨u * C c + v, by rw [hpoly] at huv; linear_combination huv.symm⟩)
  have hdeg_num : ((rsMorphism i).xNumK K).natDegree = 0 := by
    rw [hpoly]
    by_cases hc0 : c = 0
    · simp [hc0]
    · rw [natDegree_C_mul hc0, hdeg_den]
  have hmax := rsMorphism_max_natDegree_any h2 h3 i
  rw [hdeg_den, hdeg_num, max_self] at hmax
  omega

end Lemma82CharNe23

end Lemma82CharNe2

end Lemma82ImplicitK

section RSPullbackExplicitA

variable (K : Type*) [Field K] (h2 : (2 : K) ≠ 0) (h3 : (3 : K) ≠ 0)
  (d : K) (hd : d ≠ 0)
  [Fact (Irreducible (twistCurvePoly K (rubinSilverbergCurve.g.map (Int.castRingHom K)) d))]
include h2 h3 hd

/-- Pullback algebra homomorphism `φᵢ : K(E_d) →ₐ[K] K(C_d)` for `i : Fin 3`. -/
noncomputable def rsPullback (i : Fin 3) :
    (cmCurve.twistCurve d).toAffine.FunctionField →ₐ[K]
      HyperellipticField K (rubinSilverbergCurve.g.map (Int.castRingHom K)) d :=
  (rsMorphism i).pullbackAlgHom K d
    (rsMorphism_xDenK_ne_zero h2 h3 i)
    (rsMorphism_rDenK_ne_zero h2 h3 i)
    ((rsMorphism i).twistXRat_ne_C_of_xRat_ne_C hd (rsMorphism_xRat_ne_C h2 h3 i))

/-- **Lemma 8.2 (degree 4)**: each `rsPullback` induces a degree-`4` field extension. -/
theorem rsPullback_finrank_eq_four (i : Fin 3) :
    Module.finrank (rsPullback K h2 h3 d hd i).fieldRange
      (HyperellipticField K (rubinSilverbergCurve.g.map (Int.castRingHom K)) d) = 4 := by
  rw [rsPullback, (rsMorphism i).finrank_pullbackAlgHom K hd
    (rsMorphism_xDenK_ne_zero h2 h3 i) (rsMorphism_rDenK_ne_zero h2 h3 i)
    (rsMorphism_xRat_ne_C h2 h3 i),
    OddMorphismData.xRat, finrank_ratFunc_div_eq_max_natDegree
      (rsMorphism_xDenK_ne_zero h2 h3 i) (rsMorphism_coprime_any h2 h3 i)
      (by rw [rsMorphism_max_natDegree_any h2 h3 i]; norm_num)]
  exact rsMorphism_max_natDegree_any h2 h3 i

/-- **Lemma 8.2 (ι anti-commutation)**: `ϕᵢ ∘ ι = [-1] ∘ ϕᵢ` on function fields. -/
theorem rsPullback_comp_hyperellipticInv (i : Fin 3) :
    ((HyperellipticField.hyperellipticInv K
        (rubinSilverbergCurve.g.map (Int.castRingHom K)) d).toAlgHom.restrictScalars K).comp
        (rsPullback K h2 h3 d hd i) =
      (rsPullback K h2 h3 d hd i).comp
        (TauCeti.Isogeny.negIsogeny (cmCurve.twistCurve d).toAffine).fieldPullback :=
  (rsMorphism i).hyperellipticInv_comp_pullbackAlgHom K d
    (rsMorphism_xDenK_ne_zero h2 h3 i) (rsMorphism_rDenK_ne_zero h2 h3 i)
    ((rsMorphism i).twistXRat_ne_C_of_xRat_ne_C hd (rsMorphism_xRat_ne_C h2 h3 i))

end RSPullbackExplicitA

lemma cmCurve_twist_baseChange (K F : Type*) [Field K] [Field F] [Algebra K F] (d : K) :
    (cmCurve.twistCurve d).toAffine.baseChange F = (cmCurve.twistCurve (algebraMap K F d)).toAffine := by
  ext <;> simp [EllipticModelℤ.twistCurve, cmCurve]

lemma cmCurve_twist_nonsingular_of_transcendental {K F : Type*} [Field K] [Field F]
    [Algebra K F] (h2 : (2 : K) ≠ 0) {d : K} (hd : d ≠ 0) {x y : F}
    (heq : y ^ 2 = x ^ 3 - (algebraMap K F d) ^ 2 * x)
    (_hx : Transcendental K x) :
    ((cmCurve.twistCurve d).toAffine.baseChange F).Nonsingular x y := by
  have h2F : (2 : F) ≠ 0 := by
    rw [← map_ofNat (algebraMap K F) 2]; exact (_root_.map_ne_zero (algebraMap K F)).mpr h2
  rw [cmCurve_twist_baseChange]
  exact (cmCurve_twist_nonsingular_iff h2F ((_root_.map_ne_zero _).mpr hd) x y).mpr heq

lemma rsPullback_equation {K : Type*} [Field K] (h2 : (2 : K) ≠ 0) (h3 : (3 : K) ≠ 0)
    (d : K) (hd : d ≠ 0)
    [Fact (Irreducible (twistCurvePoly K (rubinSilverbergCurve.g.map (Int.castRingHom K)) d))]
    (i : Fin 3) :
    let F := HyperellipticField K (rubinSilverbergCurve.g.map (Int.castRingHom K)) d
    (rsPullback K h2 h3 d hd i (cmCurve.twistCurve d).toAffine.genericY) ^ 2 =
      (rsPullback K h2 h3 d hd i (cmCurve.twistCurve d).toAffine.genericX) ^ 3 -
        (algebraMap K F d) ^ 2 *
          (rsPullback K h2 h3 d hd i (cmCurve.twistCurve d).toAffine.genericX) := by
  intro F
  have heq := (cmCurve.twistCurve d).toAffine.equation_genericX_genericY
  rw [cmCurve_twist_baseChange, cmCurve_twist_equation_iff] at heq
  have hmap := congrArg (rsPullback K h2 h3 d hd i) heq
  have hcd : rsPullback K h2 h3 d hd i
      (algebraMap K (cmCurve.twistCurve d).toAffine.FunctionField d) = algebraMap K F d :=
    (rsPullback K h2 h3 d hd i).commutes d
  simpa only [map_sub, map_mul, map_pow, hcd] using hmap

section RSPullbackExplicitB

variable (K : Type*) [Field K] (h2 : (2 : K) ≠ 0) (h3 : (3 : K) ≠ 0)
  (d : K) (hd : d ≠ 0)
  [Fact (Irreducible (twistCurvePoly K (rubinSilverbergCurve.g.map (Int.castRingHom K)) d))]
include h2 h3 hd

/-- Generic point on `cmCurve.twistCurve d` over `HyperellipticField K gK d` induced by
`rsMorphism i`. -/
noncomputable def rsGenericPoint (i : Fin 3) :
    ((cmCurve.twistCurve d).toAffine.baseChange
      (HyperellipticField K (rubinSilverbergCurve.g.map (Int.castRingHom K)) d)).Point :=
  let φ := rsPullback K h2 h3 d hd i
  let W := (cmCurve.twistCurve d).toAffine
  have hx : Transcendental K (φ W.genericX) :=
    Transcendental.algHom φ φ.toRingHom.injective (WeierstrassCurve.Affine.transcendental_genericX W)
  .some (φ W.genericX) (φ W.genericY)
    (cmCurve_twist_nonsingular_of_transcendental h2 hd (rsPullback_equation h2 h3 d hd i) hx)

theorem morphismDeg_rsGenericPoint (i : Fin 3) :
    let _ : (cmCurve.twistCurve d).IsElliptic := rsTwist_isElliptic h2 hd
    morphismDeg (k := K)
      (F := HyperellipticField K (rubinSilverbergCurve.g.map (Int.castRingHom K)) d)
      (W := (cmCurve.twistCurve d).toAffine) (rsGenericPoint K h2 h3 d hd i) = 4 := by
  have _ : (cmCurve.twistCurve d).IsElliptic := rsTwist_isElliptic h2 hd
  set F := HyperellipticField K (rubinSilverbergCurve.g.map (Int.castRingHom K)) d
  set W := (cmCurve.twistCurve d).toAffine
  set φ := rsPullback K h2 h3 d hd i
  have heq : (W.baseChange F).Equation (φ W.genericX) (φ W.genericY) := by
    rw [cmCurve_twist_baseChange, cmCurve_twist_equation_iff]
    exact rsPullback_equation h2 h3 d hd i
  have hx : Transcendental K (φ W.genericX) :=
    Transcendental.algHom φ φ.toRingHom.injective (WeierstrassCurve.Affine.transcendental_genericX W)
  dsimp only [rsGenericPoint]
  rw [morphismDeg_some_of_transcendental
    (cmCurve_twist_nonsingular_of_transcendental h2 hd (rsPullback_equation h2 h3 d hd i) hx) hx,
    ← WeierstrassCurve.Affine.eq_functionFieldLift heq hx φ rfl rfl]
  exact rsPullback_finrank_eq_four K h2 h3 d hd i

end RSPullbackExplicitB

lemma cmCurve_isElliptic {K : Type*} [Field K] (h2 : (2 : K) ≠ 0) :
    (cmCurve.toWeierstrassCurve K).IsElliptic := by
  have he := cmCurve_twist_isElliptic h2 (one_ne_zero : (1 : K) ≠ 0)
  have hW : (cmCurve.twistCurve (1 : K)).toAffine = cmCurve.toWeierstrassCurve K := by
    ext <;> simp [cmCurve, EllipticModelℤ.twistCurve, EllipticModelℤ.toWeierstrassCurve]
  rwa [← hW]

/-- `rsMorphism₁,₂,₃.evalAffinePoint` agree with the explicit Rubin–Silverberg points
`rsPoint₁, rsPoint₂, rsPoint₃` from `Kummer.External`. -/
theorem rsMorphism_evalAffinePoint_eq {K : Type*} [Field K] (h2 : (2 : K) ≠ 0) (h3 : (3 : K) ≠ 0)
    (d : K) (hd : d ≠ 0) [hE : (cmCurve.twistCurve d).IsElliptic]
    {t w : K} (ht : t * (t ^ 4 - 1) ≠ 0)
    (hcurve : d * w ^ 2 = eval t (rubinSilverbergCurve.g.map (Int.castRingHom K)))
    (hxDen1 : eval t (rsMorphism₁.xDenK K) ≠ 0) (hrDen1 : eval t (rsMorphism₁.rDenK K) ≠ 0)
    (hxDen2 : eval t (rsMorphism₂.xDenK K) ≠ 0) (hrDen2 : eval t (rsMorphism₂.rDenK K) ≠ 0)
    (hxDen3 : eval t (rsMorphism₃.xDenK K) ≠ 0) (hrDen3 : eval t (rsMorphism₃.rDenK K) ≠ 0) :
    let pt : HyperellipticAffinePoint (rubinSilverbergCurve.g.map (Int.castRingHom K)) d :=
      ⟨t, w, hcurve⟩
    @OddMorphismData.evalAffinePoint cmCurve rubinSilverbergG rsMorphism₁ K _
      (cmCurve_isElliptic h2) d hd pt hxDen1 hrDen1 = rsPoint₁ d h2 h3 ht hcurve ∧
    @OddMorphismData.evalAffinePoint cmCurve rubinSilverbergG rsMorphism₂ K _
      (cmCurve_isElliptic h2) d hd pt hxDen2 hrDen2 = rsPoint₂ d h2 h3 ht hcurve ∧
    @OddMorphismData.evalAffinePoint cmCurve rubinSilverbergG rsMorphism₃ K _
      (cmCurve_isElliptic h2) d hd pt hxDen3 hrDen3 = rsPoint₃ d h2 h3 ht hcurve := by
  have ht0 : t ≠ 0 := left_ne_zero_of_mul ht
  have ht4 : t ^ 4 - 1 ≠ 0 := right_ne_zero_of_mul ht
  have ht2_p : t ^ 2 + 1 ≠ 0 := fun h => ht4 (by linear_combination (t ^ 2 - 1) * h)
  have ht2_m : t ^ 2 - 1 ≠ 0 := fun h => ht4 (by linear_combination (t ^ 2 + 1) * h)
  have h6 : (6 : K) ≠ 0 := not_zero_of_two_three h2 h3
  have h9 : (9 : K) ≠ 0 := fun h => h3 (mul_self_eq_zero.mp (by linear_combination h))
  have h36 : (36 : K) ≠ 0 := fun h => h6 (mul_self_eq_zero.mp (by linear_combination h))
  refine ⟨?_, ?_, ?_⟩ <;>
    (dsimp only [OddMorphismData.evalAffinePoint, rsPoint₁, rsPoint₂, rsPoint₃];
     change WeierstrassCurve.Affine.Point.some _ _ _ = WeierstrassCurve.Affine.Point.some _ _ _;
     rw [WeierstrassCurve.Affine.Point.some.injEq];
     simp only [rsMorphism₁, rsMorphism₂, rsMorphism₃, rsA0, rsA1, rsAm1,
       OddMorphismData.xNumK, OddMorphismData.xDenK, OddMorphismData.rNumK, OddMorphismData.rDenK,
       Polynomial.map_neg, Polynomial.map_add, Polynomial.map_sub, Polynomial.map_mul,
       Polynomial.map_pow, Polynomial.map_X, Polynomial.map_ofNat, Polynomial.map_one,
       eval_neg, eval_add, eval_sub, eval_mul, eval_pow, eval_X, eval_ofNat, eval_one];
     constructor)
  · ring
  · field_simp [h9, ht2_p]
  · ring
  · field_simp [h9, ht2_m]
  · trivial
  · field_simp [h36, ht0]

end Lemma82More

/-! ## Section 8.1: Lemma 8.3 (Involutions `τ`, `σ` and Quadratic Degree Form) -/

section Lemma83

section RatFuncInvolutions

variable (K : Type*) [Field K]

lemma ratFunc_adjoin_neg_X_eq_top : K⟮(-RatFunc.X : RatFunc K)⟯ = ⊤ := by
  refine top_le_iff.mp ?_
  rw [← RatFunc.adjoin_X (K := K), IntermediateField.adjoin_le_iff]
  rintro z rfl
  simpa using neg_mem (IntermediateField.subset_adjoin K {(-RatFunc.X : RatFunc K)} (Set.mem_singleton _))

lemma ratFunc_adjoin_inv_X_eq_top : K⟮(RatFunc.X : RatFunc K)⁻¹⟯ = ⊤ := by
  refine top_le_iff.mp ?_
  rw [← RatFunc.adjoin_X (K := K), IntermediateField.adjoin_le_iff]
  rintro z rfl
  simpa using inv_mem (IntermediateField.subset_adjoin K {(RatFunc.X : RatFunc K)⁻¹} (Set.mem_singleton _))

/-- The involution `t ↦ -t` on `K(t)`. -/
noncomputable def tauRatFunc : RatFunc K ≃ₐ[K] RatFunc K :=
  @RatFunc.algEquivOfAdjoinEqTop K _ (RatFunc K) _ _ ⟨RatFunc.X, RatFunc.transcendental_X⟩ _
    (ratFunc_adjoin_neg_X_eq_top K)

/-- The involution `t ↦ t⁻¹` on `K(t)`. -/
noncomputable def sigmaRatFunc : RatFunc K ≃ₐ[K] RatFunc K :=
  @RatFunc.algEquivOfAdjoinEqTop K _ (RatFunc K) _ _ ⟨RatFunc.X, RatFunc.transcendental_X⟩ _
    (ratFunc_adjoin_inv_X_eq_top K)

@[simp]
theorem tauRatFunc_X : tauRatFunc K RatFunc.X = -RatFunc.X :=
  @RatFunc.algEquivOfAdjoinEqTop_X K _ (RatFunc K) _ _ ⟨RatFunc.X, RatFunc.transcendental_X⟩ _ _

@[simp]
theorem sigmaRatFunc_X : sigmaRatFunc K RatFunc.X = (RatFunc.X)⁻¹ :=
  @RatFunc.algEquivOfAdjoinEqTop_X K _ (RatFunc K) _ _ ⟨RatFunc.X, RatFunc.transcendental_X⟩ _ _

@[simp]
theorem tauRatFunc_C (c : K) : tauRatFunc K (RatFunc.C c) = RatFunc.C c := by
  rw [← RatFunc.algebraMap_eq_C]; exact (tauRatFunc K).commutes c

@[simp]
theorem sigmaRatFunc_C (c : K) : sigmaRatFunc K (RatFunc.C c) = RatFunc.C c := by
  rw [← RatFunc.algebraMap_eq_C]; exact (sigmaRatFunc K).commutes c

@[simp]
theorem tauRatFunc_involutive (z : RatFunc K) : tauRatFunc K (tauRatFunc K z) = z :=
  AlgEquiv.congr_fun (RatFunc.algEquiv_ext (by simp) :
    (tauRatFunc K).trans (tauRatFunc K) = AlgEquiv.refl) z

@[simp]
theorem sigmaRatFunc_involutive (z : RatFunc K) : sigmaRatFunc K (sigmaRatFunc K z) = z :=
  AlgEquiv.congr_fun (RatFunc.algEquiv_ext (by simp) :
    (sigmaRatFunc K).trans (sigmaRatFunc K) = AlgEquiv.refl) z

theorem tauRatFunc_algebraMap (p : K[X]) :
    tauRatFunc K (algebraMap K[X] (RatFunc K) p) =
      algebraMap K[X] (RatFunc K) (p.comp (-X)) := by
  let f₁ : K[X] →ₐ[K] RatFunc K :=
    (tauRatFunc K).toAlgHom.comp (IsScalarTower.toAlgHom K K[X] (RatFunc K))
  let f₂ : K[X] →ₐ[K] RatFunc K :=
    (IsScalarTower.toAlgHom K K[X] (RatFunc K)).comp (Polynomial.aeval (-X : K[X]))
  exact AlgHom.congr_fun (Polynomial.algHom_ext (by simp [f₁, f₂]) : f₁ = f₂) p

theorem tauRatFunc_rsG :
    tauRatFunc K (algebraMap K[X] (RatFunc K) (rubinSilverbergCurve.g.map (Int.castRingHom K))) =
      algebraMap K[X] (RatFunc K) (rubinSilverbergCurve.g.map (Int.castRingHom K)) := by
  rw [tauRatFunc_algebraMap, rubinSilverbergCurve_g]
  congr 1
  simpa [Polynomial.map_comp] using congrArg (Polynomial.map (Int.castRingHom K)) rsG_even

theorem sigmaRatFunc_rsG :
    sigmaRatFunc K
        (algebraMap K[X] (RatFunc K) (rubinSilverbergCurve.g.map (Int.castRingHom K))) =
      ((RatFunc.X : RatFunc K)⁻¹ ^ 6) ^ 2 *
        algebraMap K[X] (RatFunc K) (rubinSilverbergCurve.g.map (Int.castRingHom K)) := by
  rw [rubinSilverbergCurve_g, rubinSilverbergG_map_eq_expanded]
  simp only [map_mul, map_sub, map_add, map_pow, map_one, map_ofNat,
    RatFunc.algebraMap_X, sigmaRatFunc_X]
  field_simp [RatFunc.X_ne_zero]
  ring

end RatFuncInvolutions

section HyperellipticLift

variable {K : Type*} [Field K] {gK : K[X]} {d : K}

/-- Underlying ring homomorphism lifting `α` on `K(t)` and `w ↦ s * w` on `HyperellipticField`. -/
noncomputable def liftInvolutionToHyperellipticRingHom
    (α : RatFunc K ≃ₐ[K] RatFunc K) (s : RatFunc K)
    (hs : α (algebraMap K[X] (RatFunc K) gK) = s ^ 2 * algebraMap K[X] (RatFunc K) gK) :
    HyperellipticField K gK d →+* HyperellipticField K gK d :=
  let F := HyperellipticField K gK d
  let ι := algebraMap (RatFunc K) F
  let f0 : RatFunc K →+* F := ι.comp α.toRingHom
  let y0 : F := ι s * AdjoinRoot.root (twistCurvePoly K gK d)
  have hpoly : algebraMap K[X] (RatFunc K) (C d * gK) =
      RatFunc.C d * algebraMap K[X] (RatFunc K) gK := by
    rw [map_mul, RatFunc.algebraMap_C]
  have hw2 : (AdjoinRoot.root (twistCurvePoly K gK d)) ^ 2 =
      ι (RatFunc.C d * algebraMap K[X] (RatFunc K) gK) := by
    have hroot := AdjoinRoot.eval₂_root (twistCurvePoly K gK d)
    conv_lhs at hroot => arg 3; rw [twistCurvePoly_eq]
    simp only [Polynomial.eval₂_sub, Polynomial.eval₂_X_pow, Polynomial.eval₂_C, sub_eq_zero] at hroot
    change (AdjoinRoot.root (twistCurvePoly K gK d)) ^ 2 = ι (algebraMap K[X] (RatFunc K) (C d * gK)) at hroot
    rwa [hpoly] at hroot
  have hy0 : Polynomial.eval₂ f0 y0 (twistCurvePoly K gK d) = 0 := by
    conv_lhs => arg 3; rw [twistCurvePoly_eq]
    simp only [Polynomial.eval₂_sub, Polynomial.eval₂_X_pow, Polynomial.eval₂_C]
    have hαc : α (RatFunc.C d) = RatFunc.C d := by
      rw [← RatFunc.algebraMap_eq_C]; exact α.commutes d
    rw [mul_pow, hw2, sub_eq_zero]
    have hf0 : f0 (algebraMap K[X] (RatFunc K) (C d * gK)) =
        ι (α (RatFunc.C d) * α (algebraMap K[X] (RatFunc K) gK)) := by
      rw [hpoly]; dsimp only [f0]; simp [map_mul]
    rw [hf0, hαc, hs]
    simp only [← map_mul, ← map_pow]
    congr 1; ring
  AdjoinRoot.lift f0 y0 hy0

private lemma liftInvolutionToHyperellipticRingHom_algebraMap
    (α : RatFunc K ≃ₐ[K] RatFunc K) (s : RatFunc K)
    (hs : α (algebraMap K[X] (RatFunc K) gK) = s ^ 2 * algebraMap K[X] (RatFunc K) gK)
    (r : RatFunc K) :
    liftInvolutionToHyperellipticRingHom α s hs (algebraMap (RatFunc K) (HyperellipticField K gK d) r) =
      algebraMap (RatFunc K) (HyperellipticField K gK d) (α r) := by
  dsimp only [liftInvolutionToHyperellipticRingHom]
  change AdjoinRoot.lift _ _ _ (AdjoinRoot.of _ r) = _
  rw [AdjoinRoot.lift_of]; rfl

private lemma liftInvolutionToHyperellipticRingHom_root
    (α : RatFunc K ≃ₐ[K] RatFunc K) (s : RatFunc K)
    (hs : α (algebraMap K[X] (RatFunc K) gK) = s ^ 2 * algebraMap K[X] (RatFunc K) gK) :
    liftInvolutionToHyperellipticRingHom α s hs (AdjoinRoot.root (twistCurvePoly K gK d)) =
      algebraMap (RatFunc K) (HyperellipticField K gK d) s * AdjoinRoot.root (twistCurvePoly K gK d) := by
  dsimp only [liftInvolutionToHyperellipticRingHom]
  rw [AdjoinRoot.lift_root]

/-- Helper lifting an involution `α` of `K(t)` satisfying `α(g) = s² g` and `α(s) * s = 1`
to an involution of `HyperellipticField K gK d` sending `w ↦ s * w`. -/
noncomputable def liftInvolutionToHyperelliptic
    (α : RatFunc K ≃ₐ[K] RatFunc K) (hα : ∀ z, α (α z) = z) (s : RatFunc K)
    (hs : α (algebraMap K[X] (RatFunc K) gK) = s ^ 2 * algebraMap K[X] (RatFunc K) gK)
    (hss : α s * s = 1) :
    HyperellipticField K gK d ≃ₐ[K] HyperellipticField K gK d :=
  let F := HyperellipticField K gK d
  let ringHom : F →+* F := liftInvolutionToHyperellipticRingHom α s hs
  let algHom : F →ₐ[K] F :=
    { ringHom with
      commutes' := fun c => by
        rw [IsScalarTower.algebraMap_apply K (RatFunc K) F c]
        change liftInvolutionToHyperellipticRingHom α s hs
            (algebraMap (RatFunc K) F (algebraMap K (RatFunc K) c)) =
          algebraMap (RatFunc K) F (algebraMap K (RatFunc K) c)
        rw [liftInvolutionToHyperellipticRingHom_algebraMap, α.commutes] }
  have hinv_ring : ringHom.comp ringHom = RingHom.id F := by
    refine AdjoinRoot.ringHom_ext (RingHom.ext fun r => ?_) ?_
    · change liftInvolutionToHyperellipticRingHom α s hs
          (liftInvolutionToHyperellipticRingHom α s hs (algebraMap (RatFunc K) F r)) =
        algebraMap (RatFunc K) F r
      rw [liftInvolutionToHyperellipticRingHom_algebraMap,
        liftInvolutionToHyperellipticRingHom_algebraMap, hα r]
    · change liftInvolutionToHyperellipticRingHom α s hs
          (liftInvolutionToHyperellipticRingHom α s hs (AdjoinRoot.root (twistCurvePoly K gK d))) =
        AdjoinRoot.root (twistCurvePoly K gK d)
      rw [liftInvolutionToHyperellipticRingHom_root, map_mul,
        liftInvolutionToHyperellipticRingHom_algebraMap,
        liftInvolutionToHyperellipticRingHom_root, ← mul_assoc, ← map_mul, hss, map_one, one_mul]
  AlgEquiv.ofAlgHom algHom algHom
    (AlgHom.ext fun z => RingHom.congr_fun hinv_ring z)
    (AlgHom.ext fun z => RingHom.congr_fun hinv_ring z)

theorem liftInvolutionToHyperelliptic_algebraMap
    (α : RatFunc K ≃ₐ[K] RatFunc K) (hα : ∀ z, α (α z) = z) (s : RatFunc K)
    (hs : α (algebraMap K[X] (RatFunc K) gK) = s ^ 2 * algebraMap K[X] (RatFunc K) gK)
    (hss : α s * s = 1) (r : RatFunc K) :
    liftInvolutionToHyperelliptic (d := d) α hα s hs hss (algebraMap (RatFunc K) _ r) =
      algebraMap (RatFunc K) _ (α r) := by
  change liftInvolutionToHyperellipticRingHom α s hs (AdjoinRoot.of _ r) = _
  dsimp only [liftInvolutionToHyperellipticRingHom]
  rw [AdjoinRoot.lift_of]; rfl

@[simp]
theorem liftInvolutionToHyperelliptic_root
    (α : RatFunc K ≃ₐ[K] RatFunc K) (hα : ∀ z, α (α z) = z) (s : RatFunc K)
    (hs : α (algebraMap K[X] (RatFunc K) gK) = s ^ 2 * algebraMap K[X] (RatFunc K) gK)
    (hss : α s * s = 1) :
    liftInvolutionToHyperelliptic (d := d) α hα s hs hss
        (AdjoinRoot.root (twistCurvePoly K gK d)) =
      algebraMap (RatFunc K) _ s * AdjoinRoot.root (twistCurvePoly K gK d) := by
  change liftInvolutionToHyperellipticRingHom α s hs (AdjoinRoot.root _) = _
  dsimp only [liftInvolutionToHyperellipticRingHom]
  rw [AdjoinRoot.lift_root]

end HyperellipticLift

section RSTauSigma

variable (K : Type*) [Field K] (gK : K[X]) (d : K)

/-- The involution `τ(t, w) = (-t, w)` on `K(C_d)`. -/
noncomputable def rsTau
    (hτ : tauRatFunc K (algebraMap K[X] (RatFunc K) gK) = algebraMap K[X] (RatFunc K) gK) :
    HyperellipticField K gK d ≃ₐ[K] HyperellipticField K gK d :=
  liftInvolutionToHyperelliptic (tauRatFunc K) (tauRatFunc_involutive K) 1
    (by rw [one_pow, one_mul]; exact hτ) (by simp)

/-- The involution `σ(t, w) = (t⁻¹, w t⁻⁶)` on `K(C_d)`. -/
noncomputable def rsSigma
    (hσ : sigmaRatFunc K (algebraMap K[X] (RatFunc K) gK) =
      ((RatFunc.X : RatFunc K)⁻¹ ^ 6) ^ 2 * algebraMap K[X] (RatFunc K) gK) :
    HyperellipticField K gK d ≃ₐ[K] HyperellipticField K gK d :=
  liftInvolutionToHyperelliptic (sigmaRatFunc K) (sigmaRatFunc_involutive K)
    ((RatFunc.X : RatFunc K)⁻¹ ^ 6) hσ (by
      simp only [map_pow, map_inv₀, sigmaRatFunc_X, inv_inv]
      field_simp [RatFunc.X_ne_zero])

end RSTauSigma

section RSTauSigmaLemmas

variable {K : Type*} [Field K] {gK : K[X]} {d : K}

theorem rsTau_algebraMap
    (hτ : tauRatFunc K (algebraMap K[X] (RatFunc K) gK) = algebraMap K[X] (RatFunc K) gK)
    (r : RatFunc K) :
    rsTau K gK d hτ (algebraMap (RatFunc K) _ r) = algebraMap (RatFunc K) _ (tauRatFunc K r) :=
  liftInvolutionToHyperelliptic_algebraMap _ _ _ _ _ r

@[simp]
theorem rsTau_root
    (hτ : tauRatFunc K (algebraMap K[X] (RatFunc K) gK) = algebraMap K[X] (RatFunc K) gK) :
    rsTau K gK d hτ (AdjoinRoot.root (twistCurvePoly K gK d)) =
      AdjoinRoot.root (twistCurvePoly K gK d) := by
  unfold rsTau; rw [liftInvolutionToHyperelliptic_root, map_one, one_mul]

@[simp]
theorem rsTau_involutive
    (hτ : tauRatFunc K (algebraMap K[X] (RatFunc K) gK) = algebraMap K[X] (RatFunc K) gK)
    (z : HyperellipticField K gK d) :
    rsTau K gK d hτ (rsTau K gK d hτ z) = z := by
  unfold rsTau liftInvolutionToHyperelliptic
  exact (AlgEquiv.ofAlgHom _ _ _ _).symm_apply_apply z

theorem rsSigma_algebraMap
    (hσ : sigmaRatFunc K (algebraMap K[X] (RatFunc K) gK) =
      ((RatFunc.X : RatFunc K)⁻¹ ^ 6) ^ 2 * algebraMap K[X] (RatFunc K) gK)
    (r : RatFunc K) :
    rsSigma K gK d hσ (algebraMap (RatFunc K) _ r) =
      algebraMap (RatFunc K) _ (sigmaRatFunc K r) :=
  liftInvolutionToHyperelliptic_algebraMap _ _ _ _ _ r

@[simp]
theorem rsSigma_root
    (hσ : sigmaRatFunc K (algebraMap K[X] (RatFunc K) gK) =
      ((RatFunc.X : RatFunc K)⁻¹ ^ 6) ^ 2 * algebraMap K[X] (RatFunc K) gK) :
    rsSigma K gK d hσ (AdjoinRoot.root (twistCurvePoly K gK d)) =
      algebraMap (RatFunc K) _ ((RatFunc.X : RatFunc K)⁻¹ ^ 6) *
        AdjoinRoot.root (twistCurvePoly K gK d) :=
  liftInvolutionToHyperelliptic_root _ _ _ _ _

@[simp]
theorem rsSigma_involutive
    (hσ : sigmaRatFunc K (algebraMap K[X] (RatFunc K) gK) =
      ((RatFunc.X : RatFunc K)⁻¹ ^ 6) ^ 2 * algebraMap K[X] (RatFunc K) gK)
    (z : HyperellipticField K gK d) :
    rsSigma K gK d hσ (rsSigma K gK d hσ z) = z := by
  unfold rsSigma liftInvolutionToHyperelliptic
  exact (AlgEquiv.ofAlgHom _ _ _ _).symm_apply_apply z

end RSTauSigmaLemmas

section RatFuncXRRat

variable (K : Type*) [Field K]

private lemma ratFunc_X_sq_add_one_ne_zero : (RatFunc.X : RatFunc K) ^ 2 + 1 ≠ 0 := by
  intro h0
  have h1 : algebraMap K[X] (RatFunc K) (X ^ 2 + 1) = algebraMap K[X] (RatFunc K) 0 := by
    simpa using h0
  have h2 := congrArg (Polynomial.eval 0) (RatFunc.algebraMap_injective K h1)
  simp at h2

private lemma ratFunc_X_sq_sub_one_ne_zero : (RatFunc.X : RatFunc K) ^ 2 - 1 ≠ 0 := by
  intro h0
  have h1 : algebraMap K[X] (RatFunc K) (X ^ 2 - 1) = algebraMap K[X] (RatFunc K) 0 := by
    simpa using h0
  have h2 := congrArg (Polynomial.eval 0) (RatFunc.algebraMap_injective K h1)
  simp at h2

theorem tauRatFunc_xRat (i : Fin 3) :
    tauRatFunc K ((rsMorphism i).xRat K) = (rsMorphism i).xRat K := by
  fin_cases i <;>
    simp only [OddMorphismData.xRat, OddMorphismData.xNumK, OddMorphismData.xDenK,
      rsMorphism, rsMorphism₁, rsMorphism₂, rsMorphism₃, rsA0, rsA1, rsAm1,
      map_div₀, map_neg, map_add, map_sub, map_mul, map_pow, map_one,
      RatFunc.algebraMap_X, Polynomial.map_neg, Polynomial.map_add,
      Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_X,
      Polynomial.map_ofNat, Polynomial.map_one, tauRatFunc_X, map_ofNat] <;>
    ring

theorem tauRatFunc_rRat :
    tauRatFunc K (rsMorphism₁.rRat K) = rsMorphism₁.rRat K ∧
    tauRatFunc K (rsMorphism₂.rRat K) = rsMorphism₂.rRat K ∧
    tauRatFunc K (rsMorphism₃.rRat K) = -rsMorphism₃.rRat K := by
  refine ⟨?_, ?_, ?_⟩ <;>
    simp only [OddMorphismData.rRat, OddMorphismData.rNumK, OddMorphismData.rDenK,
      rsMorphism₁, rsMorphism₂, rsMorphism₃, map_div₀, map_add, map_sub, map_mul,
      map_pow, map_one, RatFunc.algebraMap_X, Polynomial.map_mul,
      Polynomial.map_pow, Polynomial.map_add, Polynomial.map_sub, Polynomial.map_X,
      Polynomial.map_ofNat, Polynomial.map_one, tauRatFunc_X, map_ofNat]
  · ring
  · ring
  · rw [show (36 : RatFunc K) * (-RatFunc.X) ^ 3 = -(36 * RatFunc.X ^ 3) by ring, div_neg]

section RatFuncXRRatCharNe3

variable (h3 : (3 : K) ≠ 0)
include h3

theorem sigmaRatFunc_xRat (i : Fin 3) :
    sigmaRatFunc K ((rsMorphism i).xRat K) = (rsMorphism i).xRat K := by
  have hX0 : (RatFunc.X : RatFunc K) ≠ 0 := RatFunc.X_ne_zero
  have h3R : (3 : RatFunc K) ≠ 0 := by
    rw [← map_ofNat (algebraMap K (RatFunc K)) 3]
    exact (_root_.map_ne_zero (algebraMap K (RatFunc K))).mpr h3
  have hXp1 := ratFunc_X_sq_add_one_ne_zero K
  have h1pXp1 : (1 : RatFunc K) + RatFunc.X ^ 2 ≠ 0 := by rw [add_comm]; exact hXp1
  have hXm1 := ratFunc_X_sq_sub_one_ne_zero K
  have h1mXm1 : (1 : RatFunc K) - RatFunc.X ^ 2 ≠ 0 := by
    rw [show (1 : RatFunc K) - RatFunc.X ^ 2 = -(RatFunc.X ^ 2 - 1) by ring]
    exact neg_ne_zero.mpr hXm1
  fin_cases i <;>
    simp only [OddMorphismData.xRat, OddMorphismData.xNumK, OddMorphismData.xDenK,
      rsMorphism, rsMorphism₁, rsMorphism₂, rsMorphism₃, rsA0, rsA1, rsAm1,
      map_div₀, map_neg, map_add, map_sub, map_mul, map_pow, map_one,
      RatFunc.algebraMap_X, Polynomial.map_neg, Polynomial.map_add,
      Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_X,
      Polynomial.map_ofNat, Polynomial.map_one, sigmaRatFunc_X, map_ofNat] <;>
    [field_simp [hX0, hXp1, h1pXp1, h3R]; field_simp [hX0, hXm1, h1mXm1, h3R]; field_simp [hX0]] <;>
    ring

theorem sigmaRatFunc_rRat :
    sigmaRatFunc K (rsMorphism₁.rRat K) * (RatFunc.X : RatFunc K)⁻¹ ^ 6 = rsMorphism₁.rRat K ∧
    sigmaRatFunc K (rsMorphism₂.rRat K) * (RatFunc.X : RatFunc K)⁻¹ ^ 6 = -rsMorphism₂.rRat K ∧
    sigmaRatFunc K (rsMorphism₃.rRat K) * (RatFunc.X : RatFunc K)⁻¹ ^ 6 = rsMorphism₃.rRat K := by
  have hX0 : (RatFunc.X : RatFunc K) ≠ 0 := RatFunc.X_ne_zero
  have h9R : (9 : RatFunc K) ≠ 0 := by
    rw [← map_ofNat (algebraMap K (RatFunc K)) 9, ne_eq, _root_.map_eq_zero]
    exact fun h9 => h3 (mul_self_eq_zero.mp (by linear_combination h9))
  have hXp1 := ratFunc_X_sq_add_one_ne_zero K
  have h1pXp1 : (1 : RatFunc K) + RatFunc.X ^ 2 ≠ 0 := by rw [add_comm]; exact hXp1
  have hXm1 := ratFunc_X_sq_sub_one_ne_zero K
  have h1mXm1 : (1 : RatFunc K) - RatFunc.X ^ 2 ≠ 0 := by
    rw [show (1 : RatFunc K) - RatFunc.X ^ 2 = -(RatFunc.X ^ 2 - 1) by ring]
    exact neg_ne_zero.mpr hXm1
  refine ⟨?_, ?_, ?_⟩ <;>
    simp only [OddMorphismData.rRat, OddMorphismData.rNumK, OddMorphismData.rDenK,
      rsMorphism₁, rsMorphism₂, rsMorphism₃, map_div₀, map_add, map_sub, map_mul,
      map_pow, map_one, RatFunc.algebraMap_X, Polynomial.map_mul, Polynomial.map_pow,
      Polynomial.map_add, Polynomial.map_sub, Polynomial.map_X, Polynomial.map_ofNat,
      Polynomial.map_one, sigmaRatFunc_X, map_ofNat] <;>
    [field_simp [hX0, hXp1, h1pXp1, h9R]; field_simp [hX0, hXm1, h1mXm1, h9R]; field_simp [hX0]] <;>
    ring

end RatFuncXRRatCharNe3

end RatFuncXRRat

/-! ### Abstract Quadratic Form Identities for `bilinearDegPairing` -/

section BilinearDegPairing

variable {M : Type*} [AddCommGroup M] (deg : M → ℤ)

lemma bilinearDegPairing_deg_add (x y : M) :
    (deg (x + y) : ℚ) = (deg x : ℚ) + (deg y : ℚ) + 2 * bilinearDegPairing deg x y := by
  simp only [bilinearDegPairing]; push_cast; ring

lemma bilinearDegPairing_add_left (hneg : ∀ x, deg (-x) = deg x)
    (hpar : ∀ x y, deg (x + y) + deg (x - y) = 2 * deg x + 2 * deg y) (u v z : M) :
    bilinearDegPairing deg (u + v) z =
      bilinearDegPairing deg u z + bilinearDegPairing deg v z := by
  let f : M → ℤ := fun x => deg (x + z) - deg (x - z)
  have hf_par : ∀ x y, f (x + y) + f (x - y) = 2 * f x := fun x y => by
    have ha := hpar (x + z) y
    have hb := hpar (x - z) y
    rw [show x + z + y = (x + y) + z by abel, show x + z - y = (x - y) + z by abel] at ha
    rw [show x - z + y = (x + y) - z by abel, show x - z - y = (x - y) - z by abel] at hb
    dsimp only [f]; linarith
  have hf0 : f 0 = 0 := by dsimp only [f]; rw [zero_add, zero_sub, hneg]; ring
  have hf2 : ∀ x, f (x + x) = 2 * f x := fun x => by
    have h := hf_par x x; rwa [sub_self, hf0, add_zero] at h
  have hf_add : f (u + v) = f u + f v := by
    have h := hf_par (u + v) (u - v)
    rw [show (u + v) + (u - v) = u + u by abel, show (u + v) - (u - v) = v + v by abel,
      hf2 u, hf2 v] at h
    linarith
  have hB : ∀ x, (2 : ℤ) * (deg (x + z) - deg x - deg z) = f x := fun x => by
    have := hpar x z; dsimp only [f]; linarith
  have hZ : deg (u + v + z) - deg (u + v) - deg z =
      (deg (u + z) - deg u - deg z) + (deg (v + z) - deg v - deg z) := by
    have h1 := hB (u + v); have h2 := hB u; have h3 := hB v; linarith
  simp only [bilinearDegPairing]
  rw [show ((deg (u + v + z) - deg (u + v) - deg z : ℤ) : ℚ) =
    ((deg (u + z) - deg u - deg z : ℤ) : ℚ) + ((deg (v + z) - deg v - deg z : ℤ) : ℚ) from by
    exact_mod_cast hZ, add_div]

lemma bilinearDegPairing_self (h0 : deg 0 = 0)
    (hpar : ∀ x y, deg (x + y) + deg (x - y) = 2 * deg x + 2 * deg y) (x : M) :
    bilinearDegPairing deg x x = (deg x : ℚ) := by
  have hp := hpar x x
  rw [sub_self, h0, add_zero] at hp
  simp only [bilinearDegPairing]
  rw [show ((deg (x + x) - deg x - deg x : ℤ) : ℚ) = 2 * (deg x : ℚ) from by
    exact_mod_cast (by linarith : deg (x + x) - deg x - deg x = 2 * deg x)]
  ring

section BilinearDegPairingAll

variable (h0 : deg 0 = 0) (hneg : ∀ x, deg (-x) = deg x)
  (hpar : ∀ x y, deg (x + y) + deg (x - y) = 2 * deg x + 2 * deg y)
include h0 hneg hpar

lemma bilinearDegPairing_zsmul_left (a : ℤ) (x y : M) :
    bilinearDegPairing deg (a • x) y = (a : ℚ) * bilinearDegPairing deg x y := by
  let φ : M →+ ℚ :=
    { toFun := fun u => bilinearDegPairing deg u y
      map_zero' := by simp [bilinearDegPairing, h0]
      map_add' := fun u v => bilinearDegPairing_add_left deg hneg hpar u v y }
  simpa [φ] using map_zsmul φ a x

lemma bilinearDegPairing_zsmul_right (a : ℤ) (x y : M) :
    bilinearDegPairing deg x (a • y) = (a : ℚ) * bilinearDegPairing deg x y := by
  rw [bilinearDegPairing_symm, bilinearDegPairing_zsmul_left deg h0 hneg hpar,
    bilinearDegPairing_symm]

lemma deg_zsmul (a : ℤ) (x : M) : deg (a • x) = a ^ 2 * deg x := by
  have hQ : (deg (a • x) : ℚ) = ((a ^ 2 * deg x : ℤ) : ℚ) := by
    rw [← bilinearDegPairing_self deg h0 hpar (a • x),
      bilinearDegPairing_zsmul_left deg h0 hneg hpar,
      bilinearDegPairing_zsmul_right deg h0 hneg hpar,
      bilinearDegPairing_self deg h0 hpar]
    push_cast; ring
  exact_mod_cast hQ

lemma deg_linearComb3_orthogonal {P₁ P₂ P₃ : M}
    (h12 : bilinearDegPairing deg P₁ P₂ = 0)
    (h13 : bilinearDegPairing deg P₁ P₃ = 0)
    (h23 : bilinearDegPairing deg P₂ P₃ = 0)
    (a₁ a₂ a₃ : ℤ) :
    deg (a₁ • P₁ + a₂ • P₂ + a₃ • P₃) =
      a₁ ^ 2 * deg P₁ + a₂ ^ 2 * deg P₂ + a₃ ^ 2 * deg P₃ := by
  have hQ : (deg (a₁ • P₁ + a₂ • P₂ + a₃ • P₃) : ℚ) =
      ((a₁ ^ 2 * deg P₁ + a₂ ^ 2 * deg P₂ + a₃ ^ 2 * deg P₃ : ℤ) : ℚ) := by
    rw [bilinearDegPairing_deg_add, bilinearDegPairing_deg_add,
      bilinearDegPairing_add_left deg hneg hpar]
    simp only [bilinearDegPairing_zsmul_left deg h0 hneg hpar,
      bilinearDegPairing_zsmul_right deg h0 hneg hpar, h12, h13, h23,
      deg_zsmul deg h0 hneg hpar]
    push_cast; ring
  exact_mod_cast hQ

end BilinearDegPairingAll

end BilinearDegPairing

/-! ### Action of `τ` and `σ` on `rsPullback` and `rsGenericPoint` -/

lemma rsPullback_eq_of_eval {K F : Type*} [Field K] [Field F] [Algebra K F]
    (d : K)
    (ψ₁ ψ₂ : (cmCurve.twistCurve d).toAffine.FunctionField →ₐ[K] F)
    (hx_trans : Transcendental K (ψ₂ (cmCurve.twistCurve d).toAffine.genericX))
    (hgx : ψ₁ (cmCurve.twistCurve d).toAffine.genericX =
      ψ₂ (cmCurve.twistCurve d).toAffine.genericX)
    (hgy : ψ₁ (cmCurve.twistCurve d).toAffine.genericY =
      ψ₂ (cmCurve.twistCurve d).toAffine.genericY) :
    ψ₁ = ψ₂ := by
  let W := (cmCurve.twistCurve d).toAffine
  have heq : (W.baseChange F).Equation (ψ₂ W.genericX) (ψ₂ W.genericY) := by
    have heq0 := W.equation_genericX_genericY
    rw [cmCurve_twist_baseChange, cmCurve_twist_equation_iff] at heq0
    have hmap := congrArg ψ₂ heq0
    have hcd : ψ₂ (algebraMap K W.FunctionField d) = algebraMap K F d := ψ₂.commutes d
    rw [cmCurve_twist_baseChange, cmCurve_twist_equation_iff]
    simpa only [map_sub, map_mul, map_pow, hcd] using hmap
  exact (WeierstrassCurve.Affine.eq_functionFieldLift heq hx_trans ψ₁ hgx hgy).trans
    (WeierstrassCurve.Affine.eq_functionFieldLift heq hx_trans ψ₂ rfl rfl).symm

section ActionGenericImplicitK

variable {K : Type*} [Field K] (h2 : (2 : K) ≠ 0) (h3 : (3 : K) ≠ 0)
  (d : K) (hd : d ≠ 0)
  [Fact (Irreducible (twistCurvePoly K (rubinSilverbergCurve.g.map (Int.castRingHom K)) d))]

lemma rsTau_rsPullback_genericX (i : Fin 3) :
    let gK := rubinSilverbergCurve.g.map (Int.castRingHom K)
    rsTau K gK d (tauRatFunc_rsG K)
      (rsPullback K h2 h3 d hd i (cmCurve.twistCurve d).toAffine.genericX) =
      rsPullback K h2 h3 d hd i (cmCurve.twistCurve d).toAffine.genericX := by
  dsimp only [rsPullback]
  rw [OddMorphismData.pullbackAlgHom_genericX, rsTau_algebraMap, OddMorphismData.twistXRat,
    map_mul, RatFunc.algebraMap_eq_C, tauRatFunc_C, tauRatFunc_xRat]

lemma rsSigma_rsPullback_genericX (i : Fin 3) :
    let gK := rubinSilverbergCurve.g.map (Int.castRingHom K)
    rsSigma K gK d (sigmaRatFunc_rsG K)
      (rsPullback K h2 h3 d hd i (cmCurve.twistCurve d).toAffine.genericX) =
      rsPullback K h2 h3 d hd i (cmCurve.twistCurve d).toAffine.genericX := by
  dsimp only [rsPullback]
  rw [OddMorphismData.pullbackAlgHom_genericX, rsSigma_algebraMap, OddMorphismData.twistXRat,
    map_mul, RatFunc.algebraMap_eq_C, sigmaRatFunc_C, sigmaRatFunc_xRat K h3]

lemma rsTau_rsPullback_genericY :
    let gK := rubinSilverbergCurve.g.map (Int.castRingHom K)
    let τ := rsTau K gK d (tauRatFunc_rsG K)
    τ (rsPullback K h2 h3 d hd 0 (cmCurve.twistCurve d).toAffine.genericY) =
      rsPullback K h2 h3 d hd 0 (cmCurve.twistCurve d).toAffine.genericY ∧
    τ (rsPullback K h2 h3 d hd 1 (cmCurve.twistCurve d).toAffine.genericY) =
      rsPullback K h2 h3 d hd 1 (cmCurve.twistCurve d).toAffine.genericY ∧
    τ (rsPullback K h2 h3 d hd 2 (cmCurve.twistCurve d).toAffine.genericY) =
      -(rsPullback K h2 h3 d hd 2 (cmCurve.twistCurve d).toAffine.genericY) := by
  intro gK τ
  have hstep : ∀ i : Fin 3, τ (rsPullback K h2 h3 d hd i (cmCurve.twistCurve d).toAffine.genericY) =
      algebraMap (RatFunc K) _ (RatFunc.C d * tauRatFunc K ((rsMorphism i).rRat K)) *
        HyperellipticField.genW K gK d := fun i => by
    dsimp only [τ, rsPullback]
    rw [OddMorphismData.pullbackAlgHom_genericY]
    change rsTau K gK d _ (_ * AdjoinRoot.root _) = _ * AdjoinRoot.root _
    rw [map_mul, rsTau_algebraMap, rsTau_root, map_mul, RatFunc.algebraMap_eq_C, tauRatFunc_C]
  have hmul_gen : ∀ i : Fin 3, rsPullback K h2 h3 d hd i (cmCurve.twistCurve d).toAffine.genericY =
      algebraMap (RatFunc K) _ (RatFunc.C d * (rsMorphism i).rRat K) *
        HyperellipticField.genW K gK d := fun i => by
    dsimp only [rsPullback]; rw [OddMorphismData.pullbackAlgHom_genericY]; rfl
  have hr0 : (rsMorphism 0).rRat K = rsMorphism₁.rRat K := rfl
  have hr1 : (rsMorphism 1).rRat K = rsMorphism₂.rRat K := rfl
  have hr2 : (rsMorphism 2).rRat K = rsMorphism₃.rRat K := rfl
  refine ⟨?_, ?_, ?_⟩ <;> rw [hstep, hmul_gen]
  · rw [hr0, (tauRatFunc_rRat K).1]
  · rw [hr1, (tauRatFunc_rRat K).2.1]
  · rw [hr2, (tauRatFunc_rRat K).2.2, mul_neg, map_neg, neg_mul]

lemma rsSigma_rsPullback_genericY :
    let gK := rubinSilverbergCurve.g.map (Int.castRingHom K)
    let σ := rsSigma K gK d (sigmaRatFunc_rsG K)
    σ (rsPullback K h2 h3 d hd 0 (cmCurve.twistCurve d).toAffine.genericY) =
      rsPullback K h2 h3 d hd 0 (cmCurve.twistCurve d).toAffine.genericY ∧
    σ (rsPullback K h2 h3 d hd 1 (cmCurve.twistCurve d).toAffine.genericY) =
      -(rsPullback K h2 h3 d hd 1 (cmCurve.twistCurve d).toAffine.genericY) ∧
    σ (rsPullback K h2 h3 d hd 2 (cmCurve.twistCurve d).toAffine.genericY) =
      rsPullback K h2 h3 d hd 2 (cmCurve.twistCurve d).toAffine.genericY := by
  intro gK σ
  have hstep : ∀ i : Fin 3, σ (rsPullback K h2 h3 d hd i (cmCurve.twistCurve d).toAffine.genericY) =
      algebraMap (RatFunc K) _
        (RatFunc.C d * (sigmaRatFunc K ((rsMorphism i).rRat K) * (RatFunc.X : RatFunc K)⁻¹ ^ 6)) *
        HyperellipticField.genW K gK d := fun i => by
    dsimp only [σ, rsPullback]
    rw [OddMorphismData.pullbackAlgHom_genericY]
    change rsSigma K gK d _ (_ * AdjoinRoot.root _) = _ * HyperellipticField.genW K gK d
    rw [map_mul, rsSigma_algebraMap, rsSigma_root, map_mul, RatFunc.algebraMap_eq_C, sigmaRatFunc_C]
    simp only [map_mul]
    dsimp only [HyperellipticField.genW]
    ring
  have hmul_gen : ∀ i : Fin 3, rsPullback K h2 h3 d hd i (cmCurve.twistCurve d).toAffine.genericY =
      algebraMap (RatFunc K) _ (RatFunc.C d * (rsMorphism i).rRat K) *
        HyperellipticField.genW K gK d := fun i => by
    dsimp only [rsPullback]; rw [OddMorphismData.pullbackAlgHom_genericY]; rfl
  have hr0 : (rsMorphism 0).rRat K = rsMorphism₁.rRat K := rfl
  have hr1 : (rsMorphism 1).rRat K = rsMorphism₂.rRat K := rfl
  have hr2 : (rsMorphism 2).rRat K = rsMorphism₃.rRat K := rfl
  refine ⟨?_, ?_, ?_⟩ <;> rw [hstep, hmul_gen]
  · rw [hr0, (sigmaRatFunc_rRat K h3).1]
  · rw [hr1, (sigmaRatFunc_rRat K h3).2.1, mul_neg, map_neg, neg_mul]
  · rw [hr2, (sigmaRatFunc_rRat K h3).2.2]

end ActionGenericImplicitK

lemma cmCurve_twist_baseChange_negY {K F : Type*} [Field K] [Field F] [Algebra K F]
    (d : K) (x y : F) :
    ((cmCurve.twistCurve d).toAffine.baseChange F).negY x y = -y := by
  rw [cmCurve_twist_baseChange]
  simp [WeierstrassCurve.Affine.negY, EllipticModelℤ.twistCurve, cmCurve]

section ActionGenericExplicitK

variable (K : Type*) [Field K] (h2 : (2 : K) ≠ 0) (h3 : (3 : K) ≠ 0)
  (d : K) (hd : d ≠ 0)
  [Fact (Irreducible (twistCurvePoly K (rubinSilverbergCurve.g.map (Int.castRingHom K)) d))]
include h2 h3 hd

private lemma rsInv_comp_rsPullback_neg (i : Fin 3)
    (α : HyperellipticField K (rubinSilverbergCurve.g.map (Int.castRingHom K)) d ≃ₐ[K]
      HyperellipticField K (rubinSilverbergCurve.g.map (Int.castRingHom K)) d)
    (hx : α (rsPullback K h2 h3 d hd i (cmCurve.twistCurve d).toAffine.genericX) =
      rsPullback K h2 h3 d hd i (cmCurve.twistCurve d).toAffine.genericX)
    (hy : α (rsPullback K h2 h3 d hd i (cmCurve.twistCurve d).toAffine.genericY) =
      -(rsPullback K h2 h3 d hd i (cmCurve.twistCurve d).toAffine.genericY)) :
    α.toAlgHom.comp (rsPullback K h2 h3 d hd i) =
      (rsPullback K h2 h3 d hd i).comp
        (TauCeti.Isogeny.negIsogeny (cmCurve.twistCurve d).toAffine).fieldPullback := by
  let gK := rubinSilverbergCurve.g.map (Int.castRingHom K)
  let ι := (HyperellipticField.hyperellipticInv K gK d).toAlgHom.restrictScalars K
  have htr : Transcendental K (rsPullback K h2 h3 d hd i (cmCurve.twistCurve d).toAffine.genericX) :=
    Transcendental.algHom _ (rsPullback K h2 h3 d hd i).toRingHom.injective
      (WeierstrassCurve.Affine.transcendental_genericX (cmCurve.twistCurve d).toAffine)
  have heq : α.toAlgHom.comp (rsPullback K h2 h3 d hd i) = ι.comp (rsPullback K h2 h3 d hd i) := by
    refine rsPullback_eq_of_eval d _ _
      (by rw [AlgHom.comp_apply]; exact Transcendental.algHom _ ι.toRingHom.injective htr) ?_ ?_
    · change α (rsPullback K h2 h3 d hd i _) = HyperellipticField.hyperellipticInv K gK d (rsPullback K h2 h3 d hd i _)
      rw [hx]; dsimp only [rsPullback]; rw [OddMorphismData.pullbackAlgHom_genericX]
      exact ((HyperellipticField.hyperellipticInv K gK d).commutes _).symm
    · change α (rsPullback K h2 h3 d hd i _) = HyperellipticField.hyperellipticInv K gK d (rsPullback K h2 h3 d hd i _)
      rw [hy]; dsimp only [rsPullback]
      rw [OddMorphismData.pullbackAlgHom_genericY, map_mul (HyperellipticField.hyperellipticInv K gK d),
        (HyperellipticField.hyperellipticInv K gK d).commutes,
        HyperellipticField.hyperellipticInv_genW]
      ring
  rw [heq]; exact rsPullback_comp_hyperellipticInv K h2 h3 d hd i

theorem rsTau_comp_rsPullback :
    let gK := rubinSilverbergCurve.g.map (Int.castRingHom K)
    let τ := (rsTau K gK d (tauRatFunc_rsG K)).toAlgHom
    τ.comp (rsPullback K h2 h3 d hd 0) = rsPullback K h2 h3 d hd 0 ∧
    τ.comp (rsPullback K h2 h3 d hd 1) = rsPullback K h2 h3 d hd 1 ∧
    τ.comp (rsPullback K h2 h3 d hd 2) =
      (rsPullback K h2 h3 d hd 2).comp
        (TauCeti.Isogeny.negIsogeny (cmCurve.twistCurve d).toAffine).fieldPullback := by
  intro gK τ
  have hx_trans : ∀ i : Fin 3, Transcendental K
      (rsPullback K h2 h3 d hd i (cmCurve.twistCurve d).toAffine.genericX) := fun i =>
    Transcendental.algHom _ (rsPullback K h2 h3 d hd i).toRingHom.injective
      (WeierstrassCurve.Affine.transcendental_genericX _)
  have hy := rsTau_rsPullback_genericY h2 h3 d hd
  exact ⟨rsPullback_eq_of_eval d _ _ (hx_trans 0) (rsTau_rsPullback_genericX h2 h3 d hd 0) hy.1,
    rsPullback_eq_of_eval d _ _ (hx_trans 1) (rsTau_rsPullback_genericX h2 h3 d hd 1) hy.2.1,
    rsInv_comp_rsPullback_neg K h2 h3 d hd 2 _ (rsTau_rsPullback_genericX h2 h3 d hd 2) hy.2.2⟩

theorem rsSigma_comp_rsPullback :
    let gK := rubinSilverbergCurve.g.map (Int.castRingHom K)
    let σ := (rsSigma K gK d (sigmaRatFunc_rsG K)).toAlgHom
    σ.comp (rsPullback K h2 h3 d hd 0) = rsPullback K h2 h3 d hd 0 ∧
    σ.comp (rsPullback K h2 h3 d hd 1) =
      (rsPullback K h2 h3 d hd 1).comp (TauCeti.Isogeny.negIsogeny (cmCurve.twistCurve d).toAffine).fieldPullback ∧
    σ.comp (rsPullback K h2 h3 d hd 2) = rsPullback K h2 h3 d hd 2 := by
  intro gK σ
  have hx_trans : ∀ i : Fin 3, Transcendental K
      (rsPullback K h2 h3 d hd i (cmCurve.twistCurve d).toAffine.genericX) := fun i =>
    Transcendental.algHom _ (rsPullback K h2 h3 d hd i).toRingHom.injective
      (WeierstrassCurve.Affine.transcendental_genericX _)
  have hy := rsSigma_rsPullback_genericY h2 h3 d hd
  exact ⟨rsPullback_eq_of_eval d _ _ (hx_trans 0) (rsSigma_rsPullback_genericX h2 h3 d hd 0) hy.1,
    rsInv_comp_rsPullback_neg K h2 h3 d hd 1 _ (rsSigma_rsPullback_genericX h2 h3 d hd 1) hy.2.1,
    rsPullback_eq_of_eval d _ _ (hx_trans 2) (rsSigma_rsPullback_genericX h2 h3 d hd 2) hy.2.2⟩

theorem rsTau_map_rsGenericPoint :
    let gK := rubinSilverbergCurve.g.map (Int.castRingHom K)
    let τmap := WeierstrassCurve.Affine.Point.map (W' := (cmCurve.twistCurve d).toAffine)
      (rsTau K gK d (tauRatFunc_rsG K)).toAlgHom
    τmap (rsGenericPoint K h2 h3 d hd 0) = rsGenericPoint K h2 h3 d hd 0 ∧
    τmap (rsGenericPoint K h2 h3 d hd 1) = rsGenericPoint K h2 h3 d hd 1 ∧
    τmap (rsGenericPoint K h2 h3 d hd 2) = -rsGenericPoint K h2 h3 d hd 2 := by
  intro gK τmap
  have hy := rsTau_rsPullback_genericY h2 h3 d hd
  refine ⟨?_, ?_, ?_⟩ <;>
    dsimp only [τmap, rsGenericPoint] <;>
    simp only [WeierstrassCurve.Affine.Point.map_some, WeierstrassCurve.Affine.Point.neg_some,
      WeierstrassCurve.Affine.Point.some.injEq, cmCurve_twist_baseChange_negY]
  · exact ⟨rsTau_rsPullback_genericX h2 h3 d hd 0, hy.1⟩
  · exact ⟨rsTau_rsPullback_genericX h2 h3 d hd 1, hy.2.1⟩
  · exact ⟨rsTau_rsPullback_genericX h2 h3 d hd 2, hy.2.2⟩

theorem rsSigma_map_rsGenericPoint :
    let gK := rubinSilverbergCurve.g.map (Int.castRingHom K)
    let σmap := WeierstrassCurve.Affine.Point.map (W' := (cmCurve.twistCurve d).toAffine)
      (rsSigma K gK d (sigmaRatFunc_rsG K)).toAlgHom
    σmap (rsGenericPoint K h2 h3 d hd 0) = rsGenericPoint K h2 h3 d hd 0 ∧
    σmap (rsGenericPoint K h2 h3 d hd 1) = -rsGenericPoint K h2 h3 d hd 1 ∧
    σmap (rsGenericPoint K h2 h3 d hd 2) = rsGenericPoint K h2 h3 d hd 2 := by
  intro gK σmap
  have hy := rsSigma_rsPullback_genericY h2 h3 d hd
  refine ⟨?_, ?_, ?_⟩ <;>
    dsimp only [σmap, rsGenericPoint] <;>
    simp only [WeierstrassCurve.Affine.Point.map_some, WeierstrassCurve.Affine.Point.neg_some,
      WeierstrassCurve.Affine.Point.some.injEq, cmCurve_twist_baseChange_negY]
  · exact ⟨rsSigma_rsPullback_genericX h2 h3 d hd 0, hy.1⟩
  · exact ⟨rsSigma_rsPullback_genericX h2 h3 d hd 1, hy.2.1⟩
  · exact ⟨rsSigma_rsPullback_genericX h2 h3 d hd 2, hy.2.2⟩

end ActionGenericExplicitK

section FunctionFieldPoleDeg

variable {K F : Type*} [Field K] [Field F] [Algebra K F]

lemma map_ratFuncRange_eq_adjoin
    (W : WeierstrassCurve.Affine K) (φ : W.FunctionField →ₐ[K] F) :
    IntermediateField.map φ W.ratFuncRange = K⟮φ W.genericX⟯ := by
  have hX : (IsScalarTower.toAlgHom K (RatFunc K) W.FunctionField) RatFunc.X = W.genericX := by
    change algebraMap (RatFunc K) W.FunctionField RatFunc.X = W.genericX
    rw [← RatFunc.algebraMap_X (K := K), ← IsScalarTower.algebraMap_apply K[X] (RatFunc K) W.FunctionField,
      WeierstrassCurve.Affine.genericX_eq_algebraMap W]
  refine le_antisymm ?_ ?_
  · rintro y ⟨z, hz, rfl⟩
    rcases (WeierstrassCurve.Affine.mem_ratFuncRange W).mp hz with ⟨r, rfl⟩
    let ψ : RatFunc K →ₐ[K] F := φ.comp (IsScalarTower.toAlgHom K (RatFunc K) W.FunctionField)
    have hr : r ∈ K⟮(RatFunc.X : RatFunc K)⟯ := by rw [RatFunc.adjoin_X]; trivial
    have hle : IntermediateField.map ψ K⟮(RatFunc.X : RatFunc K)⟯ ≤ K⟮φ W.genericX⟯ := by
      rw [IntermediateField.map_le_iff_le_comap, IntermediateField.adjoin_le_iff]
      rintro u rfl
      change ψ RatFunc.X ∈ K⟮φ W.genericX⟯
      rw [show ψ RatFunc.X = φ W.genericX by rw [AlgHom.comp_apply]; exact congrArg φ hX]
      exact IntermediateField.subset_adjoin _ _ (Set.mem_singleton _)
    exact hle ⟨r, hr, rfl⟩
  · rw [IntermediateField.adjoin_le_iff]
    rintro u rfl
    exact ⟨W.genericX, (WeierstrassCurve.Affine.mem_ratFuncRange W).mpr ⟨RatFunc.X, hX⟩, rfl⟩

lemma valuation_add_eq_of_lt (v : Valuation F ℤᵐ⁰) {x y : F} (h : v x < v y) :
    v (x + y) = v y := by
  refine le_antisymm (le_trans (v.map_add x y) (max_le (le_of_lt h) le_rfl)) ?_
  by_contra hlt
  push Not at hlt
  have h2 := v.map_add (x + y) (-x)
  rw [add_neg_cancel_comm, v.map_neg] at h2
  exact not_le_of_gt (max_lt hlt h) h2

lemma valuation_quad_pole_eq (v : Valuation F ℤᵐ⁰) (a b : F) :
    max (1 : ℤᵐ⁰) (v a) * max (1 : ℤᵐ⁰) (v b) =
      max (1 : ℤᵐ⁰) (max (v (a + b)) (v (a * b))) := by
  by_cases ha : v a ≤ 1 <;> by_cases hb : v b ≤ 1
  · have hab : v (a + b) ≤ 1 := le_trans (v.map_add a b) (max_le ha hb)
    have hmul : v (a * b) ≤ 1 := by rw [v.map_mul]; exact mul_le_one' ha hb
    rw [max_eq_left ha, max_eq_left hb, max_eq_left (max_le hab hmul), one_mul]
  · push Not at hb
    rw [max_eq_left ha, max_eq_right hb.le, one_mul,
      valuation_add_eq_of_lt v (ha.trans_lt hb),
      max_eq_left (by rw [v.map_mul]; exact mul_le_of_le_one_left' ha : v (a * b) ≤ v b),
      max_eq_right hb.le]
  · push Not at ha
    rw [max_eq_right ha.le, max_eq_left hb, mul_one, add_comm,
      valuation_add_eq_of_lt v (hb.trans_lt ha),
      max_eq_left (by rw [v.map_mul]; exact mul_le_of_le_one_right' hb : v (a * b) ≤ v a),
      max_eq_right ha.le]
  · push Not at ha hb
    have hab : v (a + b) ≤ v (a * b) := by
      rw [v.map_mul]
      exact le_trans (v.map_add a b)
        (max_le (le_mul_of_one_le_right' hb.le) (le_mul_of_one_le_left' ha.le))
    have h1ab : (1 : ℤᵐ⁰) ≤ v (a * b) := by
      rw [v.map_mul, ← one_mul (1 : ℤᵐ⁰)]
      exact mul_le_mul' ha.le hb.le
    rw [max_eq_right ha.le, max_eq_right hb.le, max_eq_right hab, max_eq_right h1ab, v.map_mul]

lemma finrank_adjoin_algEquiv (α : F ≃ₐ[K] F) (x : F) :
    Module.finrank K⟮α x⟯ F = Module.finrank K⟮x⟯ F := by
  have hmap : K⟮x⟯.map α.toAlgHom = K⟮α x⟯ := by
    rw [IntermediateField.adjoin_map, Set.image_singleton]; rfl
  exact (Algebra.finrank_eq_of_equiv_equiv
    ((IntermediateField.equivMap K⟮x⟯ α.toAlgHom).trans
      (IntermediateField.equivOfEq hmap)).toRingEquiv
    α.toRingEquiv (RingHom.ext fun _ => rfl)).symm

lemma cmCurve_twist_baseChange_addX (d : K) (x₁ x₂ L : F) :
    ((cmCurve.twistCurve d).toAffine.baseChange F).addX x₁ x₂ L = L ^ 2 - x₁ - x₂ := by
  rw [cmCurve_twist_baseChange]
  simp [WeierstrassCurve.Affine.addX, EllipticModelℤ.twistCurve, cmCurve]

lemma cmCurve_twist_baseChange_slope_self (h2 : (2 : K) ≠ 0) (d : K) {x y : F} (hy : y ≠ 0) :
    ((cmCurve.twistCurve d).toAffine.baseChange F).slope x x y y =
      (3 * x ^ 2 - (algebraMap K F d) ^ 2) / (2 * y) := by
  have h2F : (2 : F) ≠ 0 := by
    rw [← map_ofNat (algebraMap K F) 2]; exact (_root_.map_ne_zero (algebraMap K F)).mpr h2
  have hny : y ≠ ((cmCurve.twistCurve d).toAffine.baseChange F).negY x y := by
    rw [cmCurve_twist_baseChange_negY]
    exact fun h => hy (mul_left_cancel₀ h2F (by linear_combination h))
  rw [WeierstrassCurve.Affine.slope_of_Y_ne rfl hny, cmCurve_twist_baseChange_negY,
    cmCurve_twist_baseChange]
  simp only [EllipticModelℤ.twistCurve, cmCurve]; ring

lemma withZero_max_mul {a b c : ℤᵐ⁰} : max a b * c = max (a * c) (b * c) := by
  rcases le_or_gt a b with h | h
  · rw [max_eq_right h, max_eq_right (mul_le_mul' h le_rfl)]
  · rw [max_eq_left h.le, max_eq_left (mul_le_mul' h.le le_rfl)]

lemma cmCurve_twist_valuation_quad (v : Valuation F ℤᵐ⁰)
    {D : F} (hv2 : v 2 = 1) (hvD : v D = 1) (x₁ x₂ : F) :
    let Δ := x₁ - x₂
    let A := 2 * (x₁ + x₂) * (x₁ * x₂ - D ^ 2)
    let B := x₁ * x₂ + D ^ 2
    max (v (Δ ^ 2)) (max (v A) (v (B ^ 2))) =
      max (1 : ℤᵐ⁰) (v x₁) ^ 2 * max (1 : ℤᵐ⁰) (v x₂) ^ 2 := by
  wlog hle : v x₁ ≤ v x₂ generalizing x₁ x₂
  · have := this x₂ x₁ (le_of_not_ge hle)
    dsimp only at this ⊢
    rwa [show (x₁ - x₂) ^ 2 = (x₂ - x₁) ^ 2 by ring, add_comm x₁ x₂, mul_comm x₁ x₂,
      mul_comm (max (1 : ℤᵐ⁰) (v x₁) ^ 2)]
  intro Δ A B
  have hvD2 : v (D ^ 2) = 1 := by rw [v.map_pow, hvD, one_pow]
  have hv4 : v 4 = 1 := by rw [show (4 : F) = 2 * 2 by norm_num, v.map_mul, hv2, one_mul]
  rcases le_or_gt (v x₂) 1 with hx2 | hx2
  · have hx1 : v x₁ ≤ 1 := hle.trans hx2
    rw [max_eq_left hx1, max_eq_left hx2, one_pow, mul_one]
    have hx_add : v (x₁ + x₂) ≤ 1 := (v.map_add x₁ x₂).trans (max_le hx1 hx2)
    have hΔ1 : v Δ ≤ 1 := by
      dsimp only [Δ]; rw [sub_eq_add_neg]; exact (v.map_add x₁ (-x₂)).trans (max_le hx1 (by rwa [v.map_neg]))
    have hmul : v (x₁ * x₂) ≤ 1 := (v.map_mul x₁ x₂).symm ▸ mul_le_one' hx1 hx2
    have hB1 : v B ≤ 1 := (v.map_add _ _).trans (max_le hmul hvD2.le)
    have hA1 : v A ≤ 1 := by
      dsimp only [A]; rw [v.map_mul, v.map_mul, hv2, one_mul, sub_eq_add_neg]
      exact mul_le_one' hx_add ((v.map_add _ _).trans (max_le hmul (by rw [v.map_neg, hvD2])))
    refine le_antisymm (max_le (by rw [v.map_pow]; exact pow_le_one' hΔ1 2)
      (max_le hA1 (by rw [v.map_pow]; exact pow_le_one' hB1 2))) ?_
    by_cases hΔeq : v Δ = 1
    · exact le_max_of_le_left (by rw [v.map_pow, hΔeq, one_pow])
    · have hΔlt : v Δ < 1 := lt_of_le_of_ne hΔ1 hΔeq
      have hAB : v A = 1 ∨ v B = 1 := by
        by_contra hcon; push Not at hcon
        have hAlt := lt_of_le_of_ne hA1 hcon.1
        have hBlt := lt_of_le_of_ne hB1 hcon.2
        have hsum_lt : v (x₁ + x₂) < 1 := by
          have hv_lhs : v (-(4 : F) * D ^ 2 * (x₁ + x₂)) = v (x₁ + x₂) := by
            rw [v.map_mul, v.map_mul, v.map_neg, hv4, one_mul, hvD2, one_mul]
          rw [← hv_lhs, show -(4 : F) * D ^ 2 * (x₁ + x₂) = A - 2 * (x₁ + x₂) * B by dsimp [A, B]; ring,
            sub_eq_add_neg]
          refine lt_of_le_of_lt (v.map_add _ _) (max_lt hAlt ?_)
          rw [v.map_neg, v.map_mul, v.map_mul, hv2, one_mul]
          exact lt_of_le_of_lt (mul_le_mul' hx_add le_rfl) (by rwa [one_mul])
        have hv_rhs : v ((x₁ + x₂) ^ 2 - 4 * B - Δ ^ 2) < 1 := by
          rw [sub_eq_add_neg, sub_eq_add_neg]
          exact lt_of_le_of_lt (v.map_add _ _) (max_lt
            (lt_of_le_of_lt (v.map_add _ _) (max_lt (by rw [v.map_pow]; exact pow_lt_one' hsum_lt two_ne_zero)
              (by rw [v.map_neg, v.map_mul, hv4, one_mul]; exact hBlt)))
            (by rw [v.map_neg, v.map_pow]; exact pow_lt_one' hΔlt two_ne_zero))
        rw [show (x₁ + x₂) ^ 2 - 4 * B - Δ ^ 2 = -(4 : F) * D ^ 2 by dsimp [B, Δ]; ring,
          v.map_mul, v.map_neg, hv4, hvD2, mul_one] at hv_rhs
        exact lt_irrefl 1 hv_rhs
      rcases hAB with h | h
      · exact le_max_of_le_right (le_max_of_le_left h.ge)
      · exact le_max_of_le_right (le_max_of_le_right (by rw [v.map_pow, h, one_pow]))
  · rcases le_or_gt (v x₁) 1 with hx1 | hx1
    · rw [max_eq_left hx1, max_eq_right hx2.le, one_pow, one_mul]
      have h12 : v x₁ < v (-x₂) := by rw [v.map_neg]; exact hx1.trans_lt hx2
      have hΔeq : v Δ = v x₂ := by dsimp only [Δ]; rw [sub_eq_add_neg, valuation_add_eq_of_lt v h12, v.map_neg]
      have hx_add : v (x₁ + x₂) ≤ v x₂ := (valuation_add_eq_of_lt v (hx1.trans_lt hx2)).le
      have hmul : v (x₁ * x₂) ≤ v x₂ := by rw [v.map_mul]; exact (mul_le_mul' hx1 le_rfl).trans_eq (one_mul _)
      have hB_le : v B ≤ v x₂ := (v.map_add _ _).trans (max_le hmul (hvD2.le.trans hx2.le))
      have hxm_le : v (x₁ * x₂ - D ^ 2) ≤ v x₂ := by
        rw [sub_eq_add_neg]; exact (v.map_add _ _).trans (max_le hmul (by rw [v.map_neg, hvD2]; exact hx2.le))
      have hA_le : v A ≤ v x₂ ^ 2 := by
        dsimp only [A]; rw [v.map_mul, v.map_mul, hv2, one_mul, sq (v x₂)]; exact mul_le_mul' hx_add hxm_le
      refine le_antisymm (max_le (by rw [v.map_pow, hΔeq])
        (max_le hA_le (by rw [v.map_pow]; exact pow_le_pow_left' hB_le 2)))
        (le_max_of_le_left (by rw [v.map_pow, hΔeq]))
    · rw [max_eq_right hx1.le, max_eq_right hx2.le]
      have h1_lt : (1 : ℤᵐ⁰) < v x₁ * v x₂ := hx1.trans_le (le_mul_of_one_le_right' hx2.le)
      have hBeq : v B = v x₁ * v x₂ := by
        dsimp only [B]; rw [add_comm, ← v.map_mul]
        exact valuation_add_eq_of_lt v (by rw [hvD2, v.map_mul]; exact h1_lt)
      have hx1_le : v x₁ ≤ v x₁ * v x₂ := le_mul_of_one_le_right' hx2.le
      have hx2_le : v x₂ ≤ v x₁ * v x₂ := le_mul_of_one_le_left' hx1.le
      have hΔ_le : v Δ ≤ v x₁ * v x₂ := by
        dsimp only [Δ]; rw [sub_eq_add_neg]; exact (v.map_add _ _).trans (max_le hx1_le (by rwa [v.map_neg]))
      have hx_add : v (x₁ + x₂) ≤ v x₁ * v x₂ := (v.map_add _ _).trans (max_le hx1_le hx2_le)
      have hxm_eq : v (x₁ * x₂ - D ^ 2) = v x₁ * v x₂ := by
        rw [sub_eq_add_neg, add_comm, ← v.map_mul]
        exact valuation_add_eq_of_lt v (by rw [v.map_neg, hvD2, v.map_mul]; exact h1_lt)
      have hA_le : v A ≤ (v x₁) ^ 2 * (v x₂) ^ 2 := by
        dsimp only [A]; rw [v.map_mul, v.map_mul, hv2, one_mul, hxm_eq, ← mul_pow, sq (v x₁ * v x₂)]
        exact mul_le_mul' hx_add le_rfl
      have hΔ2_le : v (Δ ^ 2) ≤ (v x₁) ^ 2 * (v x₂) ^ 2 := by rw [v.map_pow, ← mul_pow]; exact pow_le_pow_left' hΔ_le 2
      have hB2_eq : v (B ^ 2) = (v x₁) ^ 2 * (v x₂) ^ 2 := by rw [v.map_pow, hBeq, mul_pow]
      exact le_antisymm (max_le hΔ2_le (max_le hA_le hB2_eq.le)) (le_max_of_le_right (le_max_of_le_right hB2_eq.ge))

section FunctionFieldPoleDegFF

variable (hF : TauCeti.IsFunctionField K F)
include hF

/-- Pole divisor of `z : F` in the function field `F / K`, returning `0` when `z = 0`. -/
noncomputable def polesOrZero (z : F) : TauCeti.Divisor K F :=
  if hz : z = 0 then 0 else TauCeti.Divisor.poles hF (Units.mk0 z hz)

/-- Degree of the pole divisor `polesOrZero hF z` of `z : F`. -/
noncomputable def poleDeg (z : F) : ℤ :=
  TauCeti.Divisor.degree (polesOrZero hF z)

lemma polesOrZero_of_ne_zero {z : F} (hz : z ≠ 0) :
    polesOrZero hF z = TauCeti.Divisor.poles hF (Units.mk0 z hz) := by
  simp [polesOrZero, hz]

lemma exp_coeff_polesOrZero (z : F) (P : TauCeti.Place K F) :
    WithZero.exp ((polesOrZero hF z).coeff P) = max (1 : ℤᵐ⁰) (P.valuation z) := by
  by_cases hz : z = 0
  · subst hz; simp [polesOrZero, TauCeti.AlgebraicGeometry.WeilDivisor.coeff_zero]
  · rw [polesOrZero_of_ne_zero hF hz, TauCeti.Divisor.coeff_poles, Units.val_mk0,
      TauCeti.Place.valuation_eq_exp_neg_ord P hz]
    rcases le_or_gt (-P.ord z) 0 with hle | hge
    · rw [max_eq_right hle, WithZero.exp_zero,
        max_eq_left (by simpa [WithZero.exp_zero] using WithZero.exp_le_exp.mpr hle)]
    · rw [max_eq_left hge.le,
        max_eq_right (by simpa [WithZero.exp_zero] using WithZero.exp_le_exp.mpr hge.le)]

lemma poleDeg_eq_zero_of_isAlgebraic {y : F} (hy : IsAlgebraic K y) :
    poleDeg hF y = 0 := by
  by_cases hy0 : y = 0
  · subst hy0; simp [poleDeg, polesOrZero]
  · have hp0 : polesOrZero hF y = 0 := TauCeti.AlgebraicGeometry.WeilDivisor.ext fun P => by
      rw [polesOrZero_of_ne_zero hF hy0, TauCeti.Divisor.coeff_poles, Units.val_mk0,
        TauCeti.Place.ord_eq_zero_of_isAlgebraic P hy, neg_zero, max_self,
        TauCeti.AlgebraicGeometry.WeilDivisor.coeff_zero]
    simp [poleDeg, hp0]

lemma two_mul_morphismDeg_some (W : WeierstrassCurve.Affine K)
    {x y : F} (h : (W.baseChange F).Nonsingular x y) :
    2 * (morphismDeg (k := K) (W := W) (.some x y h) : ℤ) = poleDeg hF x := by
  by_cases hx : Transcendental K x
  · rw [morphismDeg_some_of_transcendental h hx]
    set φ := WeierstrassCurve.Affine.functionFieldLift h.left hx
    have hfin := (WeierstrassCurve.Affine.finrank_map_ratFuncRange W φ).symm
    rw [map_ratFuncRange_eq_adjoin, WeierstrassCurve.Affine.functionFieldLift_genericX h.left hx] at hfin
    have hx0 : x ≠ 0 := fun h0 => hx (h0 ▸ isAlgebraic_zero)
    rw [poleDeg, polesOrZero_of_ne_zero hF hx0, TauCeti.Divisor.degree_poles hF (Units.mk0 x hx0) hx,
      Units.val_mk0, ← hfin]
    push_cast; ring
  · simp [morphismDeg, hx, poleDeg_eq_zero_of_isAlgebraic hF (not_not.mp hx)]

lemma morphismDeg_neg (W : WeierstrassCurve.Affine K) (P : (W.baseChange F).Point) :
    morphismDeg (k := K) (W := W) (-P) = morphismDeg (k := K) (W := W) P := by
  cases P with
  | zero => change morphismDeg (-0 : (W.baseChange F).Point) = morphismDeg 0; rw [neg_zero]
  | some x y h =>
    have h1 := two_mul_morphismDeg_some hF W h
    have h2 : (2 : ℤ) * morphismDeg (k := K) (W := W) (-Point.some x y h) = poleDeg hF x := by
      rw [WeierstrassCurve.Affine.Point.neg_some]; exact two_mul_morphismDeg_some hF W _
    omega

lemma poleDeg_algEquiv (α : F ≃ₐ[K] F) (x : F) :
    poleDeg hF (α x) = poleDeg hF x := by
  by_cases hx : Transcendental K x
  · have hαx : Transcendental K (α x) := Transcendental.algHom α.toAlgHom α.injective hx
    have hx0 : x ≠ 0 := fun h0 => hx (h0 ▸ isAlgebraic_zero)
    have hαx0 : α x ≠ 0 := fun h0 => hαx (h0 ▸ isAlgebraic_zero)
    have h1 : poleDeg hF (α x) = ↑(Module.finrank K⟮α x⟯ F) := by
      rw [poleDeg, polesOrZero_of_ne_zero hF hαx0]; convert TauCeti.Divisor.degree_poles hF (Units.mk0 (α x) hαx0) hαx <;> rfl
    have h2 : poleDeg hF x = ↑(Module.finrank K⟮x⟯ F) := by
      rw [poleDeg, polesOrZero_of_ne_zero hF hx0]; convert TauCeti.Divisor.degree_poles hF (Units.mk0 x hx0) hx <;> rfl
    rw [h1, h2, finrank_adjoin_algEquiv α x]
  · have hxalg : IsAlgebraic K x := not_not.mp hx
    rw [show poleDeg hF (α x) = 0 from by simpa using poleDeg_eq_zero_of_isAlgebraic hF (hxalg.algHom α.toAlgHom),
      poleDeg_eq_zero_of_isAlgebraic hF hxalg]

lemma morphismDeg_pointMap (W : WeierstrassCurve.Affine K) (α : F ≃ₐ[K] F)
    (P : (W.baseChange F).Point) :
    morphismDeg (k := K) (W := W) (WeierstrassCurve.Affine.Point.map α.toAlgHom P) =
      morphismDeg (k := K) (W := W) P := by
  cases P with
  | zero => change morphismDeg (WeierstrassCurve.Affine.Point.map α.toAlgHom 0) = morphismDeg 0; rw [map_zero]
  | some x y h =>
    have h1 := two_mul_morphismDeg_some hF W h
    have h2 : (2 : ℤ) * morphismDeg (k := K) (W := W)
        (WeierstrassCurve.Affine.Point.map α.toAlgHom (.some x y h)) = poleDeg hF (α x) := by
      rw [WeierstrassCurve.Affine.Point.map_some]; exact two_mul_morphismDeg_some hF W _
    have hp := poleDeg_algEquiv hF α x
    omega

lemma morphismDeg_two_smul_cmTwist (h2 : (2 : K) ≠ 0) {d : K} (hd : d ≠ 0)
    (P : ((cmCurve.twistCurve d).toAffine.baseChange F).Point) :
    let _ : (cmCurve.twistCurve d).IsElliptic := rsTwist_isElliptic h2 hd
    (morphismDeg (k := K) (W := (cmCurve.twistCurve d).toAffine) (2 • P) : ℤ) =
      4 * morphismDeg (k := K) (W := (cmCurve.twistCurve d).toAffine) P := by
  dsimp only
  have _ : (cmCurve.twistCurve d).IsElliptic := rsTwist_isElliptic h2 hd
  let W := (cmCurve.twistCurve d).toAffine
  have hm0 : morphismDeg (k := K) (W := W) (0 : (W.baseChange F).Point) = 0 := rfl
  rcases P with _ | ⟨x₁, y₁, h₁⟩
  · change (morphismDeg (k := K) (W := W) ((2 : ℕ) • (0 : (W.baseChange F).Point)) : ℤ) =
      4 * morphismDeg (k := K) (W := W) (0 : (W.baseChange F).Point)
    rw [nsmul_zero, hm0, Nat.cast_zero, mul_zero]
  set D : F := algebraMap K F d
  have h2F : (2 : F) ≠ 0 := by
    rw [← map_ofNat (algebraMap K F) 2]; exact (_root_.map_ne_zero (algebraMap K F)).mpr h2
  have h4F : (4 : F) ≠ 0 := by rw [show (4 : F) = 2 * 2 by norm_num]; exact mul_ne_zero h2F h2F
  have hdF : D ≠ 0 := (_root_.map_ne_zero _).mpr hd
  have heq1 : y₁ ^ 2 = x₁ ^ 3 - D ^ 2 * x₁ := by
    have he := h₁.left; rwa [cmCurve_twist_baseChange, cmCurve_twist_equation_iff] at he
  by_cases hy0 : y₁ = 0
  · have hc : (X ^ 3 - C (d ^ 2) * X : K[X]).coeff 3 = 1 := by compute_degree!
    have halg : IsAlgebraic K x₁ := ⟨X ^ 3 - C (d ^ 2) * X,
      fun h0 => one_ne_zero (by rw [← hc, h0, Polynomial.coeff_zero]),
      by simpa [D] using (by linear_combination -heq1 + y₁ * hy0 : x₁ ^ 3 - D ^ 2 * x₁ = 0)⟩
    have hneg : -Point.some x₁ y₁ h₁ = Point.some x₁ y₁ h₁ := by
      rw [WeierstrassCurve.Affine.Point.neg_some, WeierstrassCurve.Affine.Point.some.injEq,
        cmCurve_twist_baseChange_negY, hy0, neg_zero]
      exact ⟨rfl, rfl⟩
    have h2zero : (2 : ℕ) • Point.some x₁ y₁ h₁ = 0 := by
      rw [two_nsmul]; nth_rw 2 [← hneg]; exact add_neg_cancel _
    rw [h2zero, hm0, Nat.cast_zero]
    have hm1 := two_mul_morphismDeg_some hF W h₁
    rw [poleDeg_eq_zero_of_isAlgebraic hF halg] at hm1; omega
  have hne : ¬(x₁ = x₁ ∧ y₁ = (W.baseChange F).negY x₁ y₁) := by
    rw [cmCurve_twist_baseChange_negY]
    rintro ⟨_, h⟩; exact hy0 (mul_left_cancel₀ h2F (by linear_combination h))
  rw [two_nsmul, WeierstrassCurve.Affine.Point.add_some hne]
  set x₃ := (W.baseChange F).addX x₁ x₁ ((W.baseChange F).slope x₁ x₁ y₁ y₁)
  have hx3_eq : x₃ = (x₁ ^ 2 + D ^ 2) ^ 2 / (4 * y₁ ^ 2) := by
    dsimp only [x₃]
    rw [cmCurve_twist_baseChange_addX, cmCurve_twist_baseChange_slope_self h2 d hy0]
    have hlhs : ((3 * x₁ ^ 2 - D ^ 2) / (2 * y₁)) ^ 2 - x₁ - x₁ =
        ((3 * x₁ ^ 2 - D ^ 2) ^ 2 - 8 * x₁ * y₁ ^ 2) / (4 * y₁ ^ 2) := by
      field_simp [h2F, hy0]; ring
    rw [hlhs, heq1]; ring
  refine (by omega : ∀ a b : ℤ, 2 * a = 4 * (2 * b) → a = 4 * b) _ _ ?_
  rw [two_mul_morphismDeg_some hF W _, two_mul_morphismDeg_some hF W h₁]
  have hx1_ne : x₁ ≠ 0 := fun hx0 => hy0 (mul_self_eq_zero.mp (by
    simpa [sq] using (by rw [heq1, hx0]; ring : y₁ ^ 2 = 0)))
  by_cases hsq_zero : x₁ ^ 2 + D ^ 2 = 0
  · have hc : (X ^ 2 + C (d ^ 2) : K[X]).coeff 2 = 1 := by compute_degree!
    have halg1 : IsAlgebraic K x₁ := ⟨X ^ 2 + C (d ^ 2),
      fun hp => one_ne_zero (by rw [← hc, hp, Polynomial.coeff_zero]),
      by simpa [D] using hsq_zero⟩
    have halg3 : IsAlgebraic K x₃ := by rw [hx3_eq, hsq_zero]; simp [isAlgebraic_zero]
    rw [poleDeg_eq_zero_of_isAlgebraic hF halg3, poleDeg_eq_zero_of_isAlgebraic hF halg1, mul_zero]
  have hy2_ne : 4 * y₁ ^ 2 ≠ 0 := mul_ne_zero h4F (pow_ne_zero 2 hy0)
  have hx3_ne : x₃ ≠ 0 := by rw [hx3_eq]; exact div_ne_zero (pow_ne_zero 2 hsq_zero) hy2_ne
  have hdiv : polesOrZero hF x₃ =
      (4 : ℤ) • polesOrZero hF x₁ + TauCeti.Divisor.principal hF (Units.mk0 (4 * y₁ ^ 2) hy2_ne) := by
    refine TauCeti.AlgebraicGeometry.WeilDivisor.ext fun Q => ?_
    rw [polesOrZero_of_ne_zero hF hx3_ne, TauCeti.AlgebraicGeometry.WeilDivisor.coeff_add,
      TauCeti.AlgebraicGeometry.WeilDivisor.coeff_zsmul, polesOrZero_of_ne_zero hF hx1_ne,
      TauCeti.Divisor.coeff_poles, TauCeti.Divisor.coeff_poles,
      TauCeti.Divisor.coeff_principal, Units.val_mk0, Units.val_mk0, Units.val_mk0]
    have hx_m : x₁ ^ 2 - D ^ 2 ≠ 0 := fun hm0 => hy0 (mul_self_eq_zero.mp (by
      simpa [sq] using (by rw [heq1]; linear_combination x₁ * hm0 : y₁ ^ 2 = 0)))
    have hy_fac : 4 * y₁ ^ 2 = (4 : F) * x₁ * (x₁ ^ 2 - D ^ 2) := by linear_combination 4 * heq1
    have hord3 : Q.ord x₃ = 2 * Q.ord (x₁ ^ 2 + D ^ 2) - Q.ord (4 * y₁ ^ 2) := by
      rw [hx3_eq, Q.ord_div (pow_ne_zero 2 hsq_zero) hy2_ne, Q.ord_pow]; ring
    have halg4 : IsAlgebraic K (4 : F) := by
      rw [← map_ofNat (algebraMap K F) 4]; exact isAlgebraic_algebraMap (4 : K)
    have halgD2 : IsAlgebraic K (D ^ 2) := by
      dsimp only [D]; rw [← map_pow]; exact isAlgebraic_algebraMap (d ^ 2)
    have halg_negD2 : IsAlgebraic K (-(D ^ 2)) := halgD2.neg
    have halg_neg2D2 : IsAlgebraic K (-(2 * D ^ 2)) := by
      dsimp only [D]; rw [← map_pow, ← map_ofNat (algebraMap K F) 2, ← map_mul, ← map_neg]
      exact isAlgebraic_algebraMap (-(2 * d ^ 2))
    have hord4y : Q.ord (4 * y₁ ^ 2) = Q.ord x₁ + Q.ord (x₁ ^ 2 - D ^ 2) := by
      rw [hy_fac, Q.ord_mul (mul_ne_zero h4F hx1_ne) hx_m, Q.ord_mul h4F hx1_ne,
        Q.ord_eq_zero_of_isAlgebraic halg4, zero_add]
    have hordD : Q.ord (D ^ 2) = 0 := Q.ord_eq_zero_of_isAlgebraic halgD2
    have hord_negD : Q.ord (-(D ^ 2)) = 0 := Q.ord_eq_zero_of_isAlgebraic halg_negD2
    have hord2D : Q.ord (-(2 * D ^ 2)) = 0 := Q.ord_eq_zero_of_isAlgebraic halg_neg2D2
    by_cases hneg : Q.ord x₁ < 0
    · have hp : Q.ord (x₁ ^ 2 + D ^ 2) = 2 * Q.ord x₁ := by
        rw [Q.ord_add_eq_min_of_ord_ne (pow_ne_zero 2 hx1_ne) (pow_ne_zero 2 hdF)
          (by rw [Q.ord_pow, hordD]; omega), Q.ord_pow, hordD]
        omega
      have hm : Q.ord (x₁ ^ 2 - D ^ 2) = 2 * Q.ord x₁ := by
        rw [sub_eq_add_neg, Q.ord_add_eq_min_of_ord_ne (pow_ne_zero 2 hx1_ne)
          (neg_ne_zero.mpr (pow_ne_zero 2 hdF)) (by rw [Q.ord_pow, hord_negD]; omega),
          Q.ord_pow, hord_negD]
        omega
      rw [hord3, hp, hord4y, hm]; omega
    · have hge : 0 ≤ Q.ord x₁ := le_of_not_gt hneg
      have hval1 : Q.valuation x₁ ≤ 1 := by
        rw [TauCeti.Place.valuation_eq_exp_neg_ord Q hx1_ne]
        simpa [WithZero.exp_zero] using WithZero.exp_le_exp.mpr (by omega : -Q.ord x₁ ≤ 0)
      have hvalD : Q.valuation (D ^ 2) = 1 :=
        TauCeti.Place.valuation_eq_one_of_isAlgebraic Q halgD2 (pow_ne_zero 2 hdF)
      have hval_ge0 : ∀ {u : F}, u ≠ 0 → Q.valuation u ≤ 1 → 0 ≤ Q.ord u := fun {u} hu hvu => by
        rw [TauCeti.Place.valuation_eq_exp_neg_ord Q hu] at hvu
        have := WithZero.exp_le_exp.mp (by simpa [WithZero.exp_zero] using hvu)
        omega
      have hord_p : 0 ≤ Q.ord (x₁ ^ 2 + D ^ 2) := hval_ge0 hsq_zero <|
        le_trans (Q.valuation.map_add _ _) (max_le (by rw [Q.valuation.map_pow]; exact pow_le_one' hval1 2) hvalD.le)
      have hord_m : 0 ≤ Q.ord (x₁ ^ 2 - D ^ 2) := hval_ge0 hx_m <| by
        rw [sub_eq_add_neg]
        exact le_trans (Q.valuation.map_add _ _) (max_le (by rw [Q.valuation.map_pow]; exact pow_le_one' hval1 2)
          (by rw [Q.valuation.map_neg]; exact hvalD.le))
      have hcop : Q.ord (x₁ ^ 2 + D ^ 2) = 0 ∨ Q.ord (4 * y₁ ^ 2) = 0 := by
        by_cases hp0 : Q.ord (x₁ ^ 2 + D ^ 2) = 0
        · exact Or.inl hp0
        · right
          have hne_x : Q.ord x₁ = 0 := by
            by_contra hx0
            have hp' := Q.ord_add_eq_min_of_ord_ne (pow_ne_zero 2 hx1_ne) (pow_ne_zero 2 hdF)
              (by rw [Q.ord_pow, hordD]; omega)
            rw [Q.ord_pow, hordD] at hp'; omega
          have hm' : Q.ord (x₁ ^ 2 - D ^ 2) = 0 := by
            rw [show x₁ ^ 2 - D ^ 2 = (x₁ ^ 2 + D ^ 2) + (-(2 * D ^ 2)) by ring,
              Q.ord_add_eq_min_of_ord_ne hsq_zero (neg_ne_zero.mpr (mul_ne_zero h2F (pow_ne_zero 2 hdF)))
                (by rw [hord2D]; omega), hord2D]
            omega
          rw [hord4y, hne_x, hm', add_zero]
      have hord4y_ge : 0 ≤ Q.ord (4 * y₁ ^ 2) := by linarith
      rcases hcop with h0 | h0 <;> rw [h0] at hord3 <;> omega
  have hdeg := congrArg TauCeti.Divisor.degree hdiv
  rw [TauCeti.Divisor.degree_add, TauCeti.Divisor.degree_zsmul,
    TauCeti.Divisor.degree_principal] at hdeg
  change poleDeg hF x₃ = 4 * poleDeg hF x₁ + 0 at hdeg
  dsimp only [x₃] at hdeg
  omega

theorem morphismDeg_parallelogram (h2 : (2 : K) ≠ 0) {d : K} (hd : d ≠ 0)
    (P₁ P₂ : ((cmCurve.twistCurve d).toAffine.baseChange F).Point) :
    let _ : (cmCurve.twistCurve d).IsElliptic := rsTwist_isElliptic h2 hd
    (morphismDeg (k := K) (W := (cmCurve.twistCurve d).toAffine) (P₁ + P₂) : ℤ) +
        morphismDeg (k := K) (W := (cmCurve.twistCurve d).toAffine) (P₁ - P₂) =
      2 * morphismDeg (k := K) (W := (cmCurve.twistCurve d).toAffine) P₁ +
        2 * morphismDeg (k := K) (W := (cmCurve.twistCurve d).toAffine) P₂ := by
  dsimp only
  have _ : (cmCurve.twistCurve d).IsElliptic := rsTwist_isElliptic h2 hd
  let W := (cmCurve.twistCurve d).toAffine
  have hm0 : morphismDeg (k := K) (W := W) (0 : (W.baseChange F).Point) = 0 := rfl
  rcases P₁ with _ | ⟨x₁, y₁, h₁⟩
  · change (morphismDeg (k := K) (W := W) (0 + P₂) : ℤ) + morphismDeg (k := K) (W := W) (0 - P₂) =
      2 * morphismDeg (k := K) (W := W) (0 : (W.baseChange F).Point) +
      2 * morphismDeg (k := K) (W := W) P₂
    rw [zero_add, zero_sub, hm0, morphismDeg_neg hF W P₂]; ring
  rcases P₂ with _ | ⟨x₂, y₂, h₂⟩
  · change (morphismDeg (k := K) (W := W) (Point.some x₁ y₁ h₁ + 0) : ℤ) +
        morphismDeg (k := K) (W := W) (Point.some x₁ y₁ h₁ - 0) =
      2 * morphismDeg (k := K) (W := W) (Point.some x₁ y₁ h₁) +
        2 * morphismDeg (k := K) (W := W) (0 : (W.baseChange F).Point)
    rw [add_zero, sub_zero, hm0]; ring
  set D : F := algebraMap K F d
  have h2F : (2 : F) ≠ 0 := by
    rw [← map_ofNat (algebraMap K F) 2]; exact (_root_.map_ne_zero (algebraMap K F)).mpr h2
  have hdF : D ≠ 0 := (_root_.map_ne_zero _).mpr hd
  have heq1 : y₁ ^ 2 = x₁ ^ 3 - D ^ 2 * x₁ := by
    have he := h₁.left; rwa [cmCurve_twist_baseChange, cmCurve_twist_equation_iff] at he
  have heq2 : y₂ ^ 2 = x₂ ^ 3 - D ^ 2 * x₂ := by
    have he := h₂.left; rwa [cmCurve_twist_baseChange, cmCurve_twist_equation_iff] at he
  by_cases hx12 : x₁ = x₂
  · subst hx12
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp (by rw [heq1, heq2] : y₁ ^ 2 = y₂ ^ 2) with rfl | rfl
    · have heqP : Point.some x₁ y₁ h₁ = Point.some x₁ y₁ h₂ := rfl
      rw [heqP, sub_self, ← two_nsmul, hm0, morphismDeg_two_smul_cmTwist hF h2 hd]; ring
    · have hneg2 : Point.some x₁ (-y₂) h₁ = -Point.some x₁ y₂ h₂ := by
        rw [WeierstrassCurve.Affine.Point.neg_some, WeierstrassCurve.Affine.Point.some.injEq,
          cmCurve_twist_baseChange_negY]
        exact ⟨rfl, rfl⟩
      rw [hneg2, neg_add_cancel, sub_eq_add_neg, ← two_nsmul, hm0,
        morphismDeg_two_smul_cmTwist hF h2 hd, morphismDeg_neg hF W]; ring
  have hne1 : ¬(x₁ = x₂ ∧ y₁ = (W.baseChange F).negY x₂ y₂) := fun h => hx12 h.1
  have hne2 : ¬(x₁ = x₂ ∧ y₁ = (W.baseChange F).negY x₂ ((W.baseChange F).negY x₂ y₂)) :=
    fun h => hx12 h.1
  rw [WeierstrassCurve.Affine.Point.add_some hne1, sub_eq_add_neg,
    WeierstrassCurve.Affine.Point.neg_some, WeierstrassCurve.Affine.Point.add_some hne2]
  set x₃ := (W.baseChange F).addX x₁ x₂ ((W.baseChange F).slope x₁ x₂ y₁ y₂)
  set x₄ := (W.baseChange F).addX x₁ x₂
    ((W.baseChange F).slope x₁ x₂ y₁ ((W.baseChange F).negY x₂ y₂))
  refine (by omega : ∀ a b c d : ℤ, 2 * a + 2 * b = 2 * (2 * c) + 2 * (2 * d) →
    a + b = 2 * c + 2 * d) _ _ _ _ ?_
  rw [two_mul_morphismDeg_some hF W _, two_mul_morphismDeg_some hF W _,
    two_mul_morphismDeg_some hF W h₁, two_mul_morphismDeg_some hF W h₂]
  set Δ := x₁ - x₂
  set S := (x₁ + x₂) * (x₁ * x₂ - D ^ 2)
  set A := 2 * (x₁ + x₂) * (x₁ * x₂ - D ^ 2)
  set B := x₁ * x₂ + D ^ 2
  have hΔ : Δ ≠ 0 := sub_ne_zero.mpr hx12
  have hΔ2 : Δ ^ 2 ≠ 0 := pow_ne_zero 2 hΔ
  have hx3_eq : x₃ = (S - 2 * y₁ * y₂) / Δ ^ 2 := by
    dsimp only [x₃, S, Δ]
    rw [cmCurve_twist_baseChange_addX, WeierstrassCurve.Affine.slope_of_X_ne hx12]
    field_simp [hΔ]; linear_combination heq1 + heq2
  have hx4_eq : x₄ = (S + 2 * y₁ * y₂) / Δ ^ 2 := by
    dsimp only [x₄, S, Δ]
    rw [cmCurve_twist_baseChange_addX, WeierstrassCurve.Affine.slope_of_X_ne hx12,
      cmCurve_twist_baseChange_negY]
    field_simp [hΔ]; linear_combination heq1 + heq2
  have hx34_add : x₃ + x₄ = A / Δ ^ 2 := by rw [hx3_eq, hx4_eq]; dsimp [A, S]; ring
  have hx34_mul : x₃ * x₄ = B ^ 2 / Δ ^ 2 := by
    rw [hx3_eq, hx4_eq]
    calc ((S - 2 * y₁ * y₂) / Δ ^ 2) * ((S + 2 * y₁ * y₂) / Δ ^ 2)
        = (S ^ 2 - 4 * (y₁ ^ 2 * y₂ ^ 2)) / Δ ^ 4 := by ring_nf
      _ = (S ^ 2 - 4 * ((x₁ ^ 3 - D ^ 2 * x₁) * (x₂ ^ 3 - D ^ 2 * x₂))) / Δ ^ 4 := by rw [heq1, heq2]
      _ = B ^ 2 / Δ ^ 2 := by dsimp [S, B, Δ]; field_simp [hΔ]; ring
  have hdiv : polesOrZero hF x₃ + polesOrZero hF x₄ =
      (2 : ℤ) • polesOrZero hF x₁ + (2 : ℤ) • polesOrZero hF x₂ +
        TauCeti.Divisor.principal hF (Units.mk0 (Δ ^ 2) hΔ2) := by
    refine TauCeti.AlgebraicGeometry.WeilDivisor.ext fun Q => ?_
    rw [TauCeti.AlgebraicGeometry.WeilDivisor.coeff_add,
      TauCeti.AlgebraicGeometry.WeilDivisor.coeff_add,
      TauCeti.AlgebraicGeometry.WeilDivisor.coeff_add,
      TauCeti.AlgebraicGeometry.WeilDivisor.coeff_zsmul,
      TauCeti.AlgebraicGeometry.WeilDivisor.coeff_zsmul,
      TauCeti.Divisor.coeff_principal, Units.val_mk0]
    have hv2 : Q.valuation (2 : F) = 1 :=
      TauCeti.Place.valuation_eq_one_of_isAlgebraic Q
        (by rw [← map_ofNat (algebraMap K F) 2]; exact isAlgebraic_algebraMap (2 : K)) h2F
    have hvD : Q.valuation D = 1 :=
      TauCeti.Place.valuation_eq_one_of_isAlgebraic Q (isAlgebraic_algebraMap d) hdF
    have hu_eq : Q.valuation (Δ ^ 2) = WithZero.exp (-Q.ord (Δ ^ 2)) :=
      TauCeti.Place.valuation_eq_exp_neg_ord Q hΔ2
    have hmul_eq : WithZero.exp ((polesOrZero hF x₃).coeff Q + (polesOrZero hF x₄).coeff Q) *
          Q.valuation (Δ ^ 2) =
        WithZero.exp ((2 : ℤ) * (polesOrZero hF x₁).coeff Q +
          (2 : ℤ) * (polesOrZero hF x₂).coeff Q + Q.ord (Δ ^ 2)) *
          Q.valuation (Δ ^ 2) := by
      rw [WithZero.exp_add, exp_coeff_polesOrZero, exp_coeff_polesOrZero, valuation_quad_pole_eq,
        hx34_add, hx34_mul, withZero_max_mul, withZero_max_mul, one_mul,
        ← Q.valuation.map_mul, div_mul_cancel₀ _ hΔ2, ← Q.valuation.map_mul, div_mul_cancel₀ _ hΔ2,
        cmCurve_twist_valuation_quad Q.valuation hv2 hvD x₁ x₂,
        ← exp_coeff_polesOrZero (hF := hF), ← exp_coeff_polesOrZero (hF := hF), sq, sq,
        ← WithZero.exp_add, ← WithZero.exp_add, ← WithZero.exp_add, hu_eq, ← WithZero.exp_add]
      congr 1; ring
    simpa only [smul_eq_mul] using WithZero.exp_injective
      (mul_right_cancel₀ (by rw [hu_eq]; exact WithZero.coe_ne_zero) hmul_eq)
  have hdeg := congrArg TauCeti.Divisor.degree hdiv
  rw [TauCeti.Divisor.degree_add, TauCeti.Divisor.degree_add, TauCeti.Divisor.degree_add,
    TauCeti.Divisor.degree_zsmul, TauCeti.Divisor.degree_zsmul,
    TauCeti.Divisor.degree_principal] at hdeg
  change poleDeg hF x₃ + poleDeg hF x₄ = 2 * poleDeg hF x₁ + 2 * poleDeg hF x₂ + 0 at hdeg
  dsimp only [x₃, x₄] at hdeg
  omega

end FunctionFieldPoleDegFF

end FunctionFieldPoleDeg

/-- **Lemma 8.3**: For any field `K` with `2, 3 ≠ 0`, `d ∈ Kˣ`, and integers `a₁, a₂, a₃ : ℤ`,
`deg(a₁ ϕ₁ + a₂ ϕ₂ + a₃ ϕ₃) = 4 (a₁² + a₂² + a₃²)`. -/
theorem rsMorphism_degree_linearComb (K : Type*) [Field K] (h2 : (2 : K) ≠ 0) (h3 : (3 : K) ≠ 0)
    (d : K) (hd : d ≠ 0)
    [Fact (Irreducible (twistCurvePoly K (rubinSilverbergCurve.g.map (Int.castRingHom K)) d))]
    (a₁ a₂ a₃ : ℤ) :
    let _ : (cmCurve.twistCurve d).IsElliptic := rsTwist_isElliptic h2 hd
    (morphismDeg (k := K) (W := (cmCurve.twistCurve d).toAffine)
        (a₁ • rsGenericPoint K h2 h3 d hd 0 +
         a₂ • rsGenericPoint K h2 h3 d hd 1 +
         a₃ • rsGenericPoint K h2 h3 d hd 2) : ℤ) =
      4 * (a₁ ^ 2 + a₂ ^ 2 + a₃ ^ 2) := by
  dsimp only
  have _ : (cmCurve.twistCurve d).IsElliptic := rsTwist_isElliptic h2 hd
  let gK := rubinSilverbergCurve.g.map (Int.castRingHom K)
  let F := HyperellipticField K gK d
  have hF : TauCeti.IsFunctionField K F := HyperellipticField.isFunctionField
  set W := (cmCurve.twistCurve d).toAffine
  let deg : (W.baseChange F).Point → ℤ := fun P => (morphismDeg (k := K) (W := W) P : ℤ)
  have h0 : deg 0 = 0 := rfl
  have hneg : ∀ P, deg (-P) = deg P := fun P => congrArg Int.ofNat (morphismDeg_neg hF W P)
  have hpar : ∀ P₁ P₂, deg (P₁ + P₂) + deg (P₁ - P₂) = 2 * deg P₁ + 2 * deg P₂ :=
    fun P₁ P₂ => morphismDeg_parallelogram hF h2 hd P₁ P₂
  have hτ := rsTau_map_rsGenericPoint K h2 h3 d hd
  have hσ := rsSigma_map_rsGenericPoint K h2 h3 d hd
  have horth : ∀ {P Q : (W.baseChange F).Point} (α : F ≃ₐ[K] F),
      WeierstrassCurve.Affine.Point.map α.toAlgHom P = P →
      WeierstrassCurve.Affine.Point.map α.toAlgHom Q = -Q →
      bilinearDegPairing deg P Q = 0 := fun {P Q} α hαP hαQ => by
    have hinv : deg (P + Q) = deg (P - Q) := by
      calc deg (P + Q) = deg (WeierstrassCurve.Affine.Point.map α.toAlgHom (P + Q)) :=
            (congrArg Int.ofNat (morphismDeg_pointMap hF W α (P + Q))).symm
        _ = deg (P - Q) := by rw [map_add, hαP, hαQ, ← sub_eq_add_neg]
    have hp := hpar P Q
    rw [hinv] at hp
    simp only [bilinearDegPairing, (by linarith : deg (P + Q) - deg P - deg Q = 0),
      Int.cast_zero, zero_div]
  have hmain := deg_linearComb3_orthogonal deg h0 hneg hpar
    (horth (rsSigma K gK d (sigmaRatFunc_rsG K)) hσ.1 hσ.2.1)
    (horth (rsTau K gK d (tauRatFunc_rsG K)) hτ.1 hτ.2.2)
    (horth (rsTau K gK d (tauRatFunc_rsG K)) hτ.2.1 hτ.2.2) a₁ a₂ a₃
  have hdeg4 : ∀ i : Fin 3, deg (rsGenericPoint K h2 h3 d hd i) = 4 := fun i =>
    congrArg Int.ofNat (morphismDeg_rsGenericPoint K h2 h3 d hd i)
  rw [hdeg4 0, hdeg4 1, hdeg4 2] at hmain
  linear_combination hmain

end Lemma83

/-! ## Section 8.1: Lemma 8.4 — `(H2)` over `𝔽̄_p` for `p > 3` -/

section Lemma84

section DivisorPushforward

section DivisorPushBasic

variable {k F : Type*} [Field k] [Field F] [Algebra k F]

lemma place_map_symm_map (α : F ≃ₐ[k] F) (P : TauCeti.Place k F) :
    TauCeti.Place.map α.symm (TauCeti.Place.map α P) = P := by
  refine TauCeti.Place.ext (Valuation.ext fun x => ?_)
  rw [TauCeti.Place.valuation_map, TauCeti.Place.valuation_map, AlgEquiv.symm_symm,
    AlgEquiv.symm_apply_apply]

lemma place_map_map_symm (α : F ≃ₐ[k] F) (P : TauCeti.Place k F) :
    TauCeti.Place.map α (TauCeti.Place.map α.symm P) = P :=
  place_map_symm_map α.symm P

/-- Pushforward of divisors on `F / k` along a `k`-automorphism `α : F ≃ₐ[k] F`. -/
noncomputable def divPush (α : F ≃ₐ[k] F) : TauCeti.Divisor k F →+ TauCeti.Divisor k F :=
  TauCeti.AlgebraicGeometry.WeilDivisor.pushforward (TauCeti.Place.map α)

lemma coeff_divPush (α : F ≃ₐ[k] F) (D : TauCeti.Divisor k F) (Q : TauCeti.Place k F) :
    (divPush α D).coeff Q = D.coeff (TauCeti.Place.map α.symm Q) := by
  dsimp only [divPush]
  rw [TauCeti.AlgebraicGeometry.WeilDivisor.coeff_pushforward,
    Finset.sum_eq_single (TauCeti.Place.map α.symm Q)]
  · intro P hP hne; exfalso; apply hne
    rw [← (Finset.mem_filter.mp hP).2, place_map_symm_map]
  · intro hnmem; by_contra h0
    exact hnmem (Finset.mem_filter.mpr ⟨Finsupp.mem_support_iff.mpr h0, place_map_map_symm α Q⟩)

lemma divPush_principal (hF : TauCeti.IsFunctionField k F) (α : F ≃ₐ[k] F) (u : Fˣ) :
    divPush α (TauCeti.Divisor.principal hF u) =
      TauCeti.Divisor.principal hF (Units.map α.toRingEquiv.toMonoidHom u) := by
  refine TauCeti.AlgebraicGeometry.WeilDivisor.ext fun Q => ?_
  rw [coeff_divPush, TauCeti.Divisor.coeff_principal, TauCeti.Divisor.coeff_principal]
  simp [TauCeti.Place.ord_map]

lemma degree_divPush (α : F ≃ₐ[k] F) (D : TauCeti.Divisor k F) :
    TauCeti.Divisor.degree (divPush α D) = TauCeti.Divisor.degree D := by
  rw [TauCeti.Divisor.degree_eq_weightedDegree, TauCeti.Divisor.degree_eq_weightedDegree]
  dsimp only [divPush]
  rw [TauCeti.AlgebraicGeometry.WeilDivisor.weightedDegree_pushforward,
    show ((fun P : TauCeti.Place k F => (P.degree : ℤ)) ∘ TauCeti.Place.map α) =
      fun P => (P.degree : ℤ) from funext fun P => congrArg Nat.cast (TauCeti.Place.degree_map α P)]

/-- Induced pushforward endomorphism on the divisor class group of `F / k` along `α : F ≃ₐ[k] F`. -/
noncomputable def classPush (hF : TauCeti.IsFunctionField k F) (α : F ≃ₐ[k] F) :
    (TauCeti.Place.orderSystem hF).ClassGroup →+ (TauCeti.Place.orderSystem hF).ClassGroup :=
  TauCeti.AlgebraicGeometry.WeilDivisor.OrderSystem.ClassGroup.lift (TauCeti.Place.orderSystem hF)
    ((TauCeti.Place.orderSystem hF).divisorClass.comp (divPush α))
    fun u => by
      simp only [AddMonoidHom.comp_apply]
      rw [TauCeti.Divisor.principalDivisor_eq hF, divPush_principal,
        TauCeti.Divisor.divisorClass_eq_zero_iff]
      exact ⟨Units.map α.toRingEquiv.toMonoidHom (Additive.toMul u), rfl⟩

@[simp]
lemma classPush_divisorClass (hF : TauCeti.IsFunctionField k F) (α : F ≃ₐ[k] F)
    (D : TauCeti.Divisor k F) :
    classPush hF α ((TauCeti.Place.orderSystem hF).divisorClass D) =
      (TauCeti.Place.orderSystem hF).divisorClass (divPush α D) :=
  TauCeti.AlgebraicGeometry.WeilDivisor.OrderSystem.ClassGroup.lift_divisorClass _ _ _ D

lemma degreeClass_classPush (hF : TauCeti.IsFunctionField k F) (α : F ≃ₐ[k] F)
    (c : (TauCeti.Place.orderSystem hF).ClassGroup) :
    TauCeti.Divisor.degreeClass hF (classPush hF α c) = TauCeti.Divisor.degreeClass hF c := by
  obtain ⟨D, rfl⟩ := (TauCeti.Place.orderSystem hF).divisorClass_surjective c
  rw [classPush_divisorClass, TauCeti.Divisor.degreeClass_divisorClass,
    TauCeti.Divisor.degreeClass_divisorClass, degree_divPush]

/-- Restriction of `classPush hF α` to the degree-zero divisor class group. -/
noncomputable def divDegZeroMap (hF : TauCeti.IsFunctionField k F) (α : F ≃ₐ[k] F) :
    ↥(TauCeti.Divisor.degreeClass hF).ker →+ ↥(TauCeti.Divisor.degreeClass hF).ker where
  toFun c := ⟨classPush hF α c.1, by rw [AddMonoidHom.mem_ker, degreeClass_classPush]; exact c.2⟩
  map_zero' := Subtype.ext (map_zero _)
  map_add' x y := Subtype.ext (map_add _ _ _)

end DivisorPushBasic

lemma divPush_conorm {k F₀ F : Type*} [Field k] [Field F₀] [Field F] [Algebra k F₀] [Algebra k F]
    (α : F ≃ₐ[k] F)
    (inst₁ inst₂ : Algebra F₀ F)
    (hcompat : ∀ x : F₀, @algebraMap F₀ F _ _ inst₂ x = α (@algebraMap F₀ F _ _ inst₁ x))
    (hsca₁ : @IsScalarTower k F₀ F _ inst₁.toSMul _)
    (hsca₂ : @IsScalarTower k F₀ F _ inst₂.toSMul _)
    (hint₁ : @Algebra.IsIntegral F₀ F _ _ inst₁)
    (hint₂ : @Algebra.IsIntegral F₀ F _ _ inst₂)
    (hfin₁ : ∀ P : TauCeti.Place k F₀,
      Finite { P' : TauCeti.Place k F //
        @TauCeti.Place.restrict k k F₀ F _ _ _ _ _ _ _ inst₁ _ _ hsca₁ P' hint₁ = P })
    (hfin₂ : ∀ P : TauCeti.Place k F₀,
      Finite { P' : TauCeti.Place k F //
        @TauCeti.Place.restrict k k F₀ F _ _ _ _ _ _ _ inst₂ _ _ hsca₂ P' hint₂ = P })
    (D : TauCeti.Divisor k F₀) :
    divPush α (@TauCeti.Divisor.conorm k k F₀ F _ _ _ _ _ _ _ inst₁ _ _ hsca₁ hint₁ hfin₁ D) =
      @TauCeti.Divisor.conorm k k F₀ F _ _ _ _ _ _ _ inst₂ _ _ hsca₂ hint₂ hfin₂ D := by
  refine TauCeti.AlgebraicGeometry.WeilDivisor.ext fun Q => ?_
  rw [coeff_divPush,
    @TauCeti.Divisor.coeff_conorm k k F₀ F _ _ _ _ _ _ _ inst₁ _ _ hsca₁ hint₁ hfin₁ D
      (TauCeti.Place.map α.symm Q),
    @TauCeti.Divisor.coeff_conorm k k F₀ F _ _ _ _ _ _ _ inst₂ _ _ hsca₂ hint₂ hfin₂ D Q]
  have hcomap :
      Valuation.comap (@algebraMap F₀ F _ _ inst₁) (TauCeti.Place.map α.symm Q).valuation =
        Valuation.comap (@algebraMap F₀ F _ _ inst₂) Q.valuation := by
    refine Valuation.ext fun x => ?_
    rw [Valuation.comap_apply, Valuation.comap_apply, TauCeti.Place.valuation_map,
      AlgEquiv.symm_symm, hcompat x]
  have hrest :
      @TauCeti.Place.restrict k k F₀ F _ _ _ _ _ _ _ inst₁ _ _ hsca₁ (TauCeti.Place.map α.symm Q) hint₁ =
        @TauCeti.Place.restrict k k F₀ F _ _ _ _ _ _ _ inst₂ _ _ hsca₂ Q hint₂ := by
    rw [eq_comm,
      @TauCeti.Place.restrict_eq_iff_isEquiv_comap k k F₀ F _ _ _ _ _ _ _ inst₂ _ _ hsca₂ Q hint₂,
      ← hcomap,
      ← @TauCeti.Place.restrict_eq_iff_isEquiv_comap k k F₀ F _ _ _ _ _ _ _ inst₁ _ _ hsca₁
        (TauCeti.Place.map α.symm Q) hint₁]
  have hram :
      @TauCeti.Place.ramificationIdx k F₀ F _ _ _ _ inst₁ (TauCeti.Place.map α.symm Q) =
        @TauCeti.Place.ramificationIdx k F₀ F _ _ _ _ inst₂ Q := by
    rw [@TauCeti.Place.ramificationIdx_def k F₀ F _ _ _ _ inst₁,
      @TauCeti.Place.ramificationIdx_def k F₀ F _ _ _ _ inst₂, hcomap]
  rw [hrest, hram]

lemma divDegZeroMap_pointPullback {k F : Type*} [Field k] [Field F] [DecidableEq k] [Algebra k F]
    (W : WeierstrassCurve.Affine k) [W.IsElliptic] (hF : TauCeti.IsFunctionField k F)
    (α : F ≃ₐ[k] F) (φ : W.FunctionField →ₐ[k] F) (P : W.Point) :
    divDegZeroMap hF α (pointPullback W hF φ P) = pointPullback W hF (α.toAlgHom.comp φ) P := by
  have _ : let _ := φ.toRingHom.toAlgebra; FiniteDimensional W.FunctionField F :=
    finiteDimensional_of_algHom_functionField W hF φ
  have _ : let _ := (α.toAlgHom.comp φ).toRingHom.toAlgebra; FiniteDimensional W.FunctionField F :=
    finiteDimensional_of_algHom_functionField W hF (α.toAlgHom.comp φ)
  refine Subtype.ext ?_
  dsimp only [divDegZeroMap, pointPullback, AddMonoidHom.coe_mk, ZeroHom.coe_mk,
    AddMonoidHom.comp_apply, AddEquiv.coe_toAddMonoidHom]
  obtain ⟨D, hD⟩ := (TauCeti.Place.orderSystem W.isFunctionField).divisorClass_surjective
    (W.pointEquivDegreeZeroDivisorClass P : (TauCeti.Place.orderSystem W.isFunctionField).ClassGroup)
  rw [← hD, TauCeti.Divisor.conormClassGroup_divisorClass, classPush_divisorClass,
    TauCeti.Divisor.conormClassGroup_divisorClass]
  exact congrArg (TauCeti.Place.orderSystem hF).divisorClass
    (divPush_conorm α φ.toRingHom.toAlgebra (α.toAlgHom.comp φ).toRingHom.toAlgebra
      (fun _ => rfl) _ _ _ _ _ _ D)

lemma coeff_pushforward_bij {X Y : Type*} [DecidableEq Y] (f : X ≃ Y)
    (d : TauCeti.AlgebraicGeometry.WeilDivisor X) (y : Y) :
    (TauCeti.AlgebraicGeometry.WeilDivisor.pushforward f d).coeff y = d.coeff (f.symm y) := by
  rw [TauCeti.AlgebraicGeometry.WeilDivisor.coeff_pushforward, Finset.sum_eq_single (f.symm y)]
  · intro x hx hne
    exact absurd ((Equiv.eq_symm_apply f).mpr (Finset.mem_filter.mp hx).2) hne
  · intro hnmem; by_contra h0
    exact hnmem (Finset.mem_filter.mpr ⟨Finsupp.mem_support_iff.mpr h0, f.apply_symm_apply y⟩)

lemma comap_intValuation_eq {k R : Type*} [Field k] [CommRing R] [IsDedekindDomain R] [Algebra k R]
    (e : R ≃ₐ[k] R) (v : IsDedekindDomain.HeightOneSpectrum R) (r : R) :
    (v.comap e.toRingHom e.surjective).intValuation r = v.intValuation (e r) := by
  by_cases hr : r = 0
  · subst hr; simp only [map_zero]
  have her : e r ≠ 0 := fun h => hr (e.injective (by simpa using h))
  have him : Ideal.map e.toRingHom (v.comap e.toRingHom e.surjective).asIdeal = v.asIdeal :=
    Ideal.map_comap_of_surjective e.toRingHom e.surjective v.asIdeal
  have him2 : Ideal.map e.symm.toRingHom v.asIdeal =
      (v.comap e.toRingHom e.surjective).asIdeal :=
    (Ideal.comap_symm e.symm.toRingEquiv).symm
  have hdvd_iff : ∀ n : ℕ,
      ((v.comap e.toRingHom e.surjective).asIdeal ^ n ∣ Ideal.span {r}) ↔
        (v.asIdeal ^ n ∣ Ideal.span {e r}) := fun n => by
    constructor <;> rintro ⟨K, hK⟩
    · refine ⟨Ideal.map e.toRingHom K, ?_⟩
      have hmap := congrArg (Ideal.map e.toRingHom) hK
      rw [Ideal.map_mul, Ideal.map_pow, Ideal.map_span, Set.image_singleton, him] at hmap
      exact hmap
    · refine ⟨Ideal.map e.symm.toRingHom K, ?_⟩
      have hmap := congrArg (Ideal.map e.symm.toRingHom) hK
      rw [Ideal.map_mul, Ideal.map_pow, Ideal.map_span, Set.image_singleton,
        show e.symm.toRingEquiv.toRingHom (e r) = r from e.symm_apply_apply r, him2] at hmap
      exact hmap
  have hle : ∀ (v₁ v₂ : IsDedekindDomain.HeightOneSpectrum R) (x₁ x₂ : R),
      x₁ ≠ 0 → x₂ ≠ 0 → (∀ n : ℕ, v₁.asIdeal ^ n ∣ Ideal.span {x₁} → v₂.asIdeal ^ n ∣ Ideal.span {x₂}) →
      v₂.intValuation x₂ ≤ v₁.intValuation x₁ := fun v₁ v₂ x₁ x₂ hx₁ hx₂ h => by
    set m₁ := (Associates.mk v₁.asIdeal).count (Associates.mk (Ideal.span {x₁})).factors
    have hv₁ : v₁.intValuation x₁ = WithZero.exp (-↑m₁) := by
      simp [IsDedekindDomain.HeightOneSpectrum.intValuation_apply,
        IsDedekindDomain.HeightOneSpectrum.intValuationDef, hx₁, m₁]
    rw [hv₁, IsDedekindDomain.HeightOneSpectrum.intValuation_le_pow_iff_dvd]
    exact h m₁ ((IsDedekindDomain.HeightOneSpectrum.intValuation_le_pow_iff_dvd v₁ x₁ m₁).mp hv₁.le)
  exact le_antisymm
    (hle v _ (e r) r her hr fun n h => (hdvd_iff n).mpr h)
    (hle _ v r (e r) hr her fun n h => (hdvd_iff n).mp h)

lemma place_map_ofPrime {k F R : Type*} [Field k] [Field F] [CommRing R] [IsDedekindDomain R]
    [Algebra k R] [Algebra R F] [IsFractionRing R F] [Algebra k F] [IsScalarTower k R F]
    (α : F ≃ₐ[k] F) (e : R ≃ₐ[k] R)
    (he : ∀ r : R, α (algebraMap R F r) = algebraMap R F (e r))
    (v : IsDedekindDomain.HeightOneSpectrum R) :
    TauCeti.Place.map α.symm (TauCeti.Place.ofPrime k F v) =
      TauCeti.Place.ofPrime k F (v.comap e.toRingHom e.surjective) := by
  refine TauCeti.Place.ext (Valuation.ext fun f => ?_)
  rw [TauCeti.Place.valuation_map, AlgEquiv.symm_symm,
    TauCeti.Place.valuation_ofPrime, TauCeti.Place.valuation_ofPrime]
  obtain ⟨⟨r, s⟩, hrs⟩ := IsLocalization.surj (nonZeroDivisors R) f
  have hs0 : (s : R) ≠ 0 := nonZeroDivisors.ne_zero s.2
  have hes0 : e s ≠ 0 := fun h => hs0 (by simpa using congrArg e.symm h)
  have hrs' : (algebraMap R F s.1) * f = algebraMap R F r := by rw [mul_comm]; exact hrs
  have hαrs : (algebraMap R F (e s.1)) * α f = algebraMap R F (e r) := by
    have h := congrArg α hrs'; rwa [map_mul, he s.1, he r] at h
  have hval_s : v.intValuation (e s.1) ≠ 0 := by
    intro h0
    rw [IsDedekindDomain.HeightOneSpectrum.intValuation_apply,
      IsDedekindDomain.HeightOneSpectrum.intValuationDef] at h0
    split_ifs at h0 with hs_zero
    · exact hes0 hs_zero
    · exact WithZero.coe_ne_zero h0
  have heq1 := congrArg (v.valuation F) hαrs
  rw [Valuation.map_mul, IsDedekindDomain.HeightOneSpectrum.valuation_of_algebraMap,
    IsDedekindDomain.HeightOneSpectrum.valuation_of_algebraMap] at heq1
  have heq2 := congrArg ((v.comap e.toRingHom e.surjective).valuation F) hrs'
  rw [Valuation.map_mul, IsDedekindDomain.HeightOneSpectrum.valuation_of_algebraMap,
    IsDedekindDomain.HeightOneSpectrum.valuation_of_algebraMap,
    comap_intValuation_eq e v s.1, comap_intValuation_eq e v r] at heq2
  exact mul_left_cancel₀ hval_s (heq1.trans heq2.symm)

lemma heightOneSpectrum_comap_symm {k R : Type*} [Field k] [CommRing R] [Algebra k R]
    (e : R ≃ₐ[k] R) (v : IsDedekindDomain.HeightOneSpectrum R) :
    (v.comap e.toRingHom e.surjective).comap e.symm.toRingHom e.symm.surjective = v := by
  ext x; change x ∈ Ideal.comap e.symm.toRingHom (Ideal.comap e.toRingHom v.asIdeal) ↔ _; simp

/-- Permutation of height-one prime ideals of `R` induced by a `k`-automorphism `e : R ≃ₐ[k] R`. -/
noncomputable def heightOneSpectrumEquiv {k R : Type*} [Field k] [CommRing R] [Algebra k R]
    (e : R ≃ₐ[k] R) :
    IsDedekindDomain.HeightOneSpectrum R ≃ IsDedekindDomain.HeightOneSpectrum R where
  toFun := IsDedekindDomain.HeightOneSpectrum.comap e.symm.toRingHom e.symm.surjective
  invFun := IsDedekindDomain.HeightOneSpectrum.comap e.toRingHom e.surjective
  left_inv := heightOneSpectrum_comap_symm e.symm
  right_inv := heightOneSpectrum_comap_symm e

lemma restrict_divPush {k F R : Type*} [Field k] [Field F] [CommRing R] [IsDedekindDomain R]
    [Algebra k R] [Algebra R F] [IsFractionRing R F] [Algebra k F] [IsScalarTower k R F]
    (α : F ≃ₐ[k] F) (e : R ≃ₐ[k] R)
    (he : ∀ r : R, α (algebraMap R F r) = algebraMap R F (e r))
    (D : TauCeti.Divisor k F) :
    TauCeti.Divisor.restrict R (divPush α D) =
      TauCeti.AlgebraicGeometry.WeilDivisor.pushforward (heightOneSpectrumEquiv e)
        (TauCeti.Divisor.restrict R D) := by
  refine TauCeti.AlgebraicGeometry.WeilDivisor.ext fun v => ?_
  rw [TauCeti.Divisor.coeff_restrict, coeff_divPush,
    coeff_pushforward_bij (heightOneSpectrumEquiv e), TauCeti.Divisor.coeff_restrict]
  exact congrArg D.coeff (place_map_ofPrime α e he v)

lemma algEquiv_ringHom_injective {A R : Type*} [CommRing A] [CommRing R] [Algebra A R]
    (e : R ≃ₐ[A] R) : Function.Injective e.toRingHom :=
  fun _ _ h => e.injective h

lemma classGroupAddEquiv_divisorClass_pushforward {k R F : Type*} [Field k] [CommRing R]
    [IsDedekindDomain R] [Field F] [Algebra R F] [IsFractionRing R F] [Algebra k R]
    (e : R ≃ₐ[k] R)
    (d : TauCeti.AlgebraicGeometry.WeilDivisor (IsDedekindDomain.HeightOneSpectrum R)) :
    TauCeti.AlgebraicGeometry.WeilDivisor.classGroupAddEquiv R F
        ((TauCeti.AlgebraicGeometry.WeilDivisor.OrderSystem.ofDedekindDomain R F).divisorClass
          (TauCeti.AlgebraicGeometry.WeilDivisor.pushforward (heightOneSpectrumEquiv e) d)) =
      Additive.ofMul (ClassGroup.map e.toRingHom (algEquiv_ringHom_injective e)
        (Additive.toMul (TauCeti.AlgebraicGeometry.WeilDivisor.classGroupAddEquiv R F
          ((TauCeti.AlgebraicGeometry.WeilDivisor.OrderSystem.ofDedekindDomain R F).divisorClass d)))) := by
  induction d using Finsupp.induction with
  | zero => simp
  | single_add v b d' _ _ ih =>
    have hmk : ClassGroup.map e.toRingHom (algEquiv_ringHom_injective e) v.classGroupMk =
        (heightOneSpectrumEquiv e v).classGroupMk := by
      rw [IsDedekindDomain.HeightOneSpectrum.classGroupMk_eq_mk0,
        IsDedekindDomain.HeightOneSpectrum.classGroupMk_eq_mk0, ClassGroup.map_mk0]
      exact congrArg ClassGroup.mk0 (Subtype.ext (Ideal.comap_symm e.toRingEquiv).symm)
    rw [map_add, TauCeti.AlgebraicGeometry.WeilDivisor.single_eq_zsmul_ofPoint v b,
      map_add, map_add, map_zsmul, map_zsmul, map_zsmul,
      TauCeti.AlgebraicGeometry.WeilDivisor.pushforward_ofPoint,
      TauCeti.AlgebraicGeometry.WeilDivisor.classGroupAddEquiv_divisorClass_ofPoint]
    conv_rhs =>
      rw [map_add, map_add, map_zsmul, map_zsmul,
        TauCeti.AlgebraicGeometry.WeilDivisor.classGroupAddEquiv_divisorClass_ofPoint]
    rw [ih]
    change b • Additive.ofMul (heightOneSpectrumEquiv e v).classGroupMk + _ =
      Additive.ofMul (ClassGroup.map e.toRingHom (algEquiv_ringHom_injective e)
        (Additive.toMul (b • Additive.ofMul v.classGroupMk + _)))
    rw [toMul_add, toMul_zsmul, toMul_ofMul, map_mul, map_zpow, hmk, ofMul_mul, ofMul_zpow]

lemma classGroupHom_divPush {k F : Type*} [Field k] [Field F] [Algebra k F]
    (hF : TauCeti.IsFunctionField k F)
    (R : Type*) [CommRing R] [IsDedekindDomain R] [Algebra k R] [Algebra R F]
    [IsScalarTower k R F] [IsFractionRing R F]
    (α : F ≃ₐ[k] F) (e : R ≃ₐ[k] R)
    (he : ∀ r : R, α (algebraMap R F r) = algebraMap R F (e r))
    (c : (TauCeti.Place.orderSystem hF).ClassGroup) :
    TauCeti.Divisor.classGroupHom R hF (classPush hF α c) =
      Additive.ofMul (ClassGroup.map e.toRingHom (algEquiv_ringHom_injective e)
        (Additive.toMul (TauCeti.Divisor.classGroupHom R hF c))) := by
  obtain ⟨D, rfl⟩ := (TauCeti.Place.orderSystem hF).divisorClass_surjective c
  rw [classPush_divisorClass, TauCeti.Divisor.classGroupHom_divisorClass,
    TauCeti.Divisor.classGroupHom_divisorClass, restrict_divPush α e he D,
    classGroupAddEquiv_divisorClass_pushforward e]

lemma relNorm_classGroupMap_eq {A S K L : Type*} [CommRing A] [IsDedekindDomain A]
    [CommRing S] [IsDedekindDomain S] [Field K] [Field L] [Algebra A S]
    [Algebra K L] [Algebra S L] [Module.Finite A S] [Module.IsTorsionFree A S]
    (e_S : S ≃ₐ[A] S) (_α_K : L ≃ₐ[K] L)
    (_hcompat : ∀ s : S, algebraMap S L (e_S s) = _α_K (algebraMap S L s))
    (c : ClassGroup S) :
    ClassGroup.relNorm A (ClassGroup.map e_S.toRingHom (algEquiv_ringHom_injective e_S) c) =
      ClassGroup.relNorm A c := by
  obtain ⟨I, rfl⟩ := ClassGroup.mk0_surjective c
  rw [ClassGroup.map_mk0, ClassGroup.relNorm_mk0, ClassGroup.relNorm_mk0]
  congr 1; apply Subtype.ext
  rw [Ideal.coe_relNorm0, Ideal.coe_relNorm0]
  dsimp only
  convert Ideal.relNorm_map_algEquiv e_S (I : Ideal S)
  exact congrArg (fun f : S →+* S => Ideal.map f (I : Ideal S)) (RingHom.ext fun _ => rfl)

lemma pointPushforward_divDegZeroMap {k F : Type*} [Field k] [Field F] [DecidableEq k] [Algebra k F]
    (W : WeierstrassCurve.Affine k) [W.IsElliptic] (hF : TauCeti.IsFunctionField k F)
    (α : F ≃ₐ[k] F) (φ : W.FunctionField →ₐ[k] F)
    (hcompat : α.toAlgHom.comp φ = φ)
    (D : ↥(TauCeti.Divisor.degreeClass hF).ker) :
    pointPushforward W hF φ (divDegZeroMap hF α D) = pointPushforward W hF φ D := by
  let _ : Algebra W.FunctionField F := φ.toRingHom.toAlgebra
  let _ : Algebra W.CoordinateRing F :=
    (φ.toRingHom.comp (algebraMap W.CoordinateRing W.FunctionField)).toAlgebra
  have : IsScalarTower W.CoordinateRing W.FunctionField F := IsScalarTower.of_algebraMap_eq' rfl
  let S := integralClosure W.CoordinateRing F
  let _ : Algebra k S :=
    ((algebraMap W.CoordinateRing S).comp (algebraMap k W.CoordinateRing)).toAlgebra
  have : IsScalarTower k W.FunctionField F :=
    IsScalarTower.of_algebraMap_eq fun x => (φ.commutes x).symm
  have : IsScalarTower k S F :=
    IsScalarTower.of_algebraMap_eq fun x => by
      change algebraMap k F x =
        algebraMap S F (algebraMap W.CoordinateRing S (algebraMap k W.CoordinateRing x))
      rw [← IsScalarTower.algebraMap_apply W.CoordinateRing S F]
      change algebraMap k F x =
        φ (algebraMap W.CoordinateRing W.FunctionField (algebraMap k W.CoordinateRing x))
      rw [← IsScalarTower.algebraMap_apply k W.CoordinateRing W.FunctionField, φ.commutes]
  have hprops := coordinateClosure_props W hF φ
  have : IsDedekindDomain ↥S := hprops.1
  have : Module.Finite W.CoordinateRing ↥S := hprops.2.1
  have : Module.IsTorsionFree W.CoordinateRing ↥S := hprops.2.2.1
  have : IsFractionRing ↥S F := hprops.2.2.2
  refine congrArg (WeierstrassCurve.Affine.Point.toClassEquiv (W := W)).symm
    (congrArg Additive.ofMul ?_)
  have hcompat_A : ∀ a : W.CoordinateRing,
      α (algebraMap W.CoordinateRing F a) = algebraMap W.CoordinateRing F a := fun a =>
    congrArg (fun f : W.FunctionField →ₐ[k] F => f _) hcompat
  have hmem_S_aut : ∀ (β : F ≃ₐ[k] F),
      (∀ a : W.CoordinateRing, β (algebraMap W.CoordinateRing F a) = algebraMap W.CoordinateRing F a) →
      ∀ s : S, β (s : F) ∈ S := fun β hβ ⟨s, p, hp, hpe⟩ => ⟨p, hp, by
    have hmap := congrArg β.toRingHom hpe
    rwa [map_zero, Polynomial.hom_eval₂,
      show β.toRingEquiv.toRingHom.comp (algebraMap W.CoordinateRing F) =
        algebraMap W.CoordinateRing F from RingHom.ext hβ] at hmap⟩
  let e_S : S ≃ₐ[W.CoordinateRing] S :=
    { toFun := fun s => ⟨α (s : F), hmem_S_aut α hcompat_A s⟩
      invFun := fun s => ⟨α.symm (s : F), hmem_S_aut α.symm (fun a => α.symm_apply_eq.mpr (hcompat_A a).symm) s⟩
      left_inv := fun s => Subtype.ext (α.symm_apply_apply s)
      right_inv := fun s => Subtype.ext (α.apply_symm_apply s)
      map_mul' := fun _ _ => Subtype.ext (map_mul α _ _)
      map_add' := fun _ _ => Subtype.ext (map_add α _ _)
      commutes' := fun a => Subtype.ext (hcompat_A a) }
  let e_Sk : S ≃ₐ[k] S := { e_S with commutes' := fun c => e_S.commutes (algebraMap k W.CoordinateRing c) }
  let α_K : F ≃ₐ[W.FunctionField] F := { α with commutes' := fun x => congrArg (fun f : W.FunctionField →ₐ[k] F => f x) hcompat }
  have hcg := classGroupHom_divPush hF S α e_Sk (fun _ => rfl) D.1
  change (ClassGroup.relNorm W.CoordinateRing) (Additive.toMul (TauCeti.Divisor.classGroupHom S hF (classPush hF α D.1))) = _
  rw [hcg]; exact relNorm_classGroupMap_eq e_S α_K (fun _ => rfl) _

end DivisorPushforward

section NegationAndInvolutions

/-- Negation involution `[-1]^*` on the function field `W.FunctionField` of an affine Weierstrass curve `W`. -/
noncomputable def negEquiv {k : Type*} [Field k] (W : WeierstrassCurve.Affine k) :
    W.FunctionField ≃ₐ[k] W.FunctionField :=
  AlgEquiv.ofAlgHom (TauCeti.Isogeny.negIsogeny W).fieldPullback
    (TauCeti.Isogeny.negIsogeny W).fieldPullback
    (by rw [← TauCeti.Isogeny.comp_fieldPullback, TauCeti.Isogeny.negIsogeny_comp_negIsogeny,
      TauCeti.Isogeny.id_fieldPullback])
    (by rw [← TauCeti.Isogeny.comp_fieldPullback, TauCeti.Isogeny.negIsogeny_comp_negIsogeny,
      TauCeti.Isogeny.id_fieldPullback])

private lemma map_conj_XYIdeal {k : Type*} [Field k] (W : WeierstrassCurve.Affine k)
    {x y : k} (h : W.Nonsingular x y) :
    Ideal.map ((WeierstrassCurve.Affine.CoordinateRing.conj W).restrictScalars k).toRingHom
        (WeierstrassCurve.Affine.CoordinateRing.XYIdeal W x (Polynomial.C y)) =
      WeierstrassCurve.Affine.CoordinateRing.XYIdeal W x (Polynomial.C (W.negY x y)) := by
  have hneg : W.Nonsingular x (W.negY x y) := (W.nonsingular_neg x y).mpr h
  let e := (WeierstrassCurve.Affine.CoordinateRing.conj W).restrictScalars k
  have : (WeierstrassCurve.Affine.CoordinateRing.XYIdeal W x (Polynomial.C y)).IsMaximal :=
    WeierstrassCurve.Affine.CoordinateRing.XYIdeal_isMaximal_of_equation h.left
  refine Ideal.IsMaximal.eq_of_le (Ideal.map_isMaximal_of_equiv e.toRingEquiv)
    (WeierstrassCurve.Affine.CoordinateRing.XYIdeal_isMaximal_of_equation hneg.left).ne_top
    (Ideal.map_le_iff_le_comap.mpr ?_)
  dsimp only [WeierstrassCurve.Affine.CoordinateRing.XYIdeal]
  rw [Ideal.span_le, Set.pair_subset_iff]
  constructor
  · rw [SetLike.mem_coe, Ideal.mem_comap]
    change WeierstrassCurve.Affine.CoordinateRing.conj W
        (WeierstrassCurve.Affine.CoordinateRing.XClass W x) ∈ _
    rw [WeierstrassCurve.Affine.CoordinateRing.XClass, WeierstrassCurve.Affine.CoordinateRing.mk,
      AdjoinRoot.mk_C, WeierstrassCurve.Affine.CoordinateRing.conj_mk_C]
    exact Ideal.subset_span (Set.mem_insert _ _)
  · rw [SetLike.mem_coe, Ideal.mem_comap]
    have hY_eq : WeierstrassCurve.Affine.CoordinateRing.conj W
        (WeierstrassCurve.Affine.CoordinateRing.YClass W (Polynomial.C y)) =
        WeierstrassCurve.Affine.CoordinateRing.mk W
          (W.negPolynomial - Polynomial.C (Polynomial.C y)) := by
      rw [WeierstrassCurve.Affine.CoordinateRing.YClass,
        WeierstrassCurve.Affine.CoordinateRing.mk, map_sub, AdjoinRoot.mk_X, AdjoinRoot.mk_C,
        map_sub, WeierstrassCurve.Affine.CoordinateRing.conj_mk_Y,
        WeierstrassCurve.Affine.CoordinateRing.conj_mk_C, ← map_sub]
    change WeierstrassCurve.Affine.CoordinateRing.conj W
        (WeierstrassCurve.Affine.CoordinateRing.YClass W (Polynomial.C y)) ∈ _
    rw [hY_eq]
    change _ ∈ WeierstrassCurve.Affine.CoordinateRing.XYIdeal W x (Polynomial.C (W.negY x y))
    rw [WeierstrassCurve.Affine.CoordinateRing.mk_mem_XYIdeal_iff hneg.left]
    simp only [WeierstrassCurve.Affine.negPolynomial, WeierstrassCurve.Affine.negY,
      Polynomial.eval_sub, Polynomial.eval_neg, Polynomial.eval_add, Polynomial.eval_mul,
      Polynomial.eval_X, Polynomial.eval_C]
    ring

private lemma divDegZeroMap_negEquiv {k : Type*} [Field k] [DecidableEq k]
    (W : WeierstrassCurve.Affine k) [W.IsElliptic] (P : W.Point) :
    divDegZeroMap W.isFunctionField (negEquiv W) (W.pointEquivDegreeZeroDivisorClass P) =
      -W.pointEquivDegreeZeroDivisorClass P := by
  rw [← map_neg]
  refine Subtype.ext (sub_eq_zero.mp ?_)
  refine TauCeti.Divisor.eq_zero_of_classGroupHom_eq_zero_of_degreeClass_eq_zero
    W.CoordinateRing W.isFunctionField W.setOf_exists_notMem_integers_eq_singleton_infinity
    (TauCeti.Place.degree_infinity (W := W)) ?_ ?_
  · rw [map_sub, AddMonoidHom.mem_ker.mp (divDegZeroMap W.isFunctionField (negEquiv W) (W.pointEquivDegreeZeroDivisorClass P)).2,
      AddMonoidHom.mem_ker.mp (W.pointEquivDegreeZeroDivisorClass (-P)).2, sub_zero]
  · rw [map_sub, sub_eq_zero]
    let e_conj : W.CoordinateRing ≃ₐ[k] W.CoordinateRing := (WeierstrassCurve.Affine.CoordinateRing.conj W).restrictScalars k
    have he : ∀ r : W.CoordinateRing, negEquiv W (algebraMap W.CoordinateRing W.FunctionField r) =
          algebraMap W.CoordinateRing W.FunctionField (e_conj r) := fun r => by
      change (TauCeti.Isogeny.negIsogeny W).fieldPullback (algebraMap _ _ r) = _
      rw [TauCeti.Isogeny.fieldPullback_algebraMap, TauCeti.Isogeny.negIsogeny_pullback, TauCeti.Isogeny.negPullback_apply]; rfl
    change TauCeti.Divisor.classGroupHom W.CoordinateRing W.isFunctionField (classPush W.isFunctionField (negEquiv W) (W.pointEquivDegreeZeroDivisorClass P).1) =
      TauCeti.Divisor.classGroupHom W.CoordinateRing W.isFunctionField (W.pointEquivDegreeZeroDivisorClass (-P)).1
    rw [classGroupHom_divPush W.isFunctionField W.CoordinateRing (negEquiv W) e_conj he]
    have hcg_pt : ∀ Q : W.Point, TauCeti.Divisor.classGroupHom W.CoordinateRing W.isFunctionField (W.pointEquivDegreeZeroDivisorClass Q).1 =
        WeierstrassCurve.Affine.Point.toClass Q := fun Q => by
      cases Q with
      | zero => rw [← WeierstrassCurve.Affine.Point.zero_def, map_zero, ZeroMemClass.coe_zero, map_zero, map_zero]
      | some x y hq =>
        have hinf : ∃ r : W.CoordinateRing, algebraMap W.CoordinateRing W.FunctionField r ∉ (TauCeti.Place.infinity W).integers :=
          (Set.ext_iff.mp W.setOf_exists_notMem_integers_eq_singleton_infinity _).mpr rfl
        simp only [W.val_pointEquivDegreeZeroDivisorClass_some hq, map_sub]
        rw [TauCeti.Divisor.classGroupHom_divisorClass_ofPoint_ofPrime,
          TauCeti.Divisor.classGroupHom_divisorClass_ofPoint_of_exists_notMem_integers _ hinf, sub_zero,
          WeierstrassCurve.Affine.Point.toClass_some hq]
        exact congrArg Additive.ofMul (W.classGroupMk_pointPlace hq)
    rw [hcg_pt P, hcg_pt (-P)]
    cases P with
    | zero =>
      change Additive.ofMul (ClassGroup.map e_conj.toRingHom (algEquiv_ringHom_injective e_conj)
          (Additive.toMul (WeierstrassCurve.Affine.Point.toClass (0 : W.Point)))) = _
      rw [← WeierstrassCurve.Affine.Point.zero_def, map_zero, toMul_zero, map_one, neg_zero]; rfl
    | some x y h =>
      rw [WeierstrassCurve.Affine.Point.neg_some h, WeierstrassCurve.Affine.Point.toClass_some_eq_ofMul_mk0 h,
        WeierstrassCurve.Affine.Point.toClass_some_eq_ofMul_mk0 ((W.nonsingular_neg x y).mpr h), toMul_ofMul, ClassGroup.map_mk0]
      exact congrArg Additive.ofMul (congrArg ClassGroup.mk0 (Subtype.ext (map_conj_XYIdeal W h)))

private lemma conorm_divPush_right {k F₀ F : Type*} [Field k] [Field F₀] [Field F]
    [Algebra k F₀] [Algebra k F]
    (α₀ : F₀ ≃ₐ[k] F₀)
    (inst₁ inst₂ : Algebra F₀ F)
    (hcompat : ∀ x : F₀, @algebraMap F₀ F _ _ inst₂ x = @algebraMap F₀ F _ _ inst₁ (α₀ x))
    (hsca₁ : @IsScalarTower k F₀ F _ inst₁.toSMul _)
    (hsca₂ : @IsScalarTower k F₀ F _ inst₂.toSMul _)
    (hint₁ : @Algebra.IsIntegral F₀ F _ _ inst₁)
    (hint₂ : @Algebra.IsIntegral F₀ F _ _ inst₂)
    (hfin₁ : ∀ P : TauCeti.Place k F₀,
      Finite { P' : TauCeti.Place k F //
        @TauCeti.Place.restrict k k F₀ F _ _ _ _ _ _ _ inst₁ _ _ hsca₁ P' hint₁ = P })
    (hfin₂ : ∀ P : TauCeti.Place k F₀,
      Finite { P' : TauCeti.Place k F //
        @TauCeti.Place.restrict k k F₀ F _ _ _ _ _ _ _ inst₂ _ _ hsca₂ P' hint₂ = P })
    (D : TauCeti.Divisor k F₀) :
    (@TauCeti.Divisor.conorm k k F₀ F _ _ _ _ _ _ _ inst₁ _ _ hsca₁ hint₁ hfin₁
        (divPush α₀ D)) =
      @TauCeti.Divisor.conorm k k F₀ F _ _ _ _ _ _ _ inst₂ _ _ hsca₂ hint₂ hfin₂ D := by
  refine TauCeti.AlgebraicGeometry.WeilDivisor.ext fun Q => ?_
  rw [@TauCeti.Divisor.coeff_conorm k k F₀ F _ _ _ _ _ _ _ inst₁ _ _ hsca₁ hint₁ hfin₁
      (divPush α₀ D) Q,
    @TauCeti.Divisor.coeff_conorm k k F₀ F _ _ _ _ _ _ _ inst₂ _ _ hsca₂ hint₂ hfin₂ D Q,
    coeff_divPush]
  have hcomap : Valuation.comap (@algebraMap F₀ F _ _ inst₂) Q.valuation =
      Valuation.comap α₀.toRingHom (Valuation.comap (@algebraMap F₀ F _ _ inst₁) Q.valuation) :=
    Valuation.ext fun x => by
      change Q.valuation (@algebraMap F₀ F _ _ inst₂ x) =
        Q.valuation (@algebraMap F₀ F _ _ inst₁ (α₀ x))
      rw [hcompat x]
  have hrest :
      TauCeti.Place.map α₀.symm
          (@TauCeti.Place.restrict k k F₀ F _ _ _ _ _ _ _ inst₁ _ _ hsca₁ Q hint₁) =
        @TauCeti.Place.restrict k k F₀ F _ _ _ _ _ _ _ inst₂ _ _ hsca₂ Q hint₂ := by
    rw [eq_comm,
      @TauCeti.Place.restrict_eq_iff_isEquiv_comap k k F₀ F _ _ _ _ _ _ _ inst₂ _ _ hsca₂ Q hint₂,
      hcomap]
    have heqv := Valuation.IsEquiv.comap α₀.toRingHom <|
      (@TauCeti.Place.restrict_eq_iff_isEquiv_comap k k F₀ F _ _ _ _ _ _ _ inst₁ _ _ hsca₁ Q hint₁
        (@TauCeti.Place.restrict k k F₀ F _ _ _ _ _ _ _ inst₁ _ _ hsca₁ Q hint₁)).mp rfl
    rwa [show Valuation.comap α₀.toRingHom
          (@TauCeti.Place.restrict k k F₀ F _ _ _ _ _ _ _ inst₁ _ _ hsca₁ Q hint₁).valuation =
        (TauCeti.Place.map α₀.symm
          (@TauCeti.Place.restrict k k F₀ F _ _ _ _ _ _ _ inst₁ _ _ hsca₁ Q hint₁)).valuation from
      Valuation.ext fun x => by rw [Valuation.comap_apply, TauCeti.Place.valuation_map, AlgEquiv.symm_symm]; rfl] at heqv
  have hram :
      @TauCeti.Place.ramificationIdx k F₀ F _ _ _ _ inst₁ Q =
        @TauCeti.Place.ramificationIdx k F₀ F _ _ _ _ inst₂ Q := by
    rw [@TauCeti.Place.ramificationIdx_def k F₀ F _ _ _ _ inst₁,
      @TauCeti.Place.ramificationIdx_def k F₀ F _ _ _ _ inst₂, hcomap]
    exact (Valuation.ordIndex_comap_of_surjective _ (fun y => α₀.surjective y)).symm
  rw [hrest, hram]

theorem pointPullback_comp_negIsogeny {k F : Type*} [Field k] [Field F] [DecidableEq k] [Algebra k F]
    (W : WeierstrassCurve.Affine k) [W.IsElliptic] (hF : TauCeti.IsFunctionField k F)
    (φ : W.FunctionField →ₐ[k] F) (P : W.Point) :
    pointPullback W hF (φ.comp (TauCeti.Isogeny.negIsogeny W).fieldPullback) P =
      -pointPullback W hF φ P := by
  have _ : let _ := φ.toRingHom.toAlgebra; FiniteDimensional W.FunctionField F :=
    finiteDimensional_of_algHom_functionField W hF φ
  have _ : let _ := (φ.comp (negEquiv W).toAlgHom).toRingHom.toAlgebra;
      FiniteDimensional W.FunctionField F :=
    finiteDimensional_of_algHom_functionField W hF (φ.comp (negEquiv W).toAlgHom)
  change pointPullback W hF (φ.comp (negEquiv W).toAlgHom) P = _
  rw [← map_neg]; refine Subtype.ext ?_
  have h1 := divDegZeroMap_negEquiv W P
  dsimp only [pointPullback, AddMonoidHom.coe_mk, ZeroHom.coe_mk, AddMonoidHom.comp_apply,
    AddEquiv.coe_toAddMonoidHom]
  obtain ⟨D, hD⟩ := (TauCeti.Place.orderSystem W.isFunctionField).divisorClass_surjective
    (W.pointEquivDegreeZeroDivisorClass P : (TauCeti.Place.orderSystem W.isFunctionField).ClassGroup)
  have hDneg : (W.pointEquivDegreeZeroDivisorClass (-P) :
      (TauCeti.Place.orderSystem W.isFunctionField).ClassGroup) =
      (TauCeti.Place.orderSystem W.isFunctionField).divisorClass (divPush (negEquiv W) D) := by
    have heq := congrArg Subtype.val h1
    rw [AddSubgroup.coe_neg] at heq
    rw [map_neg, AddSubgroup.coe_neg, ← heq]
    dsimp only [divDegZeroMap, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
    rw [← hD, classPush_divisorClass]
  rw [hDneg, TauCeti.Divisor.conormClassGroup_divisorClass, ← hD,
    TauCeti.Divisor.conormClassGroup_divisorClass]
  exact (congrArg (TauCeti.Place.orderSystem hF).divisorClass
    (conorm_divPush_right (negEquiv W) φ.toRingHom.toAlgebra
      (φ.comp (negEquiv W).toAlgHom).toRingHom.toAlgebra
      (fun _ => rfl) _ _ _ _ _ _ D)).symm

theorem rsPair_involution {K : Type*} [Field K] (h2 : (2 : K) ≠ 0) (h3 : (3 : K) ≠ 0)
    (d : K) (hd : d ≠ 0)
    [Fact (Irreducible (twistCurvePoly K (rubinSilverbergCurve.g.map (Int.castRingHom K)) d))]
    (i j : Fin 3) (hij : i ≠ j) :
    let gK := rubinSilverbergCurve.g.map (Int.castRingHom K)
    let F := HyperellipticField K gK d
    ∃ α : F ≃ₐ[K] F,
      α.toAlgHom.comp (rsPullback K h2 h3 d hd i) = rsPullback K h2 h3 d hd i ∧
      α.toAlgHom.comp (rsPullback K h2 h3 d hd j) =
        (rsPullback K h2 h3 d hd j).comp
          (TauCeti.Isogeny.negIsogeny (cmCurve.twistCurve d).toAffine).fieldPullback := by
  intro gK F
  let τ : F ≃ₐ[K] F := rsTau K gK d (tauRatFunc_rsG K)
  let σ : F ≃ₐ[K] F := rsSigma K gK d (sigmaRatFunc_rsG K)
  let ι : F ≃ₐ[K] F := (HyperellipticField.hyperellipticInv K gK d).restrictScalars K
  have hτ := rsTau_comp_rsPullback K h2 h3 d hd
  have hσ := rsSigma_comp_rsPullback K h2 h3 d hd
  have hι := rsPullback_comp_hyperellipticInv K h2 h3 d hd
  have hneg2 : (TauCeti.Isogeny.negIsogeny (cmCurve.twistCurve d).toAffine).fieldPullback.comp
      (TauCeti.Isogeny.negIsogeny (cmCurve.twistCurve d).toAffine).fieldPullback =
      AlgHom.id K _ := by
    rw [← TauCeti.Isogeny.comp_fieldPullback, TauCeti.Isogeny.negIsogeny_comp_negIsogeny,
      TauCeti.Isogeny.id_fieldPullback]
  have htrans_flip : ∀ (e : F ≃ₐ[K] F) (a b : Fin 3),
      e.toAlgHom.comp (rsPullback K h2 h3 d hd a) =
        (rsPullback K h2 h3 d hd a).comp
          (TauCeti.Isogeny.negIsogeny (cmCurve.twistCurve d).toAffine).fieldPullback →
      e.toAlgHom.comp (rsPullback K h2 h3 d hd b) = rsPullback K h2 h3 d hd b →
      (e.trans ι).toAlgHom.comp (rsPullback K h2 h3 d hd a) = rsPullback K h2 h3 d hd a ∧
      (e.trans ι).toAlgHom.comp (rsPullback K h2 h3 d hd b) =
        (rsPullback K h2 h3 d hd b).comp
          (TauCeti.Isogeny.negIsogeny (cmCurve.twistCurve d).toAffine).fieldPullback := by
    intro e a b ha hb
    have hc : (e.trans ι).toAlgHom = ι.toAlgHom.comp e.toAlgHom := AlgHom.ext fun _ => rfl
    have hι_eq : ι.toAlgHom = (HyperellipticField.hyperellipticInv K gK d).toAlgHom.restrictScalars K := rfl
    exact ⟨by rw [hc, AlgHom.comp_assoc, ha, ← AlgHom.comp_assoc, hι_eq, hι a, AlgHom.comp_assoc,
        hneg2, AlgHom.comp_id],
      by rw [hc, AlgHom.comp_assoc, hb, hι_eq]; exact hι b⟩
  fin_cases i <;> fin_cases j <;> dsimp
  · exact absurd rfl hij
  · exact ⟨σ, hσ.1, hσ.2.1⟩
  · exact ⟨τ, hτ.1, hτ.2.2⟩
  · exact ⟨σ.trans ι, htrans_flip σ 1 0 hσ.2.1 hσ.1⟩
  · exact absurd rfl hij
  · exact ⟨τ, hτ.2.1, hτ.2.2⟩
  · exact ⟨τ.trans ι, htrans_flip τ 2 0 hτ.2.2 hτ.1⟩
  · exact ⟨τ.trans ι, htrans_flip τ 2 1 hτ.2.2 hτ.2.1⟩
  · exact absurd rfl hij

end NegationAndInvolutions

section NonsquareFactors

theorem not_isSquare_hyperelliptic_div_sq {K : Type*} [Field K]
    (h2 : (2 : K) ≠ 0) {gK p q : K[X]} {c d : K}
    (hc : c ≠ 0) (hd : d ≠ 0)
    (hg : Squarefree gK) (hdeg_g : 0 < gK.natDegree)
    (hp : Squarefree p) (hdeg_p : 0 < p.natDegree)
    (hq : Squarefree q) (hdeg_q : 0 < q.natDegree)
    (hfac : gK = p * q)
    {s : RatFunc K} (hs : s ≠ 0)
    [Fact (Irreducible (twistCurvePoly K gK d))] :
    ¬ IsSquare (algebraMap (RatFunc K) (HyperellipticField K gK d)
      (RatFunc.C c * algebraMap K[X] (RatFunc K) p / s ^ 2)) := by
  rw [isSquare_algebraMap_hyperellipticField_iff h2 hg hdeg_g hd]
  rintro (⟨u, hu⟩ | ⟨u, hu⟩)
  · apply not_isSquare_const_mul_squarefree_ratFunc hc hp hdeg_p
    refine ⟨u * s, ?_⟩
    rw [(div_eq_iff (pow_ne_zero 2 hs)).mp hu]; ring
  · apply not_isSquare_const_mul_squarefree_ratFunc (mul_ne_zero hc hd) hq hdeg_q
    have hp0 : algebraMap K[X] (RatFunc K) p ≠ 0 := RatFunc.algebraMap_ne_zero hp.ne_zero
    refine ⟨u * s / algebraMap K[X] (RatFunc K) p, ?_⟩
    rw [hfac, map_mul] at hu
    have hmul := congrArg (fun z : RatFunc K => z * s ^ 2 / (algebraMap K[X] (RatFunc K) p) ^ 2) hu
    rw [show RatFunc.C (c * d) = RatFunc.C c * algebraMap K (RatFunc K) d by
      rw [← RatFunc.algebraMap_eq_C, map_mul]]
    have hLHS : ((RatFunc.C c * algebraMap K[X] (RatFunc K) p / s ^ 2) *
        (algebraMap K (RatFunc K) d * (algebraMap K[X] (RatFunc K) p * algebraMap K[X] (RatFunc K) q))) *
        s ^ 2 / (algebraMap K[X] (RatFunc K) p) ^ 2 =
        RatFunc.C c * algebraMap K (RatFunc K) d * algebraMap K[X] (RatFunc K) q := by
      field_simp [hs, hp0]
    have hRHS : u * u * s ^ 2 / (algebraMap K[X] (RatFunc K) p) ^ 2 =
        (u * s / algebraMap K[X] (RatFunc K) p) * (u * s / algebraMap K[X] (RatFunc K) p) := by
      field_simp [hp0]
    rwa [hLHS, hRHS] at hmul

end NonsquareFactors

section Lemma84KerAndSurj

section RSFactorNonsquare

variable {K : Type*} [Field K]

lemma natDegree_rsA0_map : (rsA0.map (Int.castRingHom K)).natDegree = 4 := by
  have hle : (rsA0.map (Int.castRingHom K)).natDegree ≤ 4 := by
    unfold rsA0
    simp only [Polynomial.map_add, Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_pow,
      Polynomial.map_X, Polynomial.map_ofNat, Polynomial.map_one]
    exact (Polynomial.natDegree_add_le _ _).trans (max_le
      ((Polynomial.natDegree_sub_le _ _).trans (max_le (Polynomial.natDegree_X_pow_le _)
        (Polynomial.natDegree_mul_le.trans (by
          rw [← Polynomial.C_ofNat (n := 6), Polynomial.natDegree_C, zero_add]
          exact (Polynomial.natDegree_X_pow_le 2).trans (by decide)))))
      (by simp))
  refine Polynomial.natDegree_eq_of_le_of_coeff_ne_zero hle ?_
  unfold rsA0; simp [Polynomial.coeff_X_pow, Polynomial.coeff_one]

lemma natDegree_rsA1_map : (rsA1.map (Int.castRingHom K)).natDegree = 4 := by
  have hle : (rsA1.map (Int.castRingHom K)).natDegree ≤ 4 := by
    unfold rsA1; simp only [Polynomial.map_add, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_one]
    exact (Polynomial.natDegree_add_le _ _).trans (max_le (Polynomial.natDegree_X_pow_le _) (by simp))
  refine Polynomial.natDegree_eq_of_le_of_coeff_ne_zero hle ?_
  unfold rsA1; simp [Polynomial.coeff_X_pow, Polynomial.coeff_one]

lemma natDegree_rsAm1_map : (rsAm1.map (Int.castRingHom K)).natDegree = 4 := by
  have hle : (rsAm1.map (Int.castRingHom K)).natDegree ≤ 4 := by
    unfold rsAm1
    simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow,
      Polynomial.map_X, Polynomial.map_ofNat, Polynomial.map_one]
    exact (Polynomial.natDegree_add_le _ _).trans (max_le
      ((Polynomial.natDegree_add_le _ _).trans (max_le (Polynomial.natDegree_X_pow_le _)
        (Polynomial.natDegree_mul_le.trans (by
          rw [← Polynomial.C_ofNat (n := 6), Polynomial.natDegree_C, zero_add]
          exact (Polynomial.natDegree_X_pow_le 2).trans (by decide)))))
      (by simp))
  refine Polynomial.natDegree_eq_of_le_of_coeff_ne_zero hle ?_
  unfold rsAm1; simp [Polynomial.coeff_X_pow, Polynomial.coeff_one]

private lemma squarefree_C_mul_poly {c : K} (hc : c ≠ 0) {q : K[X]}
    (hq : Squarefree q) : Squarefree (Polynomial.C c * q) := by
  rintro x ⟨y, hy⟩
  apply hq x
  refine ⟨Polynomial.C c⁻¹ * y, ?_⟩
  have h1 := congrArg (Polynomial.C c⁻¹ * ·) hy
  simp only [← mul_assoc, ← Polynomial.C_mul, inv_mul_cancel₀ hc, Polynomial.C_1, one_mul] at h1
  exact h1.trans (by ring)

theorem not_isSquare_rsFactor_div_sq
    (h2 : (2 : K) ≠ 0) (h3 : (3 : K) ≠ 0) {c d : K} (hc : c ≠ 0) (hd : d ≠ 0)
    [Fact (Irreducible (twistCurvePoly K (rubinSilverbergCurve.g.map (Int.castRingHom K)) d))]
    (p : K[X])
    (hp : p = rsA0.map (Int.castRingHom K) ∨ p = rsA1.map (Int.castRingHom K) ∨
      p = rsAm1.map (Int.castRingHom K) ∨
      p = rsA0.map (Int.castRingHom K) * rsA1.map (Int.castRingHom K) ∨
      p = rsA1.map (Int.castRingHom K) * rsAm1.map (Int.castRingHom K) ∨
      p = rsA0.map (Int.castRingHom K) * rsAm1.map (Int.castRingHom K))
    {s : RatFunc K} (hs : s ≠ 0) :
    ¬ IsSquare (algebraMap (RatFunc K)
      (HyperellipticField K (rubinSilverbergCurve.g.map (Int.castRingHom K)) d)
      (RatFunc.C c * algebraMap K[X] (RatFunc K) p / s ^ 2)) := by
  let A0 := rsA0.map (Int.castRingHom K)
  let A1 := rsA1.map (Int.castRingHom K)
  let Am1 := rsAm1.map (Int.castRingHom K)
  let gK := rubinSilverbergCurve.g.map (Int.castRingHom K)
  have h6 : (6 : K) ≠ 0 := not_zero_of_two_three h2 h3
  have hg : Squarefree gK := squarefree_rubinSilverbergG_map h2 h3
  have hdeg_g : 0 < gK.natDegree := by change 0 < (rubinSilverbergCurve.g.map (Int.castRingHom K)).natDegree; rw [rubinSilverbergCurve_g, rubinSilverbergG_map_natDegree h2 h3]; omega
  have hg_fac : gK = Polynomial.C (6 : K) * (A0 * A1 * Am1) := by
    change rubinSilverbergCurve.g.map (Int.castRingHom K) = _
    rw [rubinSilverbergCurve_g, show rubinSilverbergG = 6 * rsA0 * rsA1 * rsAm1 from rfl]
    simp only [Polynomial.map_mul, Polynomial.map_ofNat, A0, A1, Am1, Polynomial.C_ofNat]; ring
  have hsep0 := separable_rsA0 h2; have hsep1 := separable_rsA1 h2; have hsepm1 := separable_rsAm1 h2
  have hdeg0 : 0 < A0.natDegree := by rw [natDegree_rsA0_map]; omega
  have hdeg1 : 0 < A1.natDegree := by rw [natDegree_rsA1_map]; omega
  have hdegm1 : 0 < Am1.natDegree := by rw [natDegree_rsAm1_map]; omega
  have hsqf01 := (separable_mul_of_isCoprime hsep0 hsep1 (isCoprime_rsA0_rsA1 h2 h3)).squarefree
  have hsqf1m1 := (separable_mul_of_isCoprime hsep1 hsepm1 (isCoprime_rsA1_rsAm1 h2 h3)).squarefree
  have hsqf0m1 := (separable_mul_of_isCoprime hsep0 hsepm1 (isCoprime_rsA0_rsAm1 h2 h3)).squarefree
  have hdeg01 : 0 < (A0 * A1).natDegree := by rw [Polynomial.natDegree_mul hsep0.ne_zero hsep1.ne_zero]; exact Nat.add_pos_left hdeg0 _
  have hdeg1m1 : 0 < (A1 * Am1).natDegree := by rw [Polynomial.natDegree_mul hsep1.ne_zero hsepm1.ne_zero]; exact Nat.add_pos_left hdeg1 _
  have hdeg0m1 : 0 < (A0 * Am1).natDegree := by rw [Polynomial.natDegree_mul hsep0.ne_zero hsepm1.ne_zero]; exact Nat.add_pos_left hdeg0 _
  have hstep : ∀ (p₁ p₂ : K[X]), Squarefree p₁ → 0 < p₁.natDegree →
      Squarefree p₂ → 0 < p₂.natDegree → gK = p₁ * (Polynomial.C (6 : K) * p₂) →
      ¬ IsSquare (algebraMap (RatFunc K) (HyperellipticField K gK d)
        (RatFunc.C c * algebraMap K[X] (RatFunc K) p₁ / s ^ 2)) := fun p₁ p₂ hp₁ hd₁ hp₂ hd₂ hfac =>
    not_isSquare_hyperelliptic_div_sq h2 hc hd hg hdeg_g hp₁ hd₁ (squarefree_C_mul_poly h6 hp₂)
      (by rwa [Polynomial.natDegree_C_mul h6]) hfac hs
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl
  · exact hstep A0 (A1 * Am1) hsep0.squarefree hdeg0 hsqf1m1 hdeg1m1 (by rw [hg_fac]; ring)
  · exact hstep A1 (A0 * Am1) hsep1.squarefree hdeg1 hsqf0m1 hdeg0m1 (by rw [hg_fac]; ring)
  · exact hstep Am1 (A0 * A1) hsepm1.squarefree hdegm1 hsqf01 hdeg01 (by rw [hg_fac]; ring)
  · exact hstep (A0 * A1) Am1 hsqf01 hdeg01 hsepm1.squarefree hdegm1 (by rw [hg_fac]; ring)
  · exact hstep (A1 * Am1) A0 hsqf1m1 hdeg1m1 hsep0.squarefree hdeg0 (by rw [hg_fac]; ring)
  · exact hstep (A0 * Am1) A1 hsqf0m1 hdeg0m1 hsep1.squarefree hdeg1 (by rw [hg_fac]; ring)

end RSFactorNonsquare

private lemma rsMorphism_xRat_sub_formulas (K : Type*) [Field K] (h2 : (2 : K) ≠ 0)
    (h3 : (3 : K) ≠ 0) :
    let A0 := algebraMap K[X] (RatFunc K) (rsA0.map (Int.castRingHom K))
    let A1 := algebraMap K[X] (RatFunc K) (rsA1.map (Int.castRingHom K))
    let Am1 := algebraMap K[X] (RatFunc K) (rsAm1.map (Int.castRingHom K))
    let s0 : RatFunc K := (RatFunc.X : RatFunc K) ^ 2 + 1
    let s1 : RatFunc K := (RatFunc.X : RatFunc K) ^ 2 - 1
    let s2 : RatFunc K := (RatFunc.X : RatFunc K)
    ((rsMorphism 0).xRat K - RatFunc.C 0 = RatFunc.C (-(3 : K)⁻¹) * A0 / s0 ^ 2) ∧
    ((rsMorphism 0).xRat K - RatFunc.C 1 = RatFunc.C (-(4 : K) / 3) * A1 / s0 ^ 2) ∧
    ((rsMorphism 0).xRat K - RatFunc.C (-1) = RatFunc.C ((2 : K) / 3) * Am1 / s0 ^ 2) ∧
    ((rsMorphism 1).xRat K - RatFunc.C 0 = RatFunc.C (-(3 : K)⁻¹) * Am1 / s1 ^ 2) ∧
    ((rsMorphism 1).xRat K - RatFunc.C 1 = RatFunc.C (-(4 : K) / 3) * A1 / s1 ^ 2) ∧
    ((rsMorphism 1).xRat K - RatFunc.C (-1) = RatFunc.C ((2 : K) / 3) * A0 / s1 ^ 2) ∧
    ((rsMorphism 2).xRat K - RatFunc.C 0 = RatFunc.C ((6 : K)⁻¹) * A1 / s2 ^ 2) ∧
    ((rsMorphism 2).xRat K - RatFunc.C 1 = RatFunc.C ((6 : K)⁻¹) * A0 / s2 ^ 2) ∧
    ((rsMorphism 2).xRat K - RatFunc.C (-1) = RatFunc.C ((6 : K)⁻¹) * Am1 / s2 ^ 2) := by
  have h2R : (2 : RatFunc K) ≠ 0 := by
    rw [← map_ofNat (algebraMap K (RatFunc K)) 2]; exact (_root_.map_ne_zero _).mpr h2
  have h3R : (3 : RatFunc K) ≠ 0 := by
    rw [← map_ofNat (algebraMap K (RatFunc K)) 3]; exact (_root_.map_ne_zero _).mpr h3
  have h6R : (6 : RatFunc K) ≠ 0 := by rw [show (6 : RatFunc K) = 2 * 3 by norm_num]; exact mul_ne_zero h2R h3R
  have hs0 := ratFunc_X_sq_add_one_ne_zero K
  have hs1 := ratFunc_X_sq_sub_one_ne_zero K
  have hs2 : (RatFunc.X : RatFunc K) ≠ 0 := RatFunc.X_ne_zero
  simp only [OddMorphismData.xRat, OddMorphismData.xNumK, OddMorphismData.xDenK,
    rsMorphism, rsMorphism₁, rsMorphism₂, rsMorphism₃, rsA0, rsA1, rsAm1,
    Polynomial.map_neg, Polynomial.map_add, Polynomial.map_sub, Polynomial.map_mul,
    Polynomial.map_pow, Polynomial.map_X, Polynomial.map_ofNat, Polynomial.map_one,
    map_neg, map_add, map_sub, map_mul, map_pow, map_ofNat, map_one, map_zero,
    RatFunc.algebraMap_X, ← RatFunc.algebraMap_eq_C, map_div₀, map_inv₀]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    (field_simp [hs0, hs1, hs2, h2R, h3R, h6R]; ring)

private lemma cmCurve_twist_two_smul_surjective {k : Type*} [Field k] [IsAlgClosed k]
    (h2 : (2 : k) ≠ 0) {d : k} (hd : d ≠ 0)
    (P : (cmCurve.twistCurve d).toAffine.Point) :
    ∃ Q : (cmCurve.twistCurve d).toAffine.Point, (2 : ℕ) • Q = P := by
  cases P with
  | zero => exact ⟨0, smul_zero 2⟩
  | some x y h =>
    have : (cmCurve.twistCurve d).IsElliptic := cmCurve_twist_isElliptic h2 hd
    rw [two_descent_cmCurve h2 hd h]
    obtain ⟨r₁, hr₁⟩ := IsAlgClosed.exists_pow_nat_eq x two_pos
    obtain ⟨r₂, hr₂⟩ := IsAlgClosed.exists_pow_nat_eq (x - d) two_pos
    obtain ⟨r₃, hr₃⟩ := IsAlgClosed.exists_pow_nat_eq (x + d) two_pos
    exact ⟨⟨r₁, by rw [← sq, hr₁]⟩, ⟨r₂, by rw [← sq, hr₂]⟩, ⟨r₃, by rw [← sq, hr₃]⟩⟩

lemma zmod2_cases (a : ZMod 2) : a = 0 ∨ a = 1 := by
  fin_cases a
  · exact Or.inl rfl
  · exact Or.inr rfl

lemma zmod2_prod_two_nsmul (a : ZMod 2 × ZMod 2) : (2 : ℕ) • a = 0 := by
  rcases a with ⟨a1, a2⟩
  ext <;> simp [nsmul_eq_mul, (by decide : (2 : ZMod 2) = 0)]

lemma fin3_cases (i : Fin 3) : i = 0 ∨ i = 1 ∨ i = 2 := by fin_cases i <;> simp

/-- Group homomorphism `ZMod 2 →+ W.Point` sending `1 ↦ T` for a `2`-torsion point `T`. -/
noncomputable def zmod2PointHom {k : Type*} [Field k] {W : WeierstrassCurve.Affine k}
    (T : W.Point) (hT : T + T = 0) : ZMod 2 →+ W.Point where
  toFun a := if a = 0 then 0 else T
  map_zero' := by simp
  map_add' x y := by
    rcases zmod2_cases x with rfl | rfl <;> rcases zmod2_cases y with rfl | rfl <;>
      simp [one_ne_zero, hT, (by decide : (1 : ZMod 2) + 1 = 0)]

lemma zmod2PointHom_one {k : Type*} [Field k] {W : WeierstrassCurve.Affine k}
    (T : W.Point) (hT : T + T = 0) :
    zmod2PointHom T hT 1 = T := by
  dsimp [zmod2PointHom]

/-- Explicit parameterization `ZMod 2 × ZMod 2 →+ (cmCurve.twistCurve (1 : k)).toAffine.Point`
whose image is the `2`-torsion subgroup `E(k)[2]`, ordered for `i : Fin 3` so that the diagonal
`a ↦ (rsKerPoint h2 i a, rsKerPoint h2 j a)` maps onto `ker (goodPrimeUSum hp₁ hp₂)`. -/
noncomputable def rsKerPoint {k : Type*} [Field k] (h2 : (2 : k) ≠ 0)
    (i : Fin 3) : ZMod 2 × ZMod 2 →+ (cmCurve.twistCurve (1 : k)).toAffine.Point :=
  haveI : (cmCurve.twistCurve (1 : k)).IsElliptic := cmCurve_twist_isElliptic h2 one_ne_zero
  let T₀ := WeierstrassCurve.Affine.Point.some (0 : k) 0 (cmCurve_twist_nonsingular_T₀ h2 one_ne_zero)
  let T₁ := WeierstrassCurve.Affine.Point.some (1 : k) 0 (cmCurve_twist_nonsingular_T₁ h2 one_ne_zero)
  let T₂ := WeierstrassCurve.Affine.Point.some (-1 : k) 0 (cmCurve_twist_nonsingular_T₂ h2 one_ne_zero)
  have hT0 : T₀ + T₀ = 0 := by rw [← two_nsmul]; exact (cmCurve_twist_twoTorsion_iff h2 one_ne_zero T₀).mpr (Or.inr (Or.inl rfl))
  have hT1 : T₁ + T₁ = 0 := by rw [← two_nsmul]; exact (cmCurve_twist_twoTorsion_iff h2 one_ne_zero T₁).mpr (Or.inr (Or.inr (Or.inl rfl)))
  have hT2 : T₂ + T₂ = 0 := by rw [← two_nsmul]; exact (cmCurve_twist_twoTorsion_iff h2 one_ne_zero T₂).mpr (Or.inr (Or.inr (Or.inr rfl)))
  match i with
  | 0 => (zmod2PointHom T₀ hT0).coprod (zmod2PointHom T₁ hT1)
  | 1 => (zmod2PointHom T₂ hT2).coprod (zmod2PointHom T₁ hT1)
  | 2 => (zmod2PointHom T₁ hT1).coprod (zmod2PointHom T₀ hT0)

/-- Explicit evaluation table for `rsKerPoint` on the nine nonzero elements of `ZMod 2 × ZMod 2`. -/
lemma rsKerPoint_table {k : Type*} [Field k] (h2 : (2 : k) ≠ 0) :
    rsKerPoint h2 0 (1, 0) = .some 0 0 (cmCurve_twist_nonsingular_T₀ h2 one_ne_zero) ∧
    rsKerPoint h2 0 (0, 1) = .some 1 0 (cmCurve_twist_nonsingular_T₁ h2 one_ne_zero) ∧
    rsKerPoint h2 0 (1, 1) = .some (-1) 0 (cmCurve_twist_nonsingular_T₂ h2 one_ne_zero) ∧
    rsKerPoint h2 1 (1, 0) = .some (-1) 0 (cmCurve_twist_nonsingular_T₂ h2 one_ne_zero) ∧
    rsKerPoint h2 1 (0, 1) = .some 1 0 (cmCurve_twist_nonsingular_T₁ h2 one_ne_zero) ∧
    rsKerPoint h2 1 (1, 1) = .some 0 0 (cmCurve_twist_nonsingular_T₀ h2 one_ne_zero) ∧
    rsKerPoint h2 2 (1, 0) = .some 1 0 (cmCurve_twist_nonsingular_T₁ h2 one_ne_zero) ∧
    rsKerPoint h2 2 (0, 1) = .some 0 0 (cmCurve_twist_nonsingular_T₀ h2 one_ne_zero) ∧
    rsKerPoint h2 2 (1, 1) = .some (-1) 0 (cmCurve_twist_nonsingular_T₂ h2 one_ne_zero) := by
  have h01 := cmCurve_twist_T₀_add_T₁_any h2 one_ne_zero
  have h11 : WeierstrassCurve.Affine.Point.some (1 : k) 0
      (cmCurve_twist_nonsingular_T₁ h2 one_ne_zero) +
      WeierstrassCurve.Affine.Point.some (1 : k) 0
        (cmCurve_twist_nonsingular_T₁ h2 one_ne_zero) = 0 := by
    rw [← two_nsmul]
    exact (cmCurve_twist_twoTorsion_iff h2 one_ne_zero _).mpr (Or.inr (Or.inr (Or.inl rfl)))
  simp only [rsKerPoint, AddMonoidHom.coprod_apply, zmod2PointHom, AddMonoidHom.coe_mk,
    ZeroHom.coe_mk, one_ne_zero, ↓reduceIte, zero_add, add_zero]
  refine ⟨trivial, trivial, h01, trivial, trivial, ?_, trivial, trivial, ?_⟩
  · rw [← h01, add_assoc, h11, add_zero]
  · rw [add_comm, h01]

/-- Over `AlgebraicClosure (ZMod p)` for `p ≥ 5`, `2 ≠ 0`. -/
lemma two_ne_zero_algClosure {p : ℕ} [Fact p.Prime] (hp5 : 5 ≤ p) :
    (2 : AlgebraicClosure (ZMod p)) ≠ 0 := by
  simpa only [map_ofNat] using (_root_.map_ne_zero (algebraMap (ZMod p) _)).mpr
    (two_ne_zero_zmod (by omega))

/-- Over `AlgebraicClosure (ZMod p)` for `p ≥ 5`, `3 ≠ 0`. -/
lemma three_ne_zero_algClosure {p : ℕ} [Fact p.Prime] (hp5 : 5 ≤ p) :
    (3 : AlgebraicClosure (ZMod p)) ≠ 0 := by
  simpa only [map_ofNat] using (_root_.map_ne_zero (algebraMap (ZMod p) _)).mpr
    (zmod_three_ne_zero (by omega))

section RSGoodPrimeAlgClosed

variable {k : Type*} [Field k] [IsAlgClosed k] (h2 : (2 : k) ≠ 0) (h3 : (3 : k) ≠ 0)
  [Fact (Irreducible (twistCurvePoly k (rubinSilverbergCurve.g.map (Int.castRingHom k)) (1 : k)))]
  [(cmCurve.twistCurve (1 : k)).IsElliptic]

lemma rsGoodPrime_u_inj_of_two_torsion_eq (l : Fin 3) {P : (cmCurve.twistCurve (1 : k)).toAffine.Point}
    (hP : (2 : ℕ) • P = 0)
    (hpull : pointPullback (cmCurve.twistCurve (1 : k)).toAffine
      HyperellipticField.isFunctionField (rsPullback k h2 h3 1 one_ne_zero l) P = 0) :
    P = 0 := by
  let W := (cmCurve.twistCurve (1 : k)).toAffine
  let gK := rubinSilverbergCurve.g.map (Int.castRingHom k)
  let F := HyperellipticField k gK (1 : k)
  have hF := HyperellipticField.isFunctionField (K := k) (gK := gK) (d := (1 : k))
  have hex : IsIntegrallyClosedIn k F :=
    HyperellipticField.isIntegrallyClosedIn h2 (squarefree_rubinSilverbergG_map h2 h3)
      (by dsimp only [gK]; rw [rubinSilverbergCurve_g, rubinSilverbergG_map_natDegree h2 h3]; omega)
      one_ne_zero
  have hf := rsMorphism_xRat_sub_formulas k h2 h3
  have hgen : ∀ j : Fin 3, rsPullback k h2 h3 1 one_ne_zero j W.genericX =
      algebraMap (RatFunc k) F ((rsMorphism j).xRat k) := fun j => by
    dsimp only [rsPullback]
    rw [OddMorphismData.pullbackAlgHom_genericX, OddMorphismData.twistXRat,
      RatFunc.algebraMap_eq_C, map_one, one_mul]
  have hs0 := ratFunc_X_sq_add_one_ne_zero k
  have hs1 := ratFunc_X_sq_sub_one_ne_zero k
  have hs2 : (RatFunc.X : RatFunc k) ≠ 0 := RatFunc.X_ne_zero
  have hneq0 : -(3 : k)⁻¹ ≠ 0 := neg_ne_zero.mpr (inv_ne_zero h3)
  have hneq1 : -(4 : k) / 3 ≠ 0 := div_ne_zero (neg_ne_zero.mpr (by rw [show (4 : k) = 2 * 2 by norm_num]; exact mul_ne_zero h2 h2)) h3
  have hneqm1 : (2 : k) / 3 ≠ 0 := div_ne_zero h2 h3
  have hneq6 : (6 : k)⁻¹ ≠ 0 := inv_ne_zero (not_zero_of_two_three h2 h3)
  have hnegY0 : ∀ x : k, W.negY x 0 = 0 := fun x => by simp [W, WeierstrassCurve.Affine.negY, cmCurve, EllipticModelℤ.toWeierstrassCurve]
  rcases (cmCurve_twist_twoTorsion_iff h2 one_ne_zero P).mp hP with rfl | rfl | rfl | rfl
  · rfl
  all_goals
    exfalso
    rw [pointPullback_twoTorsion_eq_zero_iff_of_isAlgClosed W hF _ hex _ (hnegY0 _),
      hgen l, IsScalarTower.algebraMap_apply k (RatFunc k) F, RatFunc.algebraMap_eq_C, ← map_sub] at hpull
    rcases fin3_cases l with rfl | rfl | rfl <;> simp only [hf.1, hf.2.1, hf.2.2.1, hf.2.2.2.1, hf.2.2.2.2.1,
      hf.2.2.2.2.2.1, hf.2.2.2.2.2.2.1, hf.2.2.2.2.2.2.2.1, hf.2.2.2.2.2.2.2.2] at hpull
    all_goals first
      | exact not_isSquare_rsFactor_div_sq h2 h3 hneq0 one_ne_zero _ (Or.inl rfl) hs0 hpull
      | exact not_isSquare_rsFactor_div_sq h2 h3 hneq0 one_ne_zero _ (Or.inr (Or.inr (Or.inl rfl))) hs1 hpull
      | exact not_isSquare_rsFactor_div_sq h2 h3 hneq6 one_ne_zero _ (Or.inr (Or.inl rfl)) hs2 hpull
      | exact not_isSquare_rsFactor_div_sq h2 h3 hneq1 one_ne_zero _ (Or.inr (Or.inl rfl)) hs0 hpull
      | exact not_isSquare_rsFactor_div_sq h2 h3 hneq1 one_ne_zero _ (Or.inr (Or.inl rfl)) hs1 hpull
      | exact not_isSquare_rsFactor_div_sq h2 h3 hneq6 one_ne_zero _ (Or.inl rfl) hs2 hpull
      | exact not_isSquare_rsFactor_div_sq h2 h3 hneqm1 one_ne_zero _ (Or.inr (Or.inr (Or.inl rfl))) hs0 hpull
      | exact not_isSquare_rsFactor_div_sq h2 h3 hneqm1 one_ne_zero _ (Or.inl rfl) hs1 hpull
      | exact not_isSquare_rsFactor_div_sq h2 h3 hneq6 one_ne_zero _ (Or.inr (Or.inr (Or.inl rfl))) hs2 hpull

lemma rsGoodPrime_u_inj_of_two_pow_torsion (l : Fin 3) {R : (cmCurve.twistCurve (1 : k)).toAffine.Point}
    (h4 : (4 : ℕ) • R = 0)
    (hpull : pointPullback (cmCurve.twistCurve (1 : k)).toAffine
      HyperellipticField.isFunctionField (rsPullback k h2 h3 1 one_ne_zero l) R = 0) :
    R = 0 := by
  by_contra hR
  by_cases h2R : (2 : ℕ) • R = 0
  · exact hR (rsGoodPrime_u_inj_of_two_torsion_eq h2 h3 l h2R hpull)
  · exact h2R (rsGoodPrime_u_inj_of_two_torsion_eq h2 h3 l (by rwa [← mul_nsmul])
      (by rw [map_nsmul, hpull, smul_zero]))

end RSGoodPrimeAlgClosed

section RSGoodPrimeZMod

variable {p : ℕ} [Fact p.Prime] (hp5 : 5 ≤ p) {i j : Fin 3}
  [Fact (Irreducible (twistCurvePoly (AlgebraicClosure (ZMod p))
    (rubinSilverbergCurve.g.map (Int.castRingHom (AlgebraicClosure (ZMod p))))
    (1 : AlgebraicClosure (ZMod p))))]
  [(cmCurve.twistCurve (1 : AlgebraicClosure (ZMod p))).IsElliptic]
include hp5

lemma rsGoodPrime_ker_mem_twoTorsion (hij : i ≠ j)
    (hp₁ : (rsMorphism i).HasGoodReductionAt p)
    (hp₂ : (rsMorphism j).HasGoodReductionAt p)
    {P Q : (cmCurve.twistCurve (1 : AlgebraicClosure (ZMod p))).toAffine.Point}
    (hPQ : (P, Q) ∈ (goodPrimeUSum hp₁ hp₂).ker) :
    (2 : ℕ) • P = 0 ∧ (2 : ℕ) • Q = 0 := by
  let k := AlgebraicClosure (ZMod p)
  have h2k := two_ne_zero_algClosure hp5
  have h3k := three_ne_zero_algClosure hp5
  let W := (cmCurve.twistCurve (1 : k)).toAffine
  have hF := HyperellipticField.isFunctionField
    (K := k) (gK := rubinSilverbergCurve.g.map (Int.castRingHom k)) (d := (1 : k))
  let φ₁ := rsPullback k h2k h3k 1 one_ne_zero i
  let φ₂ := rsPullback k h2k h3k 1 one_ne_zero j
  have hu : pointPullback W hF φ₁ P + pointPullback W hF φ₂ Q = 0 := AddMonoidHom.mem_ker.mp hPQ
  obtain ⟨α, hα₁, hα₂⟩ := rsPair_involution h2k h3k 1 one_ne_zero i j hij
  have hu_conj : pointPullback W hF φ₁ P - pointPullback W hF φ₂ Q = 0 := by
    have h0 := congrArg (divDegZeroMap hF α) hu
    rwa [map_zero, map_add, divDegZeroMap_pointPullback, divDegZeroMap_pointPullback,
      hα₁, hα₂, pointPullback_comp_negIsogeny, ← sub_eq_add_neg] at h0
  have h2P : pointPullback W hF φ₁ ((2 : ℕ) • P) = 0 := by
    rw [map_nsmul, two_nsmul]
    calc pointPullback W hF φ₁ P + pointPullback W hF φ₁ P
        = (pointPullback W hF φ₁ P + pointPullback W hF φ₂ Q) +
            (pointPullback W hF φ₁ P - pointPullback W hF φ₂ Q) := by abel
      _ = 0 := by rw [hu, hu_conj, add_zero]
  have h2Q : pointPullback W hF φ₂ ((2 : ℕ) • Q) = 0 := by
    rw [map_nsmul, two_nsmul]
    calc pointPullback W hF φ₂ Q + pointPullback W hF φ₂ Q
        = (pointPullback W hF φ₁ P + pointPullback W hF φ₂ Q) -
            (pointPullback W hF φ₁ P - pointPullback W hF φ₂ Q) := by abel
      _ = 0 := by rw [hu, hu_conj, sub_zero]
  have hpow : ∀ {l : Fin 3} {R : W.Point},
      pointPullback W hF (rsPullback k h2k h3k 1 one_ne_zero l) R = 0 → (4 : ℕ) • R = 0 := by
    intro l R hR
    have hp := congrArg (pointPushforward W hF (rsPullback k h2k h3k 1 one_ne_zero l)) hR
    rwa [map_zero, pointPushforward_pointPullback, rsPullback_finrank_eq_four] at hp
  exact ⟨rsGoodPrime_u_inj_of_two_pow_torsion h2k h3k i (hpow h2P) h2P,
    rsGoodPrime_u_inj_of_two_pow_torsion h2k h3k j (hpow h2Q) h2Q⟩

lemma rsGoodPrime_pointPullback_eq_iff (a b : ZMod 2 × ZMod 2) :
    let k := AlgebraicClosure (ZMod p)
    let h2k : (2 : k) ≠ 0 := two_ne_zero_algClosure hp5
    let h3k : (3 : k) ≠ 0 := three_ne_zero_algClosure hp5
    let W := (cmCurve.twistCurve (1 : k)).toAffine
    let hF := HyperellipticField.isFunctionField
      (K := k) (gK := rubinSilverbergCurve.g.map (Int.castRingHom k)) (d := (1 : k))
    pointPullback W hF (rsPullback k h2k h3k 1 one_ne_zero i) (rsKerPoint h2k i a) =
      pointPullback W hF (rsPullback k h2k h3k 1 one_ne_zero j) (rsKerPoint h2k j b) ↔ a = b := by
  intro k h2k h3k W hF
  let gK := rubinSilverbergCurve.g.map (Int.castRingHom k)
  let F := HyperellipticField k gK (1 : k)
  have hex : IsIntegrallyClosedIn k F :=
    HyperellipticField.isIntegrallyClosedIn h2k (squarefree_rubinSilverbergG_map h2k h3k)
      (by dsimp only [gK]; rw [rubinSilverbergCurve_g, rubinSilverbergG_map_natDegree h2k h3k]; omega)
      one_ne_zero
  have hf := rsMorphism_xRat_sub_formulas k h2k h3k
  have hgen : ∀ l : Fin 3, rsPullback k h2k h3k 1 one_ne_zero l W.genericX =
      algebraMap (RatFunc k) F ((rsMorphism l).xRat k) := fun l => by
    dsimp only [rsPullback]
    rw [OddMorphismData.pullbackAlgHom_genericX, OddMorphismData.twistXRat,
      RatFunc.algebraMap_eq_C, map_one, one_mul]
  have hs0 := ratFunc_X_sq_add_one_ne_zero k
  have hs1 := ratFunc_X_sq_sub_one_ne_zero k
  have hs2 : (RatFunc.X : RatFunc k) ≠ 0 := RatFunc.X_ne_zero
  have hnegY0 : ∀ x : k, W.negY x 0 = 0 := fun x => by
    simp [W, WeierstrassCurve.Affine.negY, cmCurve, EllipticModelℤ.toWeierstrassCurve]
  obtain ⟨h10_0, h01_0, h11_0, h10_1, h01_1, h11_1, h10_2, h01_2, h11_2⟩ := rsKerPoint_table h2k
  let polyOf : ZMod 2 × ZMod 2 → k[X] := fun x =>
    if x = (1, 0) then rsA0.map (Int.castRingHom k)
    else if x = (0, 1) then rsA1.map (Int.castRingHom k) else rsAm1.map (Int.castRingHom k)
  have hp10 : polyOf (1, 0) = rsA0.map (Int.castRingHom k) := by simp [polyOf]
  have hp01 : polyOf (0, 1) = rsA1.map (Int.castRingHom k) := by
    simp [polyOf, show ((0 : ZMod 2), (1 : ZMod 2)) ≠ (1, 0) by decide]
  have hp11 : polyOf (1, 1) = rsAm1.map (Int.castRingHom k) := by
    simp [polyOf, show ((1 : ZMod 2), (1 : ZMod 2)) ≠ (1, 0) by decide,
      show ((1 : ZMod 2), (1 : ZMod 2)) ≠ (0, 1) by decide]
  have hcoord : ∀ (l : Fin 3) (a : ZMod 2 × ZMod 2), a ≠ 0 →
      ∃ e : k, ∃ hT : W.Nonsingular e 0, ∃ c : k, c ≠ 0 ∧ ∃ s : RatFunc k, s ≠ 0 ∧
        rsKerPoint h2k l a = WeierstrassCurve.Affine.Point.some e 0 hT ∧
        rsPullback k h2k h3k 1 one_ne_zero l W.genericX - algebraMap k F e =
          algebraMap (RatFunc k) F
            (RatFunc.C c * algebraMap k[X] (RatFunc k) (polyOf a) / s ^ 2) := by
    intro l ⟨a1, a2⟩ ha
    have hneq0 : -(3 : k)⁻¹ ≠ 0 := neg_ne_zero.mpr (inv_ne_zero h3k)
    have hneq1 : -(4 : k) / 3 ≠ 0 := div_ne_zero (neg_ne_zero.mpr (by
      rw [show (4 : k) = 2 * 2 by norm_num]; exact mul_ne_zero h2k h2k)) h3k
    have hneqm1 : (2 : k) / 3 ≠ 0 := div_ne_zero h2k h3k
    have hneq6 : (6 : k)⁻¹ ≠ 0 := inv_ne_zero (not_zero_of_two_three h2k h3k)
    have hmk : ∀ {l' : Fin 3} {a' : ZMod 2 × ZMod 2} {e c : k} {hT : W.Nonsingular e 0}
        {s : RatFunc k}, c ≠ 0 → s ≠ 0 → rsKerPoint h2k l' a' = .some e 0 hT →
        (rsMorphism l').xRat k - RatFunc.C e =
          RatFunc.C c * algebraMap k[X] (RatFunc k) (polyOf a') / s ^ 2 →
        ∃ e' : k, ∃ hT' : W.Nonsingular e' 0, ∃ c' : k, c' ≠ 0 ∧ ∃ s' : RatFunc k, s' ≠ 0 ∧
          rsKerPoint h2k l' a' = .some e' 0 hT' ∧
          rsPullback k h2k h3k 1 one_ne_zero l' W.genericX - algebraMap k F e' =
            algebraMap (RatFunc k) F
              (RatFunc.C c' * algebraMap k[X] (RatFunc k) (polyOf a') / s' ^ 2) :=
      fun {l' a' e c hT s} hc hs hpt hsub => ⟨e, hT, c, hc, s, hs, hpt, by
        rw [hgen, IsScalarTower.algebraMap_apply k (RatFunc k) F, RatFunc.algebraMap_eq_C,
          ← map_sub, hsub]⟩
    fin_cases l <;> rcases zmod2_cases a1 with rfl | rfl <;> rcases zmod2_cases a2 with rfl | rfl
    · exact absurd rfl ha
    · exact hmk hneq1 hs0 h01_0 (by rw [hp01]; exact hf.2.1)
    · exact hmk hneq0 hs0 h10_0 (by rw [hp10]; exact hf.1)
    · exact hmk hneqm1 hs0 h11_0 (by rw [hp11]; exact hf.2.2.1)
    · exact absurd rfl ha
    · exact hmk hneq1 hs1 h01_1 (by rw [hp01]; exact hf.2.2.2.2.1)
    · exact hmk hneqm1 hs1 h10_1 (by rw [hp10]; exact hf.2.2.2.2.2.1)
    · exact hmk hneq0 hs1 h11_1 (by rw [hp11]; exact hf.2.2.2.1)
    · exact absurd rfl ha
    · exact hmk hneq6 hs2 h01_2 (by rw [hp01]; exact hf.2.2.2.2.2.2.1)
    · exact hmk hneq6 hs2 h10_2 (by rw [hp10]; exact hf.2.2.2.2.2.2.2.1)
    · exact hmk hneq6 hs2 h11_2 (by rw [hp11]; exact hf.2.2.2.2.2.2.2.2)
  have hker_eq_zero : ∀ (l : Fin 3) (x : ZMod 2 × ZMod 2),
      pointPullback W hF (rsPullback k h2k h3k 1 one_ne_zero l) (rsKerPoint h2k l x) = 0 → x = 0 := by
    intro l ⟨x1, x2⟩ hx
    have hzero := rsGoodPrime_u_inj_of_two_torsion_eq h2k h3k l
      (by rw [← map_nsmul, zmod2_prod_two_nsmul, map_zero]) hx
    rcases fin3_cases l with rfl | rfl | rfl <;>
      rcases zmod2_cases x1 with rfl | rfl <;> rcases zmod2_cases x2 with rfl | rfl
    all_goals first
      | rfl
      | (first
          | rw [h10_0] at hzero | rw [h01_0] at hzero | rw [h11_0] at hzero
          | rw [h10_1] at hzero | rw [h01_1] at hzero | rw [h11_1] at hzero
          | rw [h10_2] at hzero | rw [h01_2] at hzero | rw [h11_2] at hzero
         cases hzero)
  constructor
  · intro heq
    by_cases ha : a = 0 <;> by_cases hb : b = 0
    · rw [ha, hb]
    · subst ha; rw [map_zero, map_zero, eq_comm] at heq; exact absurd (hker_eq_zero j b heq) hb
    · subst hb; rw [map_zero, map_zero] at heq; exact absurd (hker_eq_zero i a heq) ha
    · obtain ⟨e₁, hT₁, c₁, hc₁, s₁, hs₁', hpt₁, hfac₁⟩ := hcoord i a ha
      obtain ⟨e₂, hT₂, c₂, hc₂, s₂, hs₂', hpt₂, hfac₂⟩ := hcoord j b hb
      rw [hpt₁, hpt₂, pointPullback_twoTorsion_eq_iff W hF _ _ hex hT₁ (hnegY0 e₁) hT₂ (hnegY0 e₂),
        hfac₁, hfac₂, ← map_mul] at heq
      by_contra hab
      have hprod_eq : (RatFunc.C c₁ * algebraMap k[X] (RatFunc k) (polyOf a) / s₁ ^ 2) *
          (RatFunc.C c₂ * algebraMap k[X] (RatFunc k) (polyOf b) / s₂ ^ 2) =
          RatFunc.C (c₁ * c₂) * algebraMap k[X] (RatFunc k) (polyOf a * polyOf b) / (s₁ * s₂) ^ 2 := by
        rw [show RatFunc.C (c₁ * c₂) = RatFunc.C c₁ * RatFunc.C c₂ by
          rw [← RatFunc.algebraMap_eq_C, map_mul], map_mul]; ring
      rw [hprod_eq] at heq
      have hpair : polyOf a * polyOf b = rsA0.map (Int.castRingHom k) * rsA1.map (Int.castRingHom k) ∨
          polyOf a * polyOf b = rsA1.map (Int.castRingHom k) * rsAm1.map (Int.castRingHom k) ∨
          polyOf a * polyOf b = rsA0.map (Int.castRingHom k) * rsAm1.map (Int.castRingHom k) := by
        rcases a with ⟨a1, a2⟩; rcases b with ⟨b1, b2⟩
        rcases zmod2_cases a1 with rfl | rfl <;> rcases zmod2_cases a2 with rfl | rfl <;>
          rcases zmod2_cases b1 with rfl | rfl <;> rcases zmod2_cases b2 with rfl | rfl <;>
          first
          | exact absurd rfl ha
          | exact absurd rfl hb
          | exact absurd rfl hab
          | (rw [hp10, hp01]; exact Or.inl rfl)
          | (rw [hp01, hp10]; exact Or.inl (mul_comm _ _))
          | (rw [hp01, hp11]; exact Or.inr (Or.inl rfl))
          | (rw [hp11, hp01]; exact Or.inr (Or.inl (mul_comm _ _)))
          | (rw [hp10, hp11]; exact Or.inr (Or.inr rfl))
          | (rw [hp11, hp10]; exact Or.inr (Or.inr (mul_comm _ _)))
      rcases hpair with h01 | h1m1 | h0m1
      · exact not_isSquare_rsFactor_div_sq h2k h3k (mul_ne_zero hc₁ hc₂) one_ne_zero _
          (Or.inr (Or.inr (Or.inr (Or.inl h01)))) (mul_ne_zero hs₁' hs₂') heq
      · exact not_isSquare_rsFactor_div_sq h2k h3k (mul_ne_zero hc₁ hc₂) one_ne_zero _
          (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h1m1))))) (mul_ne_zero hs₁' hs₂') heq
      · exact not_isSquare_rsFactor_div_sq h2k h3k (mul_ne_zero hc₁ hc₂) one_ne_zero _
          (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h0m1))))) (mul_ne_zero hs₁' hs₂') heq
  · rintro rfl
    by_cases ha : a = 0
    · subst ha; simp only [map_zero]
    · obtain ⟨e₁, hT₁, c₁, _, s₁, _, hpt₁, hfac₁⟩ := hcoord i a ha
      obtain ⟨e₂, hT₂, c₂, _, s₂, _, hpt₂, hfac₂⟩ := hcoord j a ha
      rw [hpt₁, hpt₂, pointPullback_twoTorsion_eq_iff W hF _ _ hex hT₁ (hnegY0 e₁) hT₂ (hnegY0 e₂),
        hfac₁, hfac₂, ← map_mul]
      obtain ⟨r, hr⟩ := IsAlgClosed.exists_pow_nat_eq (c₁ * c₂) two_pos
      refine ⟨algebraMap (RatFunc k) F
        (RatFunc.C r * algebraMap k[X] (RatFunc k) (polyOf a) / (s₁ * s₂)), ?_⟩
      rw [← map_mul]; congr 1
      have hCr : (RatFunc.C r : RatFunc k) * RatFunc.C r = RatFunc.C c₁ * RatFunc.C c₂ := by
        rw [← RatFunc.algebraMap_eq_C, ← map_mul, ← sq, hr, map_mul]
      rw [div_mul_div_comm, div_mul_div_comm, mul_mul_mul_comm (RatFunc.C c₁), ← hCr]
      congr 1 <;> ring

/-- Explicit isomorphism `ZMod 2 × ZMod 2 ≃+ (goodPrimeUSum hp₁ hp₂).ker` over `𝔽̄_p` for `p ≥ 5` and `i ≠ j`. -/
noncomputable def rsGoodPrimeKerUEquiv (hij : i ≠ j)
    (hp₁ : (rsMorphism i).HasGoodReductionAt p)
    (hp₂ : (rsMorphism j).HasGoodReductionAt p) :
    (ZMod 2 × ZMod 2) ≃+ ↥(goodPrimeUSum hp₁ hp₂).ker := by
  classical
  let k := AlgebraicClosure (ZMod p)
  have h2k := two_ne_zero_algClosure hp5
  have h3k := three_ne_zero_algClosure hp5
  let W := (cmCurve.twistCurve (1 : k)).toAffine
  have hF := HyperellipticField.isFunctionField
    (K := k) (gK := rubinSilverbergCurve.g.map (Int.castRingHom k)) (d := (1 : k))
  have hneg2 : ∀ l x, -(rsKerPoint h2k l x) = rsKerPoint h2k l x := fun l x =>
    (two_nsmul _).symm.trans (by rw [← map_nsmul, zmod2_prod_two_nsmul, map_zero]) |>
      add_eq_zero_iff_neg_eq.mp
  let toKer : (ZMod 2 × ZMod 2) →+ ↥(goodPrimeUSum hp₁ hp₂).ker :=
    { toFun := fun a => ⟨(rsKerPoint h2k i a, rsKerPoint h2k j a), by
        rw [AddMonoidHom.mem_ker]
        have heq := (rsGoodPrime_pointPullback_eq_iff hp5 (i := i) (j := j) a a).mpr rfl
        have hsum : pointPullback W hF (rsPullback k h2k h3k 1 one_ne_zero i) (rsKerPoint h2k i a) +
            pointPullback W hF (rsPullback k h2k h3k 1 one_ne_zero j) (rsKerPoint h2k j a) = 0 := by
          rw [heq]; nth_rw 2 [← hneg2 j a]; rw [map_neg, add_neg_cancel]
        dsimp only [goodPrimeUSum]; rw [AddMonoidHom.coprod_apply]
        dsimp only [rsPullback] at hsum; convert hsum⟩
      map_zero' := Subtype.ext (Prod.ext (map_zero _) (map_zero _))
      map_add' := fun a b => Subtype.ext (Prod.ext (map_add _ _ _) (map_add _ _ _)) }
  refine AddEquiv.ofBijective toKer ⟨?_, ?_⟩
  · intro a b hab
    have h1 : rsKerPoint h2k i a = rsKerPoint h2k i b := congrArg (fun x => x.1.1) hab
    have hsub : rsKerPoint h2k i (a - b) = 0 := by rw [map_sub, h1, sub_self]
    exact sub_eq_zero.mp ((rsGoodPrime_pointPullback_eq_iff hp5 (i := i) (j := j) (a - b) 0).mp
      (by rw [hsub, map_zero, map_zero, map_zero]))
  · rintro ⟨⟨P, Q⟩, hmem⟩
    obtain ⟨h2P, h2Q⟩ := rsGoodPrime_ker_mem_twoTorsion hp5 hij hp₁ hp₂ hmem
    obtain ⟨h10_0, h01_0, h11_0, h10_1, h01_1, h11_1, h10_2, h01_2, h11_2⟩ := rsKerPoint_table h2k
    have hbij : ∀ l : Fin 3, ∀ R : W.Point, (2 : ℕ) • R = 0 →
        ∃ a : ZMod 2 × ZMod 2, rsKerPoint h2k l a = R := fun l R hR => by
      rcases (cmCurve_twist_twoTorsion_iff h2k one_ne_zero R).mp hR with rfl | rfl | rfl | rfl
      · exact ⟨(0, 0), map_zero _⟩
      all_goals fin_cases l <;>
        first | exact ⟨(1, 0), h10_0⟩ | exact ⟨(1, 1), h11_1⟩ | exact ⟨(0, 1), h01_2⟩ |
          exact ⟨(0, 1), h01_0⟩ | exact ⟨(1, 0), h10_2⟩ |
          exact ⟨(1, 1), h11_0⟩ | exact ⟨(1, 0), h10_1⟩ | exact ⟨(1, 1), h11_2⟩
    obtain ⟨a, ha⟩ := hbij i P h2P
    obtain ⟨b, hb⟩ := hbij j Q h2Q
    have hu : pointPullback W hF (rsPullback k h2k h3k 1 one_ne_zero i) (rsKerPoint h2k i a) +
        pointPullback W hF (rsPullback k h2k h3k 1 one_ne_zero j) (rsKerPoint h2k j b) = 0 := by
      have hu_raw : goodPrimeUSum hp₁ hp₂ (P, Q) = 0 := AddMonoidHom.mem_ker.mp hmem
      dsimp only [goodPrimeUSum] at hu_raw
      rw [AddMonoidHom.coprod_apply, ← ha, ← hb] at hu_raw
      dsimp only [rsPullback]; convert hu_raw
    have hab := (rsGoodPrime_pointPullback_eq_iff hp5 (i := i) (j := j) a b).mp <| by
      rw [eq_neg_of_add_eq_zero_left hu, ← map_neg, hneg2 j b]
    subst hab
    exact ⟨a, Subtype.ext (Prod.ext ha hb)⟩

theorem rsGoodPrime_v_surjective (hij : i ≠ j)
    (hp₁ : (rsMorphism i).HasGoodReductionAt p)
    (hp₂ : (rsMorphism j).HasGoodReductionAt p) :
    Function.Surjective (goodPrimeVProd hp₁ hp₂) := by
  let k := AlgebraicClosure (ZMod p)
  have h2k := two_ne_zero_algClosure hp5
  have h3k := three_ne_zero_algClosure hp5
  let W := (cmCurve.twistCurve (1 : k)).toAffine
  have hF := HyperellipticField.isFunctionField
    (K := k) (gK := rubinSilverbergCurve.g.map (Int.castRingHom k)) (d := (1 : k))
  let φ₁ := rsPullback k h2k h3k 1 one_ne_zero i
  let φ₂ := rsPullback k h2k h3k 1 one_ne_zero j
  have hkill : ∀ (a b : Fin 3), a ≠ b → ∀ Q : W.Point,
      pointPushforward W hF (rsPullback k h2k h3k 1 one_ne_zero a)
        (pointPullback W hF (rsPullback k h2k h3k 1 one_ne_zero b) ((2 : ℕ) • Q)) = 0 := by
    intro a b hab Q
    obtain ⟨α, hαa, hαb⟩ := rsPair_involution h2k h3k 1 one_ne_zero a b hab
    have h1 : divDegZeroMap hF α
        (pointPullback W hF (rsPullback k h2k h3k 1 one_ne_zero b) Q) =
        -pointPullback W hF (rsPullback k h2k h3k 1 one_ne_zero b) Q := by
      rw [divDegZeroMap_pointPullback, hαb, pointPullback_comp_negIsogeny]
    have h2 := pointPushforward_divDegZeroMap W hF α
      (rsPullback k h2k h3k 1 one_ne_zero a) hαa
      (pointPullback W hF (rsPullback k h2k h3k 1 one_ne_zero b) Q)
    rw [h1, map_neg] at h2
    rw [map_nsmul, map_nsmul, two_nsmul]
    exact neg_eq_iff_add_eq_zero.mp h2
  have h8 : ∀ R' : W.Point, ∃ R : W.Point, (4 : ℕ) • ((2 : ℕ) • R) = R' := fun R' => by
    obtain ⟨R₂, hR₂⟩ := cmCurve_twist_two_smul_surjective h2k one_ne_zero R'
    obtain ⟨R₁, hR₁⟩ := cmCurve_twist_two_smul_surjective h2k one_ne_zero R₂
    obtain ⟨R, hR⟩ := cmCurve_twist_two_smul_surjective h2k one_ne_zero R₁
    refine ⟨R, ?_⟩
    rw [← mul_nsmul, show (4 : ℕ) * 2 = 2 * (2 * 2) by decide, mul_nsmul, mul_nsmul, hR, hR₁, hR₂]
  intro ⟨P', Q'⟩
  obtain ⟨P, h8P⟩ := h8 P'
  obtain ⟨Q, h8Q⟩ := h8 Q'
  refine ⟨goodPrimeUSum hp₁ hp₂ ((2 : ℕ) • P, (2 : ℕ) • Q), ?_⟩
  change (pointPushforward W hF φ₁ (pointPullback W hF φ₁ ((2 : ℕ) • P) +
      pointPullback W hF φ₂ ((2 : ℕ) • Q)),
    pointPushforward W hF φ₂ (pointPullback W hF φ₁ ((2 : ℕ) • P) +
      pointPullback W hF φ₂ ((2 : ℕ) • Q))) = (P', Q')
  refine Prod.ext ?_ ?_ <;> dsimp only [φ₁, φ₂]
  · rw [map_add, pointPushforward_pointPullback, rsPullback_finrank_eq_four,
      hkill i j hij Q, add_zero, h8P]
  · rw [map_add, pointPushforward_pointPullback, rsPullback_finrank_eq_four,
      hkill j i hij.symm P, zero_add, h8Q]

end RSGoodPrimeZMod

/-- **Lemma 8.4**: For any distinct `i, j : Fin 3`, `(cmCurve, rubinSilverbergCurve, rsMorphism i,
rsMorphism j)` satisfies `(H0)`–`(H2)` with `P₀ = 5` and `c_ker = 4`. -/
noncomputable def rsHypothesesH0ToH2 {i j : Fin 3} (hij : i ≠ j) : HypothesesH0ToH2 where
  E := cmCurve
  C := rubinSilverbergCurve
  ϕ₁ := rsMorphism i
  ϕ₂ := rsMorphism j
  P₀ := 5
  P₀_gt_two := by decide
  c_ker := 4
  c_ker_pos := by decide
  good₁ := fun _ hp₀ hp => rsMorphism_hasGoodReductionAt i hp (by omega)
  good₂ := fun _ hp₀ hp => rsMorphism_hasGoodReductionAt j hp (by omega)
  coprime_c_ker := fun p hp₀ hp => by
    rw [hp.coprime_iff_not_dvd]
    intro hd
    have := Nat.le_of_dvd (by decide) hd
    omega
  v_surjective := fun _ hp₀ _ => rsGoodPrime_v_surjective hp₀ hij _ _
  ker_u_finite := fun _ hp₀ _ =>
    Finite.of_equiv _ (rsGoodPrimeKerUEquiv hp₀ hij _ _).toEquiv
  ker_u_card_dvd := fun p hp₀ hp _ _ _ => by
    rw [← Nat.card_congr (rsGoodPrimeKerUEquiv hp₀ hij
      (rsMorphism_hasGoodReductionAt i hp (by omega))
      (rsMorphism_hasGoodReductionAt j hp (by omega))).toEquiv]
    simp

end Lemma84KerAndSurj

end Lemma84

/-! ## Section 8.2: 2-Descent Spanning (Lemma 8.7) and Hasse–Weil Bound (Lemma 8.8) -/

section Lemma87

section SqBitModEight

variable {p : ℕ} [Fact p.Prime] (hp8 : p % 8 = 5)
include hp8

/-- Over `𝔽_p` with `p % 8 = 5`, `-1` is a square. -/
lemma zmod_isSquare_neg_one_of_mod_eight_eq_five : IsSquare (-1 : ZMod p) := by
  have hring : ringChar (ZMod p) ≠ 2 := by rw [ZMod.ringChar_zmod_n]; omega
  rw [FiniteField.isSquare_iff hring (neg_ne_zero.mpr one_ne_zero), ZMod.card p,
    show p / 2 = 2 * (2 * (p / 8) + 1) by omega, pow_mul, neg_one_sq, one_pow]

/-- Over `𝔽_p` with `p % 8 = 5`, `2` is not a square. -/
lemma zmod_not_isSquare_two_of_mod_eight_eq_five : ¬ IsSquare (2 : ZMod p) := by
  rw [ZMod.exists_sq_eq_two_iff (by omega)]; omega

end SqBitModEight

section SqBitDef

variable (p : ℕ)

/-- Indicator `0` (square) or `1` (nonsquare) in `ZMod 2` for elements of `ZMod p`. -/
noncomputable def sqBit (x : ZMod p) : ZMod 2 :=
  if IsSquare x then 0 else 1

@[simp]
lemma sqBit_eq_zero_iff (x : ZMod p) : sqBit p x = 0 ↔ IsSquare x := by
  unfold sqBit; split_ifs with h <;> simp [h]

@[simp]
lemma sqBit_one : sqBit p 1 = 0 := by simp [IsSquare.one]

lemma sqBit_sq (x : ZMod p) : sqBit p (x ^ 2) = 0 := by simp [IsSquare.sq]

end SqBitDef

section SqBitFact

variable {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
include hp2

lemma sqBit_mul {x y : ZMod p} (hx : x ≠ 0) (hy : y ≠ 0) :
    sqBit p (x * y) = sqBit p x + sqBit p y := by
  have hring : ringChar (ZMod p) ≠ 2 := by rw [ZMod.ringChar_zmod_n]; exact hp2
  have hpm : ∀ z : ZMod p, z ≠ 0 → z ^ (p / 2) = 1 ∨ z ^ (p / 2) = -1 := fun z hz => by
    refine sq_eq_one_iff.mp ?_
    rw [← pow_mul]
    have hp_odd : p / 2 * 2 = p - 1 := by
      rcases Nat.Prime.eq_two_or_odd (Fact.out : p.Prime) with rfl | hodd
      · exact absurd rfl hp2
      · omega
    rw [hp_odd]
    exact ZMod.pow_card_sub_one_eq_one hz
  have hm1 : (-1 : ZMod p) ≠ 1 := fun h => two_ne_zero_zmod hp2 (by linear_combination -h)
  have hiff : ∀ z : ZMod p, z ≠ 0 → (sqBit p z = 0 ↔ z ^ (p / 2) = 1) := fun z hz => by
    rw [sqBit_eq_zero_iff, FiniteField.isSquare_iff hring hz, ZMod.card p]
  have hne : ∀ {z : ZMod p}, sqBit p z ≠ 0 → sqBit p z = 1 := fun h =>
    (zmod2_cases _).resolve_left h
  have hnot0 : ∀ {z : ZMod p}, z ≠ 0 → z ^ (p / 2) = -1 → sqBit p z ≠ 0 := fun hz hzm h0 =>
    hm1 (by rwa [hiff _ hz, hzm] at h0)
  have h11 : (1 : ZMod 2) + 1 = 0 := by decide
  rcases hpm x hx with hx1 | hx1 <;> rcases hpm y hy with hy1 | hy1
  · rw [(hiff x hx).mpr hx1, (hiff y hy).mpr hy1,
      (hiff _ (mul_ne_zero hx hy)).mpr (by rw [mul_pow, hx1, hy1, mul_one]), add_zero]
  · rw [(hiff x hx).mpr hx1, hne (hnot0 hy hy1),
      hne (hnot0 (mul_ne_zero hx hy) (by rw [mul_pow, hx1, hy1, one_mul])), zero_add]
  · rw [hne (hnot0 hx hx1), (hiff y hy).mpr hy1,
      hne (hnot0 (mul_ne_zero hx hy) (by rw [mul_pow, hx1, hy1, mul_one])), add_zero]
  · rw [hne (hnot0 hx hx1), hne (hnot0 hy hy1),
      (hiff _ (mul_ne_zero hx hy)).mpr (by rw [mul_pow, hx1, hy1, neg_one_mul, neg_neg]), h11]

lemma sqBit_mul_sq (a : ZMod p) {u : ZMod p} (ha : a ≠ 0) (hu : u ≠ 0) :
    sqBit p (a * u ^ 2) = sqBit p a := by
  rw [sqBit_mul hp2 ha (pow_ne_zero 2 hu), sqBit_sq, add_zero]

lemma sqBit_div_sq (a : ZMod p) {u : ZMod p} (ha : a ≠ 0) (hu : u ≠ 0) :
    sqBit p (a / u ^ 2) = sqBit p a := by
  rw [div_eq_mul_inv, ← inv_pow, sqBit_mul_sq hp2 a ha (inv_ne_zero hu)]

end SqBitFact

/-- `x`-coordinate formula for `P + T₁` on `y² = x³ - d² x` when `x ≠ d`. -/
lemma cmCurve_twist_add_T₁_coord {K : Type*} [Field K] (h2 : (2 : K) ≠ 0) {d : K} (hd : d ≠ 0)
    {x y : K} (h : (cmCurve.twistCurve d).toAffine.Nonsingular x y) (hxd : x ≠ d) :
    ∃ y' h',
      WeierstrassCurve.Affine.Point.some x y h +
        WeierstrassCurve.Affine.Point.some d 0 (cmCurve_twist_nonsingular_T₁ h2 hd) =
        WeierstrassCurve.Affine.Point.some (d * (x + d) / (x - d)) y' h' := by
  rcases hpt : WeierstrassCurve.Affine.Point.some x y h +
      WeierstrassCurve.Affine.Point.some d 0 (cmCurve_twist_nonsingular_T₁ h2 hd) with
    _ | ⟨X', Y', hns'⟩
  · rw [WeierstrassCurve.Affine.Point.add_of_X_ne hxd] at hpt; cases hpt
  · rw [WeierstrassCurve.Affine.Point.add_of_X_ne hxd,
      WeierstrassCurve.Affine.Point.some.injEq] at hpt
    have hX : X' = d * (x + d) / (x - d) := by
      rw [← hpt.1, WeierstrassCurve.Affine.addX, WeierstrassCurve.Affine.slope_of_X_ne hxd]
      have heq : y ^ 2 = x ^ 3 - d ^ 2 * x := by
        have h' := h.left; rwa [cmCurve_twist_equation_iff] at h'
      simp only [cmCurve_twist_toAffine_a₁, cmCurve_twist_toAffine_a₂]
      field_simp [sub_ne_zero.mpr hxd]; linear_combination heq
    exact ⟨Y', hX ▸ hns', by simp only [WeierstrassCurve.Affine.Point.some.injEq]; exact ⟨hX, trivial⟩⟩

/-- Any two distinct nonzero elements of `ZMod 2 × ZMod 2` generate `ZMod 2 × ZMod 2`. -/
lemma zmod2_prod_closure_eq_top {u v : ZMod 2 × ZMod 2} (hu : u ≠ 0) (hv : v ≠ 0) (huv : u ≠ v) :
    AddSubgroup.closure ({u, v} : Set (ZMod 2 × ZMod 2)) = ⊤ := by
  rw [AddSubgroup.eq_top_iff']
  intro w
  let S : Finset (ZMod 2 × ZMod 2) := {0, u, v, u + v}
  have huv_ne0 : u + v ≠ 0 := fun h => huv ((eq_neg_of_add_eq_zero_left h).trans
    (add_eq_zero_iff_neg_eq.mp ((two_nsmul v).symm.trans (zmod2_prod_two_nsmul v))))
  have huv_neu : u + v ≠ u := fun h => hv (by simpa using h)
  have huv_nev : u + v ≠ v := fun h => hu (by simpa using h)
  have hcard : S.card = 4 := by
    simp only [S]
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
      Finset.card_insert_of_notMem, Finset.card_singleton]
    · exact Finset.mem_singleton.not.mpr huv_nev.symm
    · simp [huv, huv_neu.symm]
    · simp [hu.symm, hv.symm, huv_ne0.symm]
  have hwS : w ∈ S := (Finset.eq_univ_of_card S (hcard.trans (by decide : Fintype.card (ZMod 2 × ZMod 2) = 4).symm)) ▸
    Finset.mem_univ w
  simp only [S, Finset.mem_insert, Finset.mem_singleton] at hwS
  rcases hwS with rfl | rfl | rfl | rfl
  · exact zero_mem _
  · exact AddSubgroup.subset_closure (by simp)
  · exact AddSubgroup.subset_closure (by simp)
  · exact add_mem (AddSubgroup.subset_closure (by simp)) (AddSubgroup.subset_closure (by simp))

private lemma rs_g_map_eq_prod {K : Type*} [Field K] (d : K) :
    Polynomial.C d * (rubinSilverbergCurve.g.map (Int.castRingHom K)) =
      Polynomial.C (6 * d) * (rsA0.map (Int.castRingHom K)) *
        (rsA1.map (Int.castRingHom K)) * (rsAm1.map (Int.castRingHom K)) := by
  rw [rubinSilverbergCurve_g, show rubinSilverbergG = 6 * rsA0 * rsA1 * rsAm1 from rfl]
  simp only [Polynomial.map_mul, Polynomial.map_ofNat, Polynomial.C_mul, Polynomial.C_ofNat]
  ring

section Lemma87ModEight

variable {p : ℕ} [Fact p.Prime] (hp5 : 5 ≤ p) (hp8 : p % 8 = 5)
include hp5 hp8

/-- The 2-torsion point `T₁ = (d, 0)` does not lie in `2 E_d(𝔽_p)` when `p % 8 = 5`. -/
lemma cmCurve_twist_twoDescent_T₁_ne_zero (d : (ZMod p)ˣ) :
    let hp2 : 2 < p := by omega
    let hp_ne2 : p ≠ 2 := by omega
    let h2 : (2 : ZMod p) ≠ 0 := two_ne_zero_zmod hp2.ne'
    let _ : (cmCurve.twistCurve (d : ZMod p)).IsElliptic := cmCurve_twist_isElliptic h2 d.ne_zero
    let T₁ : (cmCurve.twistCurve (d : ZMod p)).toAffine.Point :=
      .some (d : ZMod p) 0 (cmCurve_twist_nonsingular_T₁ h2 d.ne_zero)
    twoDescentMap p hp_ne2 d T₁ ≠ 0 := by
  intro hp2 hp_ne2 h2 _ T₁ h0
  dsimp only [T₁] at h0
  rw [twoDescentMap_eq_zero_iff,
    two_descent_cmCurve h2 d.ne_zero (cmCurve_twist_nonsingular_T₁ h2 d.ne_zero)] at h0
  rcases h0 with ⟨⟨r, hr⟩, -, ⟨s, hs⟩⟩
  apply zmod_not_isSquare_two_of_mod_eight_eq_five hp8
  refine ⟨s * r⁻¹, ?_⟩
  calc (2 : ZMod p) = ((d : ZMod p) + d) * (d : ZMod p)⁻¹ := by
        rw [show (d : ZMod p) + d = 2 * d by ring, mul_assoc, mul_inv_cancel₀ d.ne_zero, mul_one]
    _ = (s * s) * (r * r)⁻¹ := by rw [← hs, ← hr]
    _ = (s * r⁻¹) * (s * r⁻¹) := by rw [mul_inv]; ring

/-- **Lemma 8.7 (Explicit 2-descent spanning criterion)**: For a prime `p ≥ 5` with `p % 8 = 5`,
`d : (ZMod p)ˣ`, and `(t, w) ∈ C_d(𝔽_p)` with `t(t⁴ - 1) ≠ 0` and `w ≠ 0`, let
`T₁ = (d, 0)` and `Pᵢ = rsPointᵢ(t, w)`. Outside the single coset where both `-3 A₀(t)` and
`-3 A₋₁(t)` are squares in `𝔽_pˣ`, `{twoDescentMap T₁, twoDescentMap P₁, twoDescentMap P₂,
twoDescentMap P₃}` generates all of `𝔽₂ × 𝔽₂`. -/
theorem rs_twoDescent_spanning_of_mod_eight_eq_five (d : (ZMod p)ˣ) {t w : ZMod p}
    (ht : t * (t ^ 4 - 1) ≠ 0) (hw : w ≠ 0)
    (hcurve : (d : ZMod p) * w ^ 2 =
      eval t (rubinSilverbergCurve.g.map (Int.castRingHom (ZMod p))))
    (hnot_bad : ¬ (IsSquare (-3 * eval t (rsA0.map (Int.castRingHom (ZMod p)))) ∧
      IsSquare (-3 * eval t (rsAm1.map (Int.castRingHom (ZMod p)))))) :
    let hp2 : 2 < p := by omega
    let hp_ne2 : p ≠ 2 := by omega
    let h2 : (2 : ZMod p) ≠ 0 := two_ne_zero_zmod hp2.ne'
    let h3 : (3 : ZMod p) ≠ 0 := zmod_three_ne_zero (by omega)
    let _ : (cmCurve.twistCurve (d : ZMod p)).IsElliptic :=
      cmCurve_twist_isElliptic h2 d.ne_zero
    let T₁ : (cmCurve.twistCurve (d : ZMod p)).toAffine.Point :=
      .some (d : ZMod p) 0 (cmCurve_twist_nonsingular_T₁ h2 d.ne_zero)
    let P₁ := rsPoint₁ (d : ZMod p) h2 h3 ht hcurve
    let P₂ := rsPoint₂ (d : ZMod p) h2 h3 ht hcurve
    let P₃ := rsPoint₃ (d : ZMod p) h2 h3 ht hcurve
    AddSubgroup.closure
      { twoDescentMap p hp_ne2 d T₁, twoDescentMap p hp_ne2 d P₁,
        twoDescentMap p hp_ne2 d P₂, twoDescentMap p hp_ne2 d P₃ } = ⊤ := by
  intro hp2 hp_ne2 h2 h3 _ T₁ P₁ P₂ P₃
  have h4 : (4 : ZMod p) ≠ 0 := by rw [show (4 : ZMod p) = 2 * 2 by norm_num]; exact mul_ne_zero h2 h2
  have h6 : (6 : ZMod p) ≠ 0 := not_zero_of_two_three h2 h3
  have ht4 : t ^ 4 - 1 ≠ 0 := right_ne_zero_of_mul ht
  have ht2_p : t ^ 2 + 1 ≠ 0 := fun h => ht4 (by linear_combination (t ^ 2 - 1) * h)
  have ht2_m : t ^ 2 - 1 ≠ 0 := fun h => ht4 (by linear_combination (t ^ 2 + 1) * h)
  let A0 := eval t (rsA0.map (Int.castRingHom (ZMod p)))
  let A1 := eval t (rsA1.map (Int.castRingHom (ZMod p)))
  let Am1 := eval t (rsAm1.map (Int.castRingHom (ZMod p)))
  have hcurve_fac : (d : ZMod p) * w ^ 2 = 6 * A0 * A1 * Am1 := by
    have hfac := congrArg (eval t) (rs_g_map_eq_prod (1 : ZMod p))
    simp only [eval_mul, eval_C, one_mul, mul_one] at hfac
    rw [hcurve, hfac]
  have hprod_ne : 6 * A0 * A1 * Am1 ≠ 0 := by rw [← hcurve_fac]; exact mul_ne_zero d.ne_zero (pow_ne_zero 2 hw)
  have hA0_ne : A0 ≠ 0 := fun h0 => hprod_ne (by simp [h0])
  have hA1_ne : A1 ≠ 0 := fun h0 => hprod_ne (by simp [h0])
  have hAm1_ne : Am1 ≠ 0 := fun h0 => hprod_ne (by simp [h0])
  have hm3_ne : (-3 : ZMod p) ≠ 0 := neg_ne_zero.mpr h3
  have hm3d_ne : (-3 * (d : ZMod p)) ≠ 0 := mul_ne_zero hm3_ne d.ne_zero
  have hm1_bit : sqBit p (-1 : ZMod p) = 0 :=
    (sqBit_eq_zero_iff p _).mpr (zmod_isSquare_neg_one_of_mod_eight_eq_five hp8)
  have h2_bit : sqBit p (2 : ZMod p) = 1 :=
    (zmod2_cases _).resolve_left fun h0 =>
      zmod_not_isSquare_two_of_mod_eight_eq_five hp8 ((sqBit_eq_zero_iff p 2).mp h0)
  have hm2_bit : sqBit p (-2 : ZMod p) = 1 := by
    rw [show (-2 : ZMod p) = (-1) * 2 by ring, sqBit_mul hp_ne2 (neg_ne_zero.mpr one_ne_zero) h2,
      hm1_bit, h2_bit, zero_add]
  let a0 := sqBit p (-3 * (d : ZMod p) * A0)
  let a1 := sqBit p (-3 * (d : ZMod p) * A1)
  let am1 := sqBit p (-3 * (d : ZMod p) * Am1)
  have hm3dA0_ne : (-3 * (d : ZMod p) * A0) ≠ 0 := mul_ne_zero hm3d_ne hA0_ne
  have hm3dA1_ne : (-3 * (d : ZMod p) * A1) ≠ 0 := mul_ne_zero hm3d_ne hA1_ne
  have hm3dAm1_ne : (-3 * (d : ZMod p) * Am1) ≠ 0 := mul_ne_zero hm3d_ne hAm1_ne
  have hsum_bits : a0 + a1 + am1 = 1 := by
    have hprod_id : ((-3 * (d : ZMod p) * A0) * (-3 * (d : ZMod p) * A1) *
        (-3 * (d : ZMod p) * Am1)) * (2 : ZMod p) ^ 2 = (-2) * (3 * (d : ZMod p) ^ 2 * w) ^ 2 := by
      rw [show (3 * (d : ZMod p) ^ 2 * w) ^ 2 = 9 * (d : ZMod p) ^ 3 * ((d : ZMod p) * w ^ 2) by ring,
        hcurve_fac]; ring
    have hbit := congrArg (sqBit p) hprod_id
    rwa [sqBit_mul_sq hp_ne2 _ (mul_ne_zero (mul_ne_zero hm3dA0_ne hm3dA1_ne) hm3dAm1_ne) h2,
      sqBit_mul hp_ne2 (mul_ne_zero hm3dA0_ne hm3dA1_ne) hm3dAm1_ne,
      sqBit_mul hp_ne2 hm3dA0_ne hm3dA1_ne,
      sqBit_mul_sq hp_ne2 (-2) (neg_ne_zero.mpr h2) (mul_ne_zero (mul_ne_zero h3 (pow_ne_zero 2 d.ne_zero)) hw),
      hm2_bit] at hbit
  have hT₁_ne : twoDescentMap p hp_ne2 d T₁ ≠ 0 := cmCurve_twist_twoDescent_T₁_ne_zero hp5 hp8 d
  let x₁ : ZMod p := -(d : ZMod p) * ((t ^ 4 - 6 * t ^ 2 + 1) / (3 * (t ^ 2 + 1) ^ 2))
  let y₁ : ZMod p := 2 * (d : ZMod p) ^ 2 * w / (9 * (t ^ 2 + 1) ^ 3)
  let x₂ : ZMod p := -(d : ZMod p) * ((t ^ 4 + 6 * t ^ 2 + 1) / (3 * (t ^ 2 - 1) ^ 2))
  let y₂ : ZMod p := 2 * (d : ZMod p) ^ 2 * w / (9 * (t ^ 2 - 1) ^ 3)
  have hA0_eval : A0 = t ^ 4 - 6 * t ^ 2 + 1 := by simp [A0, rsA0]
  have hA1_eval : A1 = t ^ 4 + 1 := by simp [A1, rsA1]
  have hAm1_eval : Am1 = t ^ 4 + 6 * t ^ 2 + 1 := by simp [Am1, rsAm1]
  have hx₁_eq : x₁ = (-3 * (d : ZMod p) * A0) / (3 * (t ^ 2 + 1)) ^ 2 := by dsimp [x₁]; rw [hA0_eval]; field_simp [h3, ht2_p]
  have hx₁_sub_d : x₁ - (d : ZMod p) = (-4 / 3 : ZMod p) * d * A1 / (t ^ 2 + 1) ^ 2 := by dsimp [x₁]; rw [hA1_eval]; field_simp [h3, ht2_p]; ring
  have hx₁_add_d : x₁ + (d : ZMod p) = (2 / 3 : ZMod p) * d * Am1 / (t ^ 2 + 1) ^ 2 := by dsimp [x₁]; rw [hAm1_eval]; field_simp [h3, ht2_p]; ring
  have hx₂_eq : x₂ = (-3 * (d : ZMod p) * Am1) / (3 * (t ^ 2 - 1)) ^ 2 := by dsimp [x₂]; rw [hAm1_eval]; field_simp [h3, ht2_m]
  have hx₂_sub_d : x₂ - (d : ZMod p) = (-4 / 3 : ZMod p) * d * A1 / (t ^ 2 - 1) ^ 2 := by dsimp [x₂]; rw [hA1_eval]; field_simp [h3, ht2_m]; ring
  have hx₁_ne_d : x₁ ≠ d := sub_ne_zero.mp (by rw [hx₁_sub_d]; exact div_ne_zero (mul_ne_zero (mul_ne_zero (div_ne_zero (neg_ne_zero.mpr h4) h3) d.ne_zero) hA1_ne) (pow_ne_zero 2 ht2_p))
  have hx₂_ne_d : x₂ ≠ d := sub_ne_zero.mp (by rw [hx₂_sub_d]; exact div_ne_zero (mul_ne_zero (mul_ne_zero (div_ne_zero (neg_ne_zero.mpr h4) h3) d.ne_zero) hA1_ne) (pow_ne_zero 2 ht2_m))
  obtain ⟨hns₁, hP₁_some⟩ : ∃ hns₁, P₁ = WeierstrassCurve.Affine.Point.some x₁ y₁ hns₁ := ⟨_, rfl⟩
  obtain ⟨hns₂, hP₂_some⟩ : ∃ hns₂, P₂ = WeierstrassCurve.Affine.Point.some x₂ y₂ hns₂ := ⟨_, rfl⟩
  have h2T₁ : T₁ + T₁ = 0 := by rw [← two_nsmul]; exact (cmCurve_twist_twoTorsion_iff h2 d.ne_zero T₁).mpr (Or.inr (Or.inr (Or.inl rfl)))
  have hne0_of_x : ∀ {x y : ZMod p}
      {hns : (cmCurve.twistCurve (d : ZMod p)).toAffine.Nonsingular x y}
      {P : (cmCurve.twistCurve (d : ZMod p)).toAffine.Point} {c den : ZMod p},
      P = .some x y hns → c ≠ 0 → den ≠ 0 → x = c / den ^ 2 →
      sqBit p c = 1 → twoDescentMap p hp_ne2 d P ≠ 0 :=
    fun {x y hns P c den} hPsome hc hden hx hbit h0 => by
      rw [twoDescentMap_eq_zero_iff, hPsome, two_descent_cmCurve h2 d.ne_zero hns] at h0
      have hs := (sqBit_eq_zero_iff p x).mpr h0.1
      rw [hx, sqBit_div_sq hp_ne2 _ hc hden, hbit] at hs
      exact one_ne_zero hs
  have hP₁_ne_zero_of_a1 : a1 = 1 → twoDescentMap p hp_ne2 d P₁ ≠ 0 := fun ha1 h0 => by
    rw [twoDescentMap_eq_zero_iff, hP₁_some, two_descent_cmCurve h2 d.ne_zero hns₁] at h0
    have hid : (x₁ - (d : ZMod p)) * (3 * (t ^ 2 + 1)) ^ 2 = (-3 * (d : ZMod p) * A1) * 2 ^ 2 := by
      rw [hx₁_sub_d]; field_simp [h3, ht2_p]; ring
    have hs := (sqBit_eq_zero_iff p _).mpr (hid ▸ h0.2.1.mul (IsSquare.sq _))
    rw [sqBit_mul_sq hp_ne2 _ hm3dA1_ne h2] at hs
    exact one_ne_zero (ha1.symm.trans hs)
  have hP_ne_T₁_of_a1_zero : ∀ {x y : ZMod p}
      (hns : (cmCurve.twistCurve (d : ZMod p)).toAffine.Nonsingular x y)
      (P : (cmCurve.twistCurve (d : ZMod p)).toAffine.Point),
      P = .some x y hns → x ≠ (d : ZMod p) → ∀ {den : ZMod p}, den ≠ 0 →
      x - (d : ZMod p) = (-4 / 3 : ZMod p) * (d : ZMod p) * A1 / den ^ 2 →
      a1 = 0 → twoDescentMap p hp_ne2 d P ≠ twoDescentMap p hp_ne2 d T₁ :=
    fun {x _} hns P hPsome hxd {den} hden hx_sub ha1 heq => by
      have hsum0 : twoDescentMap p hp_ne2 d (P + T₁) = 0 := by
        rw [map_add, heq, ← map_add, h2T₁, map_zero]
      obtain ⟨y', h', hadd⟩ := cmCurve_twist_add_T₁_coord h2 d.ne_zero hns hxd
      have hadd' : P + T₁ = WeierstrassCurve.Affine.Point.some ((d : ZMod p) * (x + d) / (x - d)) y' h' := by
        rw [hPsome]; convert hadd
      rw [twoDescentMap_eq_zero_iff, hadd', two_descent_cmCurve h2 d.ne_zero h'] at hsum0
      have hid : ((d : ZMod p) * (x + d) / (x - d) - d) * (2 * A1) ^ 2 =
          (2 * (-3 * (d : ZMod p) * A1)) * den ^ 2 := by
        rw [show (d : ZMod p) * (x + d) / (x - d) - d = 2 * (d : ZMod p) ^ 2 / (x - d) by
          field_simp [sub_ne_zero.mpr hxd]; ring, hx_sub]
        field_simp [h2, h3, h4, hA1_ne, d.ne_zero, hden]; ring
      have hsq := (sqBit_eq_zero_iff p _).mpr (hid ▸ hsum0.2.1.mul (IsSquare.sq _))
      rw [sqBit_mul_sq hp_ne2 _ (mul_ne_zero h2 hm3dA1_ne) hden,
        sqBit_mul hp_ne2 h2 hm3dA1_ne, h2_bit] at hsq
      change 1 + a1 = 0 at hsq
      rw [ha1, add_zero] at hsq
      exact one_ne_zero hsq
  have hP₁_ne_T₁_of_a1_one : a1 = 1 →
      twoDescentMap p hp_ne2 d P₁ ≠ twoDescentMap p hp_ne2 d T₁ := fun ha1 heq => by
    have hsq_eq : ∀ {X : ZMod p} (hX : X ≠ 0),
        sqBit p (-3 * (d : ZMod p) * X) = sqBit p (d : ZMod p) → IsSquare (-3 * X) :=
      fun {X} hX hxd => (sqBit_eq_zero_iff p _).mp <| by
        have hmul := sqBit_mul hp_ne2 d.ne_zero (mul_ne_zero hm3_ne hX)
        rw [show (d : ZMod p) * (-3 * X) = -3 * d * X by ring, ← hxd] at hmul
        exact add_left_cancel (hmul.symm.trans (add_zero _).symm)
    have hnot_eq : ¬ (a0 = sqBit p (d : ZMod p) ∧ am1 = sqBit p (d : ZMod p)) :=
      fun ⟨h0d, hmd⟩ => hnot_bad ⟨hsq_eq hA0_ne h0d, hsq_eq hAm1_ne hmd⟩
    have ha0_eq : a0 = am1 := by
      rw [ha1] at hsum_bits
      rcases zmod2_cases a0 with h0 | h0 <;> rcases zmod2_cases am1 with m0 | m0 <;>
        simp_all [(by decide : (1 : ZMod 2) + 1 = 0)]
    have hd_am1 : sqBit p (d : ZMod p) + am1 = 1 := by
      rcases zmod2_cases (sqBit p (d : ZMod p)) with hd | hd <;>
        rcases zmod2_cases am1 with hm | hm <;>
        simp_all
    have hsum0 : twoDescentMap p hp_ne2 d (P₁ + T₁) = 0 := by
      rw [map_add, heq, ← map_add, h2T₁, map_zero]
    obtain ⟨y', h', hadd⟩ := cmCurve_twist_add_T₁_coord h2 d.ne_zero hns₁ hx₁_ne_d
    have hadd' : P₁ + T₁ = WeierstrassCurve.Affine.Point.some ((d : ZMod p) * (x₁ + d) / (x₁ - d)) y' h' := by
      rw [hP₁_some]; convert hadd
    rw [twoDescentMap_eq_zero_iff, hadd', two_descent_cmCurve h2 d.ne_zero h'] at hsum0
    have hid : ((d : ZMod p) * (x₁ + d) / (x₁ - d)) * (6 * (d : ZMod p) * A1) ^ 2 =
        (-2) * (d : ZMod p) * (-3 * (d : ZMod p) * Am1) * (-3 * (d : ZMod p) * A1) := by
      rw [hx₁_add_d, hx₁_sub_d]
      field_simp [h2, h3, h4, h6, hA1_ne, d.ne_zero, ht2_p]; ring
    have hm2_ne : (-2 : ZMod p) ≠ 0 := neg_ne_zero.mpr h2
    have hsq := (sqBit_eq_zero_iff p _).mpr (hid ▸ hsum0.1.mul (IsSquare.sq _))
    rw [sqBit_mul hp_ne2 (mul_ne_zero (mul_ne_zero hm2_ne d.ne_zero) hm3dAm1_ne) hm3dA1_ne,
      sqBit_mul hp_ne2 (mul_ne_zero hm2_ne d.ne_zero) hm3dAm1_ne,
      sqBit_mul hp_ne2 hm2_ne d.ne_zero, hm2_bit] at hsq
    change 1 + sqBit p (d : ZMod p) + am1 + a1 = 0 at hsq
    rw [add_assoc 1 (sqBit p (d : ZMod p)) am1, hd_am1, ha1] at hsq
    revert hsq; decide
  rcases zmod2_cases a1 with ha1 | ha1
  · rcases zmod2_cases a0 with ha0 | ha0
    · have ham1 : am1 = 1 := by rw [ha0, ha1] at hsum_bits; simpa using hsum_bits
      rw [eq_top_iff, ← zmod2_prod_closure_eq_top hT₁_ne (hne0_of_x hP₂_some hm3dAm1_ne (mul_ne_zero h3 ht2_m) hx₂_eq ham1)
        (hP_ne_T₁_of_a1_zero hns₂ P₂ hP₂_some hx₂_ne_d ht2_m hx₂_sub_d ha1).symm]
      exact AddSubgroup.closure_mono (by simp [Set.insert_subset_iff])
    · rw [eq_top_iff, ← zmod2_prod_closure_eq_top hT₁_ne (hne0_of_x hP₁_some hm3dA0_ne (mul_ne_zero h3 ht2_p) hx₁_eq ha0)
        (hP_ne_T₁_of_a1_zero hns₁ P₁ hP₁_some hx₁_ne_d ht2_p hx₁_sub_d ha1).symm]
      exact AddSubgroup.closure_mono (by simp [Set.insert_subset_iff])
  · rw [eq_top_iff, ← zmod2_prod_closure_eq_top hT₁_ne (hP₁_ne_zero_of_a1 ha1) (hP₁_ne_T₁_of_a1_one ha1).symm]
    exact AddSubgroup.closure_mono (by simp [Set.insert_subset_iff])

/-- **Lemma 8.7 (Coset characterization)**: For `p ≥ 5` with `p % 8 = 5`, there exist
`δ δ' : (ZMod p)ˣ` (explicitly `δ = δ' = -3`) such that for every `d : (ZMod p)ˣ` and every
`(t, w) ∈ C_d(𝔽_p)` with `t(t⁴ - 1) ≠ 0` and `w ≠ 0`, if the images of `T₁` and `rsPointᵢ` do
not span `𝔽₂ × 𝔽₂`, then `IsSquare ((δ : ZMod p) * A₀(t))` and
`IsSquare ((δ' : ZMod p) * A₋₁(t))`. -/
theorem rs_twoDescent_coset_criterion :
    let hp2 : 2 < p := by omega
    let hp_ne2 : p ≠ 2 := by omega
    let h2 : (2 : ZMod p) ≠ 0 := two_ne_zero_zmod hp2.ne'
    let h3 : (3 : ZMod p) ≠ 0 := zmod_three_ne_zero (by omega)
    ∃ δ δ' : (ZMod p)ˣ, ∀ (d : (ZMod p)ˣ) {t w : ZMod p}
      (ht : t * (t ^ 4 - 1) ≠ 0), w ≠ 0 →
      ∀ (hcurve : (d : ZMod p) * w ^ 2 =
        eval t (rubinSilverbergCurve.g.map (Int.castRingHom (ZMod p)))),
      let _ : (cmCurve.twistCurve (d : ZMod p)).IsElliptic :=
        cmCurve_twist_isElliptic h2 d.ne_zero
      let T₁ : (cmCurve.twistCurve (d : ZMod p)).toAffine.Point :=
        .some (d : ZMod p) 0 (cmCurve_twist_nonsingular_T₁ h2 d.ne_zero)
      AddSubgroup.closure
        { twoDescentMap p hp_ne2 d T₁,
          twoDescentMap p hp_ne2 d (rsPoint₁ (d : ZMod p) h2 h3 ht hcurve),
          twoDescentMap p hp_ne2 d (rsPoint₂ (d : ZMod p) h2 h3 ht hcurve),
          twoDescentMap p hp_ne2 d (rsPoint₃ (d : ZMod p) h2 h3 ht hcurve) } ≠ ⊤ →
      IsSquare ((δ : ZMod p) * eval t (rsA0.map (Int.castRingHom (ZMod p)))) ∧
      IsSquare ((δ' : ZMod p) * eval t (rsAm1.map (Int.castRingHom (ZMod p)))) := by
  intro hp2 hp_ne2 h2 h3
  let δ : (ZMod p)ˣ := Units.mk0 (-3 : ZMod p) (neg_ne_zero.mpr h3)
  refine ⟨δ, δ, fun d {t w} ht hw hcurve hne => ?_⟩
  change IsSquare ((-3 : ZMod p) * _) ∧ IsSquare ((-3 : ZMod p) * _)
  by_contra hnot
  exact hne (rs_twoDescent_spanning_of_mod_eight_eq_five hp5 hp8 d ht hw hcurve hnot)

end Lemma87ModEight

end Lemma87

section Lemma88

open TauCeti

section Lemma88PolyHelpers

variable {F₀ : Type*} [Field F₀]

/-- If `u : F₀` is not a square in a field `F₀` with `2 ≠ 0`, then `X ^ 2 - C u` is irreducible,
separable, and monic, and `u ≠ 0`. -/
lemma ne_zero_of_not_isSquare {u : F₀} (hnsq : ¬ IsSquare u) : u ≠ 0 :=
  fun h => hnsq (h ▸ IsSquare.zero)

lemma irreducible_X_sq_sub_C {u : F₀} (hnsq : ¬ IsSquare u) :
    Irreducible (Polynomial.X ^ 2 - Polynomial.C u) := by
  have hdeg2 : (Polynomial.X ^ 2 - Polynomial.C u).natDegree = 2 := by compute_degree!
  have hmon : (Polynomial.X ^ 2 - Polynomial.C u).Monic := Polynomial.monic_X_pow_sub_C u (by decide)
  refine ⟨fun hu => by have := Polynomial.natDegree_eq_zero_of_isUnit hu; omega, fun a b hab => ?_⟩
  have ha0 : a ≠ 0 := fun ha => hmon.ne_zero (by rw [hab, ha, zero_mul])
  have hb0 : b ≠ 0 := fun hb => hmon.ne_zero (by rw [hab, hb, mul_zero])
  have hsum : a.natDegree + b.natDegree = 2 := by rw [← Polynomial.natDegree_mul ha0 hb0, ← hab, hdeg2]
  have hunit_of_deg0 : ∀ p : F₀[X], p ≠ 0 → p.natDegree = 0 → IsUnit p := fun p hp hdp => by
    rw [Polynomial.eq_C_of_natDegree_eq_zero hdp]
    exact Polynomial.isUnit_C.mpr (Ne.isUnit fun hc => hp (by rw [Polynomial.eq_C_of_natDegree_eq_zero hdp, hc, map_zero]))
  have hno_deg1 : ∀ p : F₀[X], p.natDegree = 1 → ¬ p ∣ (Polynomial.X ^ 2 - Polynomial.C u) :=
    fun p hdp ⟨q, hq⟩ => by
      have hp_eq : p = Polynomial.C (p.coeff 1) * Polynomial.X + Polynomial.C (p.coeff 0) := by
        ext i; rcases i with _ | _ | i <;> simp [Polynomial.coeff_eq_zero_of_natDegree_lt, hdp]
      have hc1 : p.coeff 1 ≠ 0 := fun hc => by
        have hle : p.natDegree ≤ 0 := by rw [hp_eq, hc, map_zero, zero_mul, zero_add]; simp
        omega
      let x₀ : F₀ := -p.coeff 0 / p.coeff 1
      have hroot : Polynomial.eval x₀ p = 0 := by
        conv_lhs => rw [hp_eq]
        simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, x₀]
        field_simp [hc1]; ring
      have hroot2 := congrArg (Polynomial.eval x₀) hq
      simp only [Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C,
        Polynomial.eval_mul, hroot, zero_mul, sub_eq_zero] at hroot2
      exact hnsq ⟨x₀, by rw [← sq, hroot2]⟩
  rcases Nat.lt_trichotomy a.natDegree 1 with ha | ha | ha
  · exact Or.inl (hunit_of_deg0 a ha0 (by omega))
  · exact absurd ⟨b, hab⟩ (hno_deg1 a ha)
  · exact Or.inr (hunit_of_deg0 b hb0 (by omega))

/-- If `A` is squarefree of degree `≥ 1` and coprime to `B ≠ 0`, then `A * B` is not a square
in `RatFunc F₀`. -/
lemma not_isSquare_ratFunc_of_factor_mul {A B : F₀[X]}
    (hA_sf : Squarefree A) (hA_deg : 1 ≤ A.natDegree) (hcop : IsCoprime A B) :
    ¬ IsSquare (algebraMap F₀[X] (RatFunc F₀) (A * B)) := by
  rintro ⟨h0, hh⟩
  have hA0 : A ≠ 0 := hA_sf.ne_zero
  obtain ⟨q, hq_irr, hqA⟩ := WfDvdMonoid.exists_irreducible_factor
    (Polynomial.not_isUnit_of_natDegree_pos A hA_deg) hA0
  have hqB : ¬ q ∣ B := fun hB => hq_irr.not_isUnit <| by
    rcases hcop with ⟨u, v, huv⟩
    exact isUnit_of_dvd_one (huv ▸ dvd_add (dvd_mul_of_dvd_right hqA u) (dvd_mul_of_dvd_right hB v))
  have hB0 : B ≠ 0 := fun h => hqB (h ▸ dvd_zero q)
  let P := TauCeti.Place.adicOfIrreducible hq_irr
  have hord : P.ord (algebraMap F₀[X] (RatFunc F₀) (A * B)) = 1 := by
    rw [map_mul, P.ord_mul (RatFunc.algebraMap_ne_zero hA0) (RatFunc.algebraMap_ne_zero hB0),
      TauCeti.Place.ord_adicOfIrreducible_algebraMap_of_squarefree hq_irr hA_sf,
      TauCeti.Place.ord_adicOfIrreducible_algebraMap hq_irr,
      multiplicity_eq_zero_of_not_dvd hqB, Nat.cast_zero]
    simp [hqA]
  have hord_sq : P.ord (h0 * h0) = 2 * P.ord h0 := by rw [← sq, P.ord_pow]; simp
  rw [hh, hord_sq] at hord
  omega

lemma isCoprime_right_C (P : F₀[X]) {c : F₀} (hc : c ≠ 0) :
    IsCoprime P (Polynomial.C c) :=
  ⟨0, Polynomial.C c⁻¹, by rw [zero_mul, zero_add, ← Polynomial.C_mul, inv_mul_cancel₀ hc, map_one]⟩

end Lemma88PolyHelpers

lemma not_isSquare_rs_const_mul {p : ℕ} [Fact p.Prime] (hp5 : 5 ≤ p)
    (d : (ZMod p)ˣ) (κ : ZMod p) (hκ : κ ≠ 0) :
    let hp2 : 2 < p := by omega
    let h2 : (2 : ZMod p) ≠ 0 := two_ne_zero_zmod hp2.ne'
    let h3 : (3 : ZMod p) ≠ 0 := zmod_three_ne_zero (by omega)
    let gK := rubinSilverbergCurve.g.map (Int.castRingHom (ZMod p))
    let _ : Fact (Irreducible (twistCurvePoly (ZMod p) gK (d : ZMod p))) :=
      ⟨irreducible_twistCurvePoly_rubinSilverberg h2 h3 d.ne_zero⟩
    let F := HyperellipticField (ZMod p) gK (d : ZMod p)
    let A0 := rsA0.map (Int.castRingHom (ZMod p))
    let Am1 := rsAm1.map (Int.castRingHom (ZMod p))
    ¬ IsSquare (algebraMap (RatFunc (ZMod p)) F (algebraMap (ZMod p)[X] (RatFunc (ZMod p))
        (Polynomial.C κ * A0))) ∧
    ¬ IsSquare (algebraMap (RatFunc (ZMod p)) F (algebraMap (ZMod p)[X] (RatFunc (ZMod p))
        (Polynomial.C κ * Am1))) ∧
    ¬ IsSquare (algebraMap (RatFunc (ZMod p)) F (algebraMap (ZMod p)[X] (RatFunc (ZMod p))
        (Polynomial.C κ * (A0 * Am1)))) := by
  intro hp2 h2 h3 gK _ F A0 Am1
  let A1 := rsA1.map (Int.castRingHom (ZMod p))
  have h6 : (6 : ZMod p) ≠ 0 := not_zero_of_two_three h2 h3
  have hA0_sep := separable_rsA0 h2
  have hA1_sep := separable_rsA1 h2
  have hAm1_sep := separable_rsAm1 h2
  have hA0_deg : 1 ≤ A0.natDegree := by rw [natDegree_rsA0_map]; omega
  have hA1_deg : 1 ≤ A1.natDegree := by rw [natDegree_rsA1_map]; omega
  have hAm1_deg : 1 ≤ Am1.natDegree := by rw [natDegree_rsAm1_map]; omega
  have hgK_eq : Polynomial.C (d : ZMod p) * gK = Polynomial.C (6 * (d : ZMod p)) * A0 * A1 * Am1 :=
    rs_g_map_eq_prod (d : ZMod p)
  have hg_sf : Squarefree gK := squarefree_rubinSilverbergG_map h2 h3
  have hg_pos : 0 < gK.natDegree := by
    dsimp only [gK]; rw [rubinSilverbergCurve_g, rubinSilverbergG_map_natDegree h2 h3]; omega
  have hgen : ∀ (P : (ZMod p)[X]),
      (¬ IsSquare (algebraMap (ZMod p)[X] (RatFunc (ZMod p)) (Polynomial.C κ * P))) →
      (¬ IsSquare (algebraMap (ZMod p)[X] (RatFunc (ZMod p))
        ((Polynomial.C κ * P) * (Polynomial.C (d : ZMod p) * gK)))) →
      ¬ IsSquare (algebraMap (RatFunc (ZMod p)) F
        (algebraMap (ZMod p)[X] (RatFunc (ZMod p)) (Polynomial.C κ * P))) := by
    intro P h1 h2sq hF
    rw [isSquare_algebraMap_hyperellipticField_iff h2 hg_sf hg_pos d.ne_zero] at hF
    rcases hF with hrf | hrf
    · exact h1 hrf
    · apply h2sq
      have hdC : algebraMap (ZMod p) (RatFunc (ZMod p)) (d : ZMod p) =
          algebraMap (ZMod p)[X] (RatFunc (ZMod p)) (Polynomial.C (d : ZMod p)) := rfl
      rwa [hdC, ← map_mul, ← map_mul] at hrf
  have hsq_div : ∀ {Q R : (ZMod p)[X]}, R ≠ 0 → IsCoprime A1 Q →
      ((Polynomial.C κ * R) * (Polynomial.C (d : ZMod p) * gK) = (A1 * Q) * R ^ 2) →
      ¬ IsSquare (algebraMap (ZMod p)[X] (RatFunc (ZMod p))
        ((Polynomial.C κ * R) * (Polynomial.C (d : ZMod p) * gK))) := by
    rintro Q R hR hcop hid ⟨z, hz⟩
    apply not_isSquare_ratFunc_of_factor_mul hA1_sep.squarefree hA1_deg hcop
    refine ⟨z / algebraMap (ZMod p)[X] (RatFunc (ZMod p)) R, ?_⟩
    have hR_rf : algebraMap (ZMod p)[X] (RatFunc (ZMod p)) R ≠ 0 := RatFunc.algebraMap_ne_zero hR
    rw [← sq, div_pow, sq z, ← hz, hid]
    simp only [map_mul, map_pow]; field_simp [hR_rf]; ring
  have h6dk : (6 * (d : ZMod p) * κ) ≠ 0 := mul_ne_zero (mul_ne_zero h6 d.ne_zero) hκ
  refine ⟨hgen A0 ?_ ?_, hgen Am1 ?_ ?_, hgen (A0 * Am1) ?_ ?_⟩
  · rw [mul_comm]
    exact not_isSquare_ratFunc_of_factor_mul hA0_sep.squarefree hA0_deg (isCoprime_right_C A0 hκ)
  · exact hsq_div hA0_sep.ne_zero
      ((isCoprime_right_C A1 h6dk).mul_right (isCoprime_rsA1_rsAm1 h2 h3))
      (by rw [hgK_eq, Polynomial.C_mul, Polynomial.C_mul, Polynomial.C_mul]; ring)
  · rw [mul_comm]
    exact not_isSquare_ratFunc_of_factor_mul hAm1_sep.squarefree hAm1_deg (isCoprime_right_C Am1 hκ)
  · exact hsq_div hAm1_sep.ne_zero
      ((isCoprime_right_C A1 h6dk).mul_right (isCoprime_rsA0_rsA1 h2 h3).symm)
      (by rw [hgK_eq, Polynomial.C_mul, Polynomial.C_mul, Polynomial.C_mul]; ring)
  · rw [show Polynomial.C κ * (A0 * Am1) = A0 * (Polynomial.C κ * Am1) by ring]
    exact not_isSquare_ratFunc_of_factor_mul hA0_sep.squarefree hA0_deg
      ((isCoprime_right_C A0 hκ).mul_right (isCoprime_rsA0_rsAm1 h2 h3))
  · exact hsq_div (mul_ne_zero hA0_sep.ne_zero hAm1_sep.ne_zero)
      (isCoprime_right_C A1 h6dk)
      (by rw [hgK_eq, Polynomial.C_mul, Polynomial.C_mul, Polynomial.C_mul]; ring)

section AdjoinSqrt

variable {K₀ E' : Type*} [Field K₀] [Field E'] [Algebra K₀ E'] {u : K₀} {r : E'}
  (hr2 : r ^ 2 = algebraMap K₀ E' u)
include hr2

lemma adjoin_sqrt_isIntegral : IsIntegral K₀ r :=
  ⟨Polynomial.X ^ 2 - Polynomial.C u, Polynomial.monic_X_pow_sub_C u (by decide), by simp [hr2]⟩

section AdjoinSqrtNonSquare

variable (hnsq : ¬ IsSquare u)
include hnsq

/-- Every element of `K₀⟮r⟯` (where `r^2 = u` and `u` is a nonsquare in `K₀`) decomposes as
`a + b * r`, admits the `K₀`-automorphism `r ↦ -r`, has `finrank K₀ = 2`, and is Galois with
abelian Galois group. -/
lemma adjoin_sqrt_repr (z : IntermediateField.adjoin K₀ ({r} : Set E')) :
    ∃ a b : K₀, z = algebraMap K₀ _ a +
      algebraMap K₀ _ b * ⟨r, IntermediateField.subset_adjoin K₀ {r} (Set.mem_singleton r)⟩ := by
  have hmin : minpoly K₀ r = Polynomial.X ^ 2 - Polynomial.C u :=
    (minpoly.eq_of_irreducible_of_monic (irreducible_X_sq_sub_C hnsq)
      (by simp only [map_sub, map_pow, Polynomial.aeval_X, Polynomial.aeval_C, hr2, sub_self])
      (Polynomial.monic_X_pow_sub_C u (by decide))).symm
  let pb := IntermediateField.adjoin.powerBasis (adjoin_sqrt_isIntegral hr2)
  have hdim : pb.dim = 2 := by
    change (minpoly K₀ r).natDegree = 2; rw [hmin]; compute_degree!
  let i0 : Fin pb.dim := ⟨0, by omega⟩
  let i1 : Fin pb.dim := ⟨1, by omega⟩
  refine ⟨pb.basis.repr z i0, pb.basis.repr z i1, ?_⟩
  have hsum := (pb.basis.sum_repr z).symm
  have hfin2 : (∑ i : Fin pb.dim, pb.basis.repr z i • pb.basis i) =
      pb.basis.repr z i0 • pb.basis i0 + pb.basis.repr z i1 • pb.basis i1 := by
    rw [← Equiv.sum_comp (Fin.castOrderIso hdim |>.toEquiv).symm
      (fun i => pb.basis.repr z i • pb.basis i), Fin.sum_univ_two]; rfl
  rw [hfin2, pb.basis_eq_pow, pb.basis_eq_pow, pow_zero, pow_one, Algebra.smul_def,
    Algebra.smul_def, mul_one, IntermediateField.adjoin.powerBasis_gen] at hsum
  exact hsum

lemma adjoin_sqrt_neg_aeval :
    let pb := IntermediateField.adjoin.powerBasis (adjoin_sqrt_isIntegral hr2)
    let rL : IntermediateField.adjoin K₀ ({r} : Set E') :=
      ⟨r, IntermediateField.subset_adjoin K₀ {r} (Set.mem_singleton r)⟩
    Polynomial.aeval (-rL) (minpoly K₀ pb.gen) = 0 := by
  intro pb rL
  have hgen2 : pb.gen ^ 2 = algebraMap K₀ _ u := by ext; change r ^ 2 = algebraMap K₀ E' u; exact hr2
  have hmp : minpoly K₀ pb.gen = Polynomial.X ^ 2 - Polynomial.C u :=
    (minpoly.eq_of_irreducible_of_monic (irreducible_X_sq_sub_C hnsq)
      (by simp only [map_sub, map_pow, Polynomial.aeval_X, Polynomial.aeval_C, hgen2, sub_self])
      (Polynomial.monic_X_pow_sub_C u (by decide))).symm
  have hrL2 : rL ^ 2 = algebraMap K₀ _ u := by ext; simp [rL, hr2]
  simp only [hmp, map_sub, map_pow, Polynomial.aeval_X, Polynomial.aeval_C, neg_sq, hrL2, sub_self]

lemma adjoin_sqrt_lift_comp :
    let pb := IntermediateField.adjoin.powerBasis (adjoin_sqrt_isIntegral hr2)
    let rL : IntermediateField.adjoin K₀ ({r} : Set E') :=
      ⟨r, IntermediateField.subset_adjoin K₀ {r} (Set.mem_singleton r)⟩
    let f := pb.lift (-rL) (adjoin_sqrt_neg_aeval hr2 hnsq)
    f.comp f = AlgHom.id K₀ _ := by
  intro pb rL f
  apply pb.algHom_ext
  have hfgen : f rL = -rL := pb.lift_gen (-rL) (adjoin_sqrt_neg_aeval hr2 hnsq)
  change f (f rL) = rL
  rw [hfgen, map_neg, hfgen, neg_neg]

/-- The `K₀`-automorphism `r ↦ -r` of `K₀(r) / K₀` where `r² = u` and `u` is non-square in `K₀`
(nontrivial when `char K₀ ≠ 2`). -/
noncomputable def adjoinSqrtAut :
    IntermediateField.adjoin K₀ ({r} : Set E') ≃ₐ[K₀]
      IntermediateField.adjoin K₀ ({r} : Set E') :=
  let pb := IntermediateField.adjoin.powerBasis (adjoin_sqrt_isIntegral hr2)
  let rL : IntermediateField.adjoin K₀ ({r} : Set E') :=
    ⟨r, IntermediateField.subset_adjoin K₀ {r} (Set.mem_singleton r)⟩
  let f := pb.lift (-rL) (adjoin_sqrt_neg_aeval hr2 hnsq)
  AlgEquiv.ofAlgHom f f (adjoin_sqrt_lift_comp hr2 hnsq) (adjoin_sqrt_lift_comp hr2 hnsq)

lemma adjoinSqrtAut_gen :
    adjoinSqrtAut hr2 hnsq
        ⟨r, IntermediateField.subset_adjoin K₀ {r} (Set.mem_singleton r)⟩ =
      -⟨r, IntermediateField.subset_adjoin K₀ {r} (Set.mem_singleton r)⟩ := by
  let pb := IntermediateField.adjoin.powerBasis (adjoin_sqrt_isIntegral hr2)
  let rL : IntermediateField.adjoin K₀ ({r} : Set E') :=
    ⟨r, IntermediateField.subset_adjoin K₀ {r} (Set.mem_singleton r)⟩
  exact pb.lift_gen (-rL) (adjoin_sqrt_neg_aeval hr2 hnsq)

lemma adjoin_sqrt_galois_and_comm (h2 : (2 : K₀) ≠ 0) :
    IsGalois K₀ (IntermediateField.adjoin K₀ ({r} : Set E')) ∧
    ∀ g h : IntermediateField.adjoin K₀ ({r} : Set E') ≃ₐ[K₀]
        IntermediateField.adjoin K₀ ({r} : Set E'), g * h = h * g := by
  let L := IntermediateField.adjoin K₀ ({r} : Set E')
  let rL : L := ⟨r, IntermediateField.subset_adjoin K₀ {r} (Set.mem_singleton r)⟩
  have hrL2 : rL ^ 2 = algebraMap K₀ L u := Subtype.ext hr2
  have hgen : K₀⟮rL⟯ = ⊤ := eq_top_iff.mpr fun z _ => by
    obtain ⟨a, b, rfl⟩ := adjoin_sqrt_repr hr2 hnsq z
    exact add_mem (IntermediateField.algebraMap_mem _ _)
      (mul_mem (IntermediateField.algebraMap_mem _ _) (IntermediateField.mem_adjoin_simple_self K₀ rL))
  have hζ : IsPrimitiveRoot (-1 : K₀) 2 :=
    { pow_eq_one := neg_one_sq
      dvd_of_pow_eq_one := fun l hl => by
        by_contra hdvd
        have hpow : (-1 : K₀) ^ l = -1 := by
          rw [← Nat.div_add_mod l 2, pow_add, pow_mul, neg_one_sq, one_pow, one_mul,
            (by omega : l % 2 = 1), pow_one]
        exact h2 (by linear_combination hl.symm.trans hpow) }
  obtain ⟨g₀, hg₀⟩ := TauCeti.isCyclic_of_pow_eq_of_adjoin_eq_top hζ hrL2 hgen
  refine ⟨TauCeti.isGalois_of_pow_eq_of_adjoin_eq_top hζ hrL2 hgen, fun g h => ?_⟩
  obtain ⟨m, rfl⟩ := Subgroup.mem_zpowers_iff.mp (hg₀ g)
  obtain ⟨n, rfl⟩ := Subgroup.mem_zpowers_iff.mp (hg₀ h)
  rw [← zpow_add, add_comm, zpow_add]

end AdjoinSqrtNonSquare

end AdjoinSqrt

lemma adjoin_sqrt_isIntegrallyClosedIn {Fq K₀ E' : Type*}
    [Field Fq] [Field K₀] [Field E'] [Algebra Fq K₀] [Algebra K₀ E'] [Algebra Fq E']
    [IsScalarTower Fq K₀ E'] [IsIntegrallyClosedIn Fq K₀]
    (h2 : (2 : Fq) ≠ 0) {u : K₀} {r : E'} (hr2 : r ^ 2 = algebraMap K₀ E' u)
    (hnsq : ∀ c : Fq, c ≠ 0 → ¬ IsSquare (algebraMap Fq K₀ c * u)) :
    IsIntegrallyClosedIn Fq (IntermediateField.adjoin K₀ ({r} : Set E')) := by
  let L := IntermediateField.adjoin K₀ ({r} : Set E')
  let rL : L := ⟨r, IntermediateField.subset_adjoin K₀ {r} (Set.mem_singleton r)⟩
  have hu_nsq : ¬ IsSquare u := by simpa only [map_one, one_mul] using hnsq 1 one_ne_zero
  let σ : L ≃ₐ[K₀] L := adjoinSqrtAut hr2 hu_nsq
  have hσ_r : σ rL = -rL := adjoinSqrtAut_gen hr2 hu_nsq
  refine isIntegrallyClosedIn_iff.mpr ⟨(algebraMap Fq L).injective, fun {z} hz => ?_⟩
  obtain ⟨a, b, rfl⟩ := adjoin_sqrt_repr hr2 hu_nsq z
  have hσz : _root_.IsIntegral Fq (σ (algebraMap K₀ L a + algebraMap K₀ L b * rL)) :=
    hz.map (σ.restrictScalars Fq).toAlgHom
  have h_lift : ∀ {y : K₀}, _root_.IsIntegral Fq (algebraMap K₀ L y) → _root_.IsIntegral Fq y :=
    fun ⟨P, hPm, hPa⟩ => ⟨P, hPm, (algebraMap K₀ L).injective <| by
      rw [map_zero, Polynomial.hom_eval₂, ← IsScalarTower.algebraMap_eq Fq K₀ L]; exact hPa⟩
  have h_ic := (isIntegrallyClosedIn_iff (R := Fq) (A := K₀)).mp inferInstance
  have ha_int : _root_.IsIntegral Fq (2 * a) := h_lift <| by
    have heq : (algebraMap K₀ L a + algebraMap K₀ L b * rL) +
        σ (algebraMap K₀ L a + algebraMap K₀ L b * rL) = algebraMap K₀ L (2 * a) := by
      simp only [map_add, map_mul, map_ofNat, AlgEquiv.commutes, hσ_r]; ring
    exact heq ▸ hz.add hσz
  obtain ⟨c₁, hc₁⟩ := h_ic.2 ha_int
  have h2K₀ : (2 : K₀) ≠ 0 := by simpa only [map_ofNat] using (map_ne_zero (algebraMap Fq K₀)).mpr h2
  have ha_eq : a = algebraMap Fq K₀ (c₁ / 2) := by rw [map_div₀, map_ofNat, hc₁]; field_simp [h2K₀]
  have hrL2 : rL ^ 2 = algebraMap K₀ L u := by ext; simp [rL, hr2]
  have hb_int : _root_.IsIntegral Fq (4 * b ^ 2 * u) := h_lift <| by
    have heq : ((algebraMap K₀ L a + algebraMap K₀ L b * rL) -
        σ (algebraMap K₀ L a + algebraMap K₀ L b * rL)) ^ 2 = algebraMap K₀ L (4 * b ^ 2 * u) := by
      simp only [map_add, map_mul, AlgEquiv.commutes, hσ_r]
      rw [show (algebraMap K₀ L a + algebraMap K₀ L b * rL) - (algebraMap K₀ L a + algebraMap K₀ L b * -rL) =
          2 * algebraMap K₀ L b * rL by ring, mul_pow, mul_pow, hrL2]
      simp only [map_pow, map_ofNat]; ring
    exact heq ▸ (hz.sub hσz).pow 2
  obtain ⟨c₂, hc₂⟩ := h_ic.2 hb_int
  have hb0 : b = 0 := by
    by_contra hb_ne
    have h4K₀ : (4 : K₀) ≠ 0 := by rw [show (4 : K₀) = 2 * 2 by norm_num]; exact mul_ne_zero h2K₀ h2K₀
    by_cases hc₂0 : c₂ = 0
    · rw [hc₂0, map_zero] at hc₂
      exact hu_nsq (((mul_eq_zero.mp hc₂.symm).resolve_left (mul_ne_zero h4K₀ (pow_ne_zero 2 hb_ne))) ▸ IsSquare.zero)
    · apply hnsq c₂⁻¹ (inv_ne_zero hc₂0); refine ⟨(2 * b)⁻¹, ?_⟩
      rw [map_inv₀, hc₂, ← sq]; field_simp [h2K₀, h4K₀, hb_ne, ne_zero_of_not_isSquare hu_nsq]; ring
  rw [hb0, map_zero, zero_mul, add_zero, ha_eq, ← IsScalarTower.algebraMap_apply Fq K₀ L]
  exact ⟨c₁ / 2, rfl⟩

private lemma rs_genW_sq {K : Type*} [Field K] (gK : K[X]) (d : K)
    [Fact (Irreducible (twistCurvePoly K gK d))] :
    (HyperellipticField.genW K gK d) ^ 2 =
      algebraMap (RatFunc K) (HyperellipticField K gK d)
        (algebraMap K[X] (RatFunc K) (Polynomial.C d * gK)) :=
  HyperellipticField.genW_sq_eq_C_mul

lemma not_isSquare_in_adjoin_sqrt {Fq F₀ Ω : Type*} [Field Fq] [Field F₀] [Field Ω]
    [Algebra Fq F₀] [Algebra F₀ Ω]
    (h2 : (2 : Fq) ≠ 0) {u₁ u₂ : F₀} {r₁ : Ω} (hr₁2 : r₁ ^ 2 = algebraMap F₀ Ω u₁)
    (h₁ : ¬ IsSquare u₁) (h₂ : ¬ IsSquare u₂) (h₁₂ : ¬ IsSquare (u₁ * u₂)) :
    ¬ IsSquare (algebraMap F₀ ↥(IntermediateField.adjoin F₀ ({r₁} : Set Ω)) u₂) := by
  let L₁ := IntermediateField.adjoin F₀ ({r₁} : Set Ω)
  let r₁L : ↥L₁ := ⟨r₁, IntermediateField.subset_adjoin F₀ {r₁} (Set.mem_singleton r₁)⟩
  have hr₁L2 : r₁L ^ 2 = algebraMap F₀ ↥L₁ u₁ := Subtype.ext hr₁2
  have h2F₀ : (2 : F₀) ≠ 0 := by
    simpa only [map_ofNat] using (_root_.map_ne_zero (algebraMap Fq F₀)).mpr h2
  rintro ⟨z, hz⟩
  obtain ⟨a, b, hz_ab⟩ := adjoin_sqrt_repr hr₁2 h₁ z
  change z = algebraMap F₀ ↥L₁ a + algebraMap F₀ ↥L₁ b * r₁L at hz_ab
  have hz2 : algebraMap F₀ ↥L₁ (a ^ 2 + b ^ 2 * u₁) + algebraMap F₀ ↥L₁ (2 * a * b) * r₁L =
      algebraMap F₀ ↥L₁ u₂ := by
    calc algebraMap F₀ ↥L₁ (a ^ 2 + b ^ 2 * u₁) + algebraMap F₀ ↥L₁ (2 * a * b) * r₁L
        = (algebraMap F₀ ↥L₁ a + algebraMap F₀ ↥L₁ b * r₁L) ^ 2 := by
          rw [add_sq, mul_pow, hr₁L2]; simp only [map_add, map_mul, map_pow, map_ofNat]; ring
      _ = z * z := by rw [← hz_ab, sq]
      _ = algebraMap F₀ ↥L₁ u₂ := hz.symm
  have h2ab : 2 * a * b = 0 := by
    by_contra hne
    apply h₁
    refine ⟨(u₂ - a ^ 2 - b ^ 2 * u₁) / (2 * a * b), (algebraMap F₀ ↥L₁).injective ?_⟩
    rw [← sq, map_pow, ← hr₁L2]
    have hmul := mul_left_cancel₀ ((_root_.map_ne_zero (algebraMap F₀ ↥L₁)).mpr hne) (by
      rw [← map_mul, mul_div_cancel₀ _ hne]; simp only [map_sub, map_add] at hz2 ⊢; linear_combination hz2 :
      algebraMap F₀ ↥L₁ (2 * a * b) * r₁L = algebraMap F₀ ↥L₁ (2 * a * b) *
        algebraMap F₀ ↥L₁ ((u₂ - a ^ 2 - b ^ 2 * u₁) / (2 * a * b)))
    exact congrArg (· ^ 2) hmul
  rcases mul_eq_zero.mp h2ab with h2a | hb0
  · rw [(mul_eq_zero.mp h2a).resolve_left h2F₀] at hz2
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_add, mul_zero,
      zero_mul, map_zero, add_zero] at hz2
    have hbu : b ^ 2 * u₁ = u₂ := (algebraMap F₀ ↥L₁).injective hz2
    exact h₁₂ ⟨b * u₁, by rw [← hbu]; ring⟩
  · rw [hb0] at hz2
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_mul, add_zero,
      mul_zero, map_zero] at hz2
    exact h₂ ⟨a, by rw [← sq]; exact (algebraMap F₀ ↥L₁).injective hz2.symm⟩

lemma rs_adic_valuation_poly_le_one {Fq : Type*} [Field Fq] {q : Fq[X]} (hq_irr : Irreducible q)
    (P : Fq[X]) :
    (TauCeti.Place.adicOfIrreducible hq_irr).valuation
      (algebraMap Fq[X] (RatFunc Fq) P) ≤ 1 := by
  rw [← TauCeti.Place.mem_integers_iff, TauCeti.Place.mem_integers_iff_ord_nonneg,
    TauCeti.Place.ord_adicOfIrreducible_algebraMap hq_irr]
  exact Nat.cast_nonneg _

lemma rs_residue_eval_at_over_adic {Fq F : Type*} [Field Fq] [Field F] [Algebra Fq F]
    [Algebra (RatFunc Fq) F] [IsScalarTower Fq (RatFunc Fq) F]
    [Algebra.IsIntegral (RatFunc Fq) F]
    {t : Fq} {Q : TauCeti.Place Fq F}
    (hQ : Q.restrict Fq (RatFunc Fq) =
      TauCeti.Place.adicOfIrreducible (Polynomial.irreducible_X_sub_C t))
    (f : Fq[X]) :
    ∃ hmem : algebraMap (RatFunc Fq) F (algebraMap Fq[X] (RatFunc Fq) f) ∈ Q.integers,
      IsLocalRing.residue Q.integers
        ⟨algebraMap (RatFunc Fq) F (algebraMap Fq[X] (RatFunc Fq) f), hmem⟩ =
        algebraMap Fq Q.ResidueField (Polynomial.eval t f) := by
  have hq_irr := Polynomial.irreducible_X_sub_C t
  let P_t := TauCeti.Place.adicOfIrreducible hq_irr
  have hpoly_ord_nonneg : ∀ P : Fq[X], 0 ≤ P_t.ord (algebraMap Fq[X] (RatFunc Fq) P) := fun P => by
    rw [TauCeti.Place.ord_adicOfIrreducible_algebraMap hq_irr]; exact Nat.cast_nonneg _
  have hQ_mem : ∀ P : Fq[X],
      algebraMap (RatFunc Fq) F (algebraMap Fq[X] (RatFunc Fq) P) ∈ Q.integers := fun P => by
    rw [TauCeti.Place.mem_integers_iff_ord_nonneg,
      TauCeti.Place.ord_algebraMap_restrict Fq (RatFunc Fq) Q, hQ]
    exact mul_nonneg (Nat.cast_nonneg _) (hpoly_ord_nonneg P)
  refine ⟨hQ_mem f, ?_⟩
  let x_int : Q.integers :=
    ⟨algebraMap (RatFunc Fq) F (algebraMap Fq[X] (RatFunc Fq) f), hQ_mem f⟩
  let c_int : Q.integers := algebraMap Fq Q.integers (Polynomial.eval t f)
  have hsub_val : ((x_int - c_int : Q.integers) : F) =
      algebraMap (RatFunc Fq) F
        (algebraMap Fq[X] (RatFunc Fq) (f - Polynomial.C (Polynomial.eval t f))) := by
    have hc : ((c_int : Q.integers) : F) = algebraMap Fq F (Polynomial.eval t f) := by
      rw [← ValuationSubring.algebraMap_apply Q.integers c_int,
        ← IsScalarTower.algebraMap_apply Fq Q.integers F]
    change (x_int : F) - (c_int : F) = _
    rw [hc, IsScalarTower.algebraMap_apply Fq (RatFunc Fq) F,
      IsScalarTower.algebraMap_apply Fq Fq[X] (RatFunc Fq), Polynomial.algebraMap_eq,
      ← map_sub, ← map_sub]
  rcases Polynomial.dvd_iff_isRoot.mpr (by simp : Polynomial.IsRoot (f - Polynomial.C (Polynomial.eval t f)) t) with ⟨q₁, hq₁⟩
  change IsLocalRing.residue Q.integers x_int = _
  by_cases hq₁0 : q₁ = 0
  · have hxeq : x_int = c_int := Subtype.ext (sub_eq_zero.mp (by
      change ((x_int - c_int : Q.integers) : F) = 0
      rw [hsub_val, hq₁, hq₁0, mul_zero, map_zero, map_zero]))
    rw [hxeq]
    change algebraMap Q.integers Q.ResidueField (algebraMap Fq Q.integers (Polynomial.eval t f)) = _
    rw [← IsScalarTower.algebraMap_apply Fq Q.integers Q.ResidueField]
  · have hlin_ord : P_t.ord (algebraMap Fq[X] (RatFunc Fq) (Polynomial.X - Polynomial.C t)) = 1 :=
      (TauCeti.Place.isUniformizer_iff_ord_eq_one _).mp (TauCeti.Place.isUniformizer_adicOfIrreducible hq_irr)
    have hdiff_ord : 0 < P_t.ord
        (algebraMap Fq[X] (RatFunc Fq) (f - Polynomial.C (Polynomial.eval t f))) := by
      rw [hq₁, map_mul, P_t.ord_mul (RatFunc.algebraMap_ne_zero hq_irr.ne_zero)
        (RatFunc.algebraMap_ne_zero hq₁0), hlin_ord]
      have := hpoly_ord_nonneg q₁; omega
    have hQdiff_pos : 0 < Q.ord ((x_int - c_int : Q.integers) : F) := by
      rw [hsub_val, TauCeti.Place.ord_algebraMap_restrict Fq (RatFunc Fq) Q, hQ]
      exact mul_pos (Nat.cast_pos.mpr (TauCeti.Place.ramificationIdx_pos (RatFunc Fq) Q)) hdiff_ord
    have hres0 : IsLocalRing.residue Q.integers (x_int - c_int) = 0 :=
      (Q.residue_eq_zero_iff_valuation_lt_one).mpr ((Q.valuation_lt_one_iff_ord_pos (by
        rw [hsub_val]
        exact (_root_.map_ne_zero (algebraMap (RatFunc Fq) F)).mpr
          (RatFunc.algebraMap_ne_zero (by rw [hq₁]; exact mul_ne_zero hq_irr.ne_zero hq₁0)))).mpr hQdiff_pos)
    rw [_root_.map_sub, sub_eq_zero] at hres0
    rw [hres0]
    change algebraMap Q.integers Q.ResidueField (algebraMap Fq Q.integers (Polynomial.eval t f)) = _
    rw [← IsScalarTower.algebraMap_apply Fq Q.integers Q.ResidueField]

lemma quad_splitting_over_place {Fq F₀ E : Type*} [Field Fq] [Field F₀] [Field E]
    [Algebra Fq F₀] [Algebra Fq E] [Algebra F₀ E] [IsScalarTower Fq F₀ E]
    [FiniteDimensional F₀ E] (h2 : (2 : Fq) ≠ 0) (hfin2 : Module.finrank F₀ E = 2)
    (hF₀ : TauCeti.IsFunctionField Fq F₀) (P : TauCeti.Place Fq F₀)
    {y : E} (hy_gen : F₀⟮y⟯ = ⊤) {u : F₀} (hy2 : y ^ 2 = algebraMap F₀ E u)
    (hnsq : ¬ IsSquare u) (hu_mem : u ∈ P.integers) {α : Fq} (hα : α ≠ 0)
    (hres : IsLocalRing.residue P.integers ⟨u, hu_mem⟩ =
      algebraMap Fq P.ResidueField (α ^ 2)) :
    ∃ Q Q' : TauCeti.Place Fq E, Q ≠ Q' ∧
      Q.restrict Fq F₀ = P ∧ Q'.restrict Fq F₀ = P ∧
      TauCeti.Place.relativeDegree Fq F₀ Q = 1 ∧
      TauCeti.Place.relativeDegree Fq F₀ Q' = 1 := by
  have hE_ff : TauCeti.IsFunctionField Fq E := hF₀.finite_extension
  have : Algebra.IsIntegral F₀ E := Algebra.IsIntegral.of_finite F₀ E
  obtain ⟨Q, hQ⟩ := TauCeti.Place.restrict_surjective (k := Fq) (k' := Fq) (F := F₀) (F' := E) hE_ff P
  let e_top : ↥(F₀⟮y⟯) ≃ₐ[F₀] E := (IntermediateField.equivOfEq hy_gen).trans IntermediateField.topEquiv
  let yL : ↥(F₀⟮y⟯) := ⟨y, IntermediateField.mem_adjoin_simple_self F₀ y⟩
  let σ : E ≃ₐ[F₀] E := e_top.symm.trans ((adjoinSqrtAut hy2 hnsq).trans e_top)
  have hσy : σ y = -y := by
    have hsym : e_top.symm y = yL := e_top.symm_apply_eq.mpr rfl
    dsimp only [σ]
    rw [AlgEquiv.trans_apply, AlgEquiv.trans_apply, hsym, adjoinSqrtAut_gen hy2 hnsq, map_neg]; rfl
  have hσ_symm_y : σ.symm y = -y := σ.injective (by rw [AlgEquiv.apply_symm_apply, map_neg, hσy, neg_neg])
  let σFq : E ≃ₐ[Fq] E := σ.restrictScalars Fq
  let Q' : TauCeti.Place Fq E := Q.map σFq
  have hQ₁ : Q.restrict Fq F₀ = P := hQ
  have hQ' : Q'.restrict Fq F₀ = P := TauCeti.Place.integers_injective (SetLike.ext fun x => by
    rw [TauCeti.Place.mem_integers_restrict_iff, show Q' = Q.map σFq from rfl,
      TauCeti.Place.mem_integers_map_iff,
      show σFq.symm (algebraMap F₀ E x) = algebraMap F₀ E x from σ.symm.commutes x,
      ← TauCeti.Place.mem_integers_restrict_iff Fq F₀ Q x, hQ₁])
  have hy_mem : y ∈ Q.integers := by
    have hR : ∀ r : P.integers, algebraMap F₀ E (r : F₀) ∈ Q.integers := fun r =>
      (TauCeti.Place.mem_integers_restrict_iff Fq F₀ Q (r : F₀)).mp (hQ.symm ▸ r.2)
    refine Q.mem_integers_of_isIntegral hR ⟨Polynomial.X ^ 2 - Polynomial.C ⟨u, hu_mem⟩,
      Polynomial.monic_X_pow_sub_C _ (by decide), ?_⟩
    simp only [Polynomial.eval₂_sub, Polynomial.eval₂_X_pow, Polynomial.eval₂_C]
    exact sub_eq_zero.mpr hy2
  let αE : E := algebraMap Fq E α
  have hαE_mem : αE ∈ Q.integers := Q.algebraMap_mem_integers α
  have hval_sub_lt : P.valuation (u - algebraMap Fq F₀ (α ^ 2)) < 1 := by
    let uP : P.integers := ⟨u, hu_mem⟩
    let cP : P.integers := algebraMap Fq P.integers (α ^ 2)
    have hsub : ((uP - cP : P.integers) : F₀) = u - algebraMap Fq F₀ (α ^ 2) := by
      rw [← ValuationSubring.algebraMap_apply P.integers (uP - cP), _root_.map_sub,
        ← IsScalarTower.algebraMap_apply Fq P.integers F₀, ValuationSubring.algebraMap_apply]
    rw [← hsub, ← P.residue_eq_zero_iff_valuation_lt_one, _root_.map_sub, sub_eq_zero,
      show IsLocalRing.residue P.integers uP = algebraMap Fq P.ResidueField (α ^ 2) from hres]
    exact IsScalarTower.algebraMap_apply Fq P.integers P.ResidueField _
  have hdiff_ne0 : u - algebraMap Fq F₀ (α ^ 2) ≠ 0 := fun h0 => hnsq ⟨algebraMap Fq F₀ α, by
    rw [map_pow, sub_eq_zero] at h0; rw [← sq, h0]⟩
  have hprod_lt : Q.valuation (y - αE) * Q.valuation (y + αE) < 1 := by
    have hfact : (y - αE) * (y + αE) = algebraMap F₀ E (u - algebraMap Fq F₀ (α ^ 2)) := by
      dsimp only [αE]; rw [map_sub, ← hy2, IsScalarTower.algebraMap_apply Fq F₀ E, map_pow, map_pow]; ring
    rw [← map_mul, hfact]
    have hQ_pos : 0 < Q.ord (algebraMap F₀ E (u - algebraMap Fq F₀ (α ^ 2))) := by
      rw [TauCeti.Place.ord_algebraMap_restrict Fq F₀ Q, hQ₁]
      exact mul_pos (Nat.cast_pos.mpr (TauCeti.Place.ramificationIdx_pos F₀ Q))
        ((P.valuation_lt_one_iff_ord_pos hdiff_ne0).mp hval_sub_lt)
    exact (Q.valuation_lt_one_iff_ord_pos ((_root_.map_ne_zero (algebraMap F₀ E)).mpr hdiff_ne0)).mpr hQ_pos
  have hle_m : Q.valuation (y - αE) ≤ 1 := Q.mem_integers_iff.mp (sub_mem hy_mem hαE_mem)
  have hle_p : Q.valuation (y + αE) ≤ 1 := Q.mem_integers_iff.mp (add_mem hy_mem hαE_mem)
  have hor_lt : Q.valuation (y - αE) < 1 ∨ Q.valuation (y + αE) < 1 := by
    by_contra hnot; rw [not_or, not_lt, not_lt] at hnot
    rw [le_antisymm hle_m hnot.1, le_antisymm hle_p hnot.2, mul_one] at hprod_lt
    exact lt_irrefl 1 hprod_lt
  have h2α_val : Q.valuation ((y + αE) - (y - αE)) = 1 := by
    rw [show (y + αE) - (y - αE) = algebraMap Fq E (2 * α) by
      dsimp only [αE]; rw [map_mul, map_ofNat]; ring]
    exact Q.isTrivialOn.eq_one (2 * α) (mul_ne_zero h2 hα)
  have hnot_both : ¬ (Q.valuation (y - αE) < 1 ∧ Q.valuation (y + αE) < 1) := fun ⟨hm, hp⟩ => by
    have hle' := Q.valuation.map_add (y + αE) (-(y - αE))
    rw [← sub_eq_add_neg, h2α_val, Q.valuation.map_neg] at hle'
    exact (not_lt.mpr hle') (max_lt hp hm)
  have hQ_ne : Q ≠ Q' := by
    have hinv : ∀ e : Fq, σFq.symm (y + algebraMap Fq E e) = -(y - algebraMap Fq E e) := fun e => by
      change σ.symm (y + algebraMap Fq E e) = -(y - algebraMap Fq E e)
      rw [map_add, hσ_symm_y, IsScalarTower.algebraMap_apply Fq F₀ E, σ.symm.commutes]; ring
    intro hEq
    rcases hor_lt with hm_lt | hp_lt
    · have hp_eq1 : Q.valuation (y + αE) = 1 :=
        le_antisymm hle_p (not_lt.mp fun hp => hnot_both ⟨hm_lt, hp⟩)
      have hQ'_lt : Q'.valuation (y + αE) < 1 := by
        change (Q.map σFq).valuation (y + αE) < 1
        rwa [TauCeti.Place.valuation_map, hinv α, Valuation.map_neg]
      rw [← hEq, hp_eq1] at hQ'_lt; exact lt_irrefl 1 hQ'_lt
    · have hm_eq1 : Q.valuation (y - αE) = 1 :=
        le_antisymm hle_m (not_lt.mp fun hm => hnot_both ⟨hm, hp_lt⟩)
      have hQ'_lt : Q'.valuation (y - αE) < 1 := by
        change (Q.map σFq).valuation (y - αE) < 1
        rw [TauCeti.Place.valuation_map, sub_eq_add_neg, ← (algebraMap Fq E).map_neg α, hinv (-α),
          Q.valuation.map_neg, (algebraMap Fq E).map_neg, sub_neg_eq_add]
        exact hp_lt
      rw [← hEq, hm_eq1] at hQ'_lt; exact lt_irrefl 1 hQ'_lt
  let s : Finset (TauCeti.Place Fq E) := {Q, Q'}
  have hsum := TauCeti.Place.sum_ramificationIdx_mul_relativeDegree_le_finrank Fq F₀ P s (fun R hR => by
    simp only [s, Finset.mem_insert, Finset.mem_singleton] at hR
    rcases hR with rfl | rfl <;> assumption)
  rw [Finset.sum_pair hQ_ne, hfin2] at hsum
  have heQ := TauCeti.Place.ramificationIdx_pos F₀ Q
  have heQ' := TauCeti.Place.ramificationIdx_pos F₀ Q'
  have hfQ := TauCeti.Place.one_le_relativeDegree Fq F₀ Q
  have hfQ' := TauCeti.Place.one_le_relativeDegree Fq F₀ Q'
  exact ⟨Q, Q', hQ_ne, hQ, hQ', by nlinarith, by nlinarith⟩

private lemma sqrt_compositum_base {p : ℕ} [Fact p.Prime] (hp2 : 2 < p)
    {F : Type} [Field F] [Algebra (ZMod p) F]
    (hexF : IsIntegrallyClosedIn (ZMod p) F)
    (u₁ u₂ : F)
    (hnsq₁ : ∀ c : ZMod p, c ≠ 0 → ¬ IsSquare (algebraMap (ZMod p) F c * u₁))
    (hnsq₂ : ∀ c : ZMod p, c ≠ 0 → ¬ IsSquare (algebraMap (ZMod p) F c * u₂))
    (hnsq₁₂ : ∀ c : ZMod p, c ≠ 0 → ¬ IsSquare (algebraMap (ZMod p) F c * (u₁ * u₂))) :
    ∃ (Ω : Type) (_ : Field Ω) (_ : Algebra (ZMod p) Ω)
      (_ : Algebra F Ω) (_ : IsScalarTower (ZMod p) F Ω)
      (r₁ r₂ : Ω),
      IsIntegrallyClosedIn (ZMod p)
        ↥(IntermediateField.adjoin F ({r₁} : Set Ω) ⊔ IntermediateField.adjoin F ({r₂} : Set Ω)) ∧
      r₁ ^ 2 = algebraMap F Ω u₁ ∧
      r₂ ^ 2 = algebraMap F Ω u₂ ∧
      Module.finrank F ↥(IntermediateField.adjoin F ({r₁} : Set Ω)) = 2 ∧
      Module.finrank F ↥(IntermediateField.adjoin F ({r₂} : Set Ω)) = 2 ∧
      Module.finrank F
        ↥(IntermediateField.adjoin F ({r₁} : Set Ω) ⊔ IntermediateField.adjoin F ({r₂} : Set Ω)) = 4 := by
  have h2 : (2 : ZMod p) ≠ 0 := two_ne_zero_zmod hp2.ne'
  have hu₁_nsq : ¬ IsSquare u₁ := by simpa only [map_one, one_mul] using hnsq₁ 1 one_ne_zero
  have hu₂_nsq : ¬ IsSquare u₂ := by simpa only [map_one, one_mul] using hnsq₂ 1 one_ne_zero
  let p₁ : F[X] := Polynomial.X ^ 2 - Polynomial.C u₁
  have : Fact (Irreducible p₁) := ⟨irreducible_X_sq_sub_C hu₁_nsq⟩
  let X₁_field := AdjoinRoot p₁
  let r₁₀ : X₁_field := AdjoinRoot.root p₁
  have hr₁₀_sq : r₁₀ ^ 2 = algebraMap F X₁_field u₁ := by
    have h := AdjoinRoot.eval₂_root p₁
    simp only [p₁, Polynomial.eval₂_sub, Polynomial.eval₂_X_pow, Polynomial.eval₂_C] at h
    exact sub_eq_zero.mp h
  have hX₁_top : IntermediateField.adjoin F ({r₁₀} : Set X₁_field) = ⊤ := eq_top_iff.mpr fun z _ =>
    Algebra.adjoin_le (Set.singleton_subset_iff.mpr (IntermediateField.subset_adjoin F {r₁₀} rfl))
      (AdjoinRoot.adjoinRoot_eq_top (f := p₁) ▸ (trivial : z ∈ (⊤ : Subalgebra F X₁_field)))
  have hu₂_nsq_X₁ : ∀ c : ZMod p, c ≠ 0 →
      ¬ IsSquare (algebraMap (ZMod p) X₁_field c * algebraMap F X₁_field u₂) := fun c hc => by
    rw [IsScalarTower.algebraMap_apply (ZMod p) F X₁_field, ← map_mul]
    let e_top := (IntermediateField.equivOfEq hX₁_top).trans IntermediateField.topEquiv
    rintro ⟨z, hz⟩
    apply not_isSquare_in_adjoin_sqrt h2 hr₁₀_sq hu₁_nsq (hnsq₂ c hc) (by
      rw [show u₁ * (algebraMap (ZMod p) F c * u₂) = algebraMap (ZMod p) F c * (u₁ * u₂) by ring]
      exact hnsq₁₂ c hc)
    refine ⟨e_top.symm z, e_top.injective ?_⟩
    rw [show e_top (algebraMap F _ (algebraMap (ZMod p) F c * u₂)) = algebraMap F X₁_field _ from rfl,
      hz, map_mul, AlgEquiv.apply_symm_apply]
  let p₂ : X₁_field[X] := Polynomial.X ^ 2 - Polynomial.C (algebraMap F X₁_field u₂)
  have hp₂_nsq : ¬ IsSquare (algebraMap F X₁_field u₂) := by
    simpa only [map_one, one_mul] using hu₂_nsq_X₁ 1 one_ne_zero
  have : Fact (Irreducible p₂) := ⟨irreducible_X_sq_sub_C hp₂_nsq⟩
  let Ω := AdjoinRoot p₂
  let r₁ : Ω := algebraMap X₁_field Ω r₁₀
  let r₂ : Ω := AdjoinRoot.root p₂
  have hr₁_sq : r₁ ^ 2 = algebraMap F Ω u₁ := by
    dsimp only [r₁]; rw [← map_pow, hr₁₀_sq, IsScalarTower.algebraMap_apply F X₁_field Ω]
  have hr₂_sq : r₂ ^ 2 = algebraMap F Ω u₂ := by
    have h' := AdjoinRoot.eval₂_root p₂
    simp only [p₂, Polynomial.eval₂_sub, Polynomial.eval₂_X_pow, Polynomial.eval₂_C] at h'
    exact (sub_eq_zero.mp h').trans (IsScalarTower.algebraMap_apply F X₁_field Ω u₂).symm
  let X₁ : IntermediateField F Ω := IntermediateField.adjoin F ({r₁} : Set Ω)
  let X₂ : IntermediateField F Ω := IntermediateField.adjoin F ({r₂} : Set Ω)
  have hX₁_fin2 : Module.finrank F ↥X₁ = 2 :=
    TauCeti.IntermediateField.finrank_adjoin_simple_eq_two_of_not_isSquare hr₁_sq hu₁_nsq
  have hX₂_fin2 : Module.finrank F ↥X₂ = 2 :=
    TauCeti.IntermediateField.finrank_adjoin_simple_eq_two_of_not_isSquare hr₂_sq hu₂_nsq
  have hX₁_field_fin2 : Module.finrank F X₁_field = 2 := by
    have he := TauCeti.IntermediateField.finrank_adjoin_simple_eq_two_of_not_isSquare hr₁₀_sq hu₁_nsq
    rwa [hX₁_top, IntermediateField.finrank_top'] at he
  have htop₂ : IntermediateField.adjoin X₁_field ({r₂} : Set Ω) = ⊤ := eq_top_iff.mpr fun z _ =>
    Algebra.adjoin_le (Set.singleton_subset_iff.mpr (IntermediateField.subset_adjoin X₁_field {r₂} rfl))
      (AdjoinRoot.adjoinRoot_eq_top (f := p₂) ▸ (trivial : z ∈ (⊤ : Subalgebra X₁_field Ω)))
  have hΩ_X₁_fin2 : Module.finrank X₁_field Ω = 2 := by
    have he := TauCeti.IntermediateField.finrank_adjoin_simple_eq_two_of_not_isSquare
      (show r₂ ^ 2 = algebraMap X₁_field Ω (algebraMap F X₁_field u₂) by
        rw [hr₂_sq, IsScalarTower.algebraMap_apply F X₁_field Ω]) hp₂_nsq
    rwa [htop₂, IntermediateField.finrank_top'] at he
  have hΩ_fin4 : Module.finrank F Ω = 4 := by
    have : FiniteDimensional F X₁_field := Module.finite_of_finrank_pos (by rw [hX₁_field_fin2]; decide)
    have : FiniteDimensional X₁_field Ω := Module.finite_of_finrank_pos (by rw [hΩ_X₁_fin2]; decide)
    rw [← Module.finrank_mul_finrank F X₁_field Ω, hX₁_field_fin2, hΩ_X₁_fin2]
  have hW_top : X₁ ⊔ X₂ = ⊤ := by
    have hmem : ∀ z : Ω, z ∈ X₁ ⊔ X₂ := fun z => by
      have hz : z ∈ Algebra.adjoin X₁_field ({r₂} : Set Ω) := by
        rw [AdjoinRoot.adjoinRoot_eq_top (f := p₂)]; trivial
      induction hz using Algebra.adjoin_induction with
      | mem w hw =>
        rw [Set.mem_singleton_iff.mp hw]
        exact (le_sup_right : X₂ ≤ X₁ ⊔ X₂) (IntermediateField.subset_adjoin F {r₂} rfl)
      | algebraMap x =>
        let e_top := (IntermediateField.equivOfEq hX₁_top).trans IntermediateField.topEquiv
        obtain ⟨a, b, hx⟩ := adjoin_sqrt_repr hr₁₀_sq hu₁_nsq (e_top.symm x)
        have hx'' : x = algebraMap F X₁_field a + algebraMap F X₁_field b * r₁₀ := by
          have := congrArg e_top hx
          rwa [AlgEquiv.apply_symm_apply, map_add, map_mul, AlgEquiv.commutes, AlgEquiv.commutes] at this
        rw [hx'', map_add, map_mul, ← IsScalarTower.algebraMap_apply F X₁_field Ω,
          ← IsScalarTower.algebraMap_apply F X₁_field Ω]
        exact (le_sup_left : X₁ ≤ X₁ ⊔ X₂) (add_mem (IntermediateField.algebraMap_mem _ _)
          (mul_mem (IntermediateField.algebraMap_mem _ _) (IntermediateField.subset_adjoin F {r₁} rfl)))
      | add _ _ _ _ ih1 ih2 => exact add_mem ih1 ih2
      | mul _ _ _ _ ih1 ih2 => exact mul_mem ih1 ih2
    exact eq_top_iff.mpr fun z _ => hmem z
  have hW_fin4 : Module.finrank F ↥(X₁ ⊔ X₂) = 4 := by
    let eW := (IntermediateField.equivOfEq hW_top).trans IntermediateField.topEquiv
    rw [eW.toLinearEquiv.finrank_eq, hΩ_fin4]
  have hexX₁ : IsIntegrallyClosedIn (ZMod p) X₁_field :=
    isIntegrallyClosedIn_of_algEquiv
      (((IntermediateField.equivOfEq hX₁_top).trans IntermediateField.topEquiv).restrictScalars (ZMod p))
      (@adjoin_sqrt_isIntegrallyClosedIn (ZMod p) F X₁_field _ _ _ _ _ _
        (IsScalarTower.of_algebraMap_eq fun _ => rfl) hexF h2 u₁ r₁₀ hr₁₀_sq hnsq₁)
  have hexΩ : IsIntegrallyClosedIn (ZMod p) Ω :=
    isIntegrallyClosedIn_of_algEquiv
      (((IntermediateField.equivOfEq htop₂).trans IntermediateField.topEquiv).restrictScalars (ZMod p))
      (@adjoin_sqrt_isIntegrallyClosedIn (ZMod p) X₁_field Ω _ _ _ _ _ _
        (IsScalarTower.of_algebraMap_eq fun _ => rfl) hexX₁ h2 (algebraMap F X₁_field u₂) r₂
        (by rw [hr₂_sq, IsScalarTower.algebraMap_apply F X₁_field Ω]) hu₂_nsq_X₁)
  have hexW : IsIntegrallyClosedIn (ZMod p) ↥(X₁ ⊔ X₂) :=
    isIntegrallyClosedIn_of_algEquiv
      (((IntermediateField.equivOfEq hW_top).trans IntermediateField.topEquiv).restrictScalars (ZMod p)).symm
      hexΩ
  exact ⟨Ω, inferInstance, inferInstance, inferInstance, inferInstance, r₁, r₂,
    hexW, hr₁_sq, hr₂_sq, hX₁_fin2, hX₂_fin2, hW_fin4⟩

section RSFactorCover

variable {p : ℕ} [Fact p.Prime]

private lemma rsFactor_ord_eq_zero_at_infty (d : (ZMod p)ˣ) {gK : (ZMod p)[X]}
    [Fact (Irreducible (twistCurvePoly (ZMod p) gK (d : ZMod p)))]
    [Algebra.IsIntegral (RatFunc (ZMod p)) (HyperellipticField (ZMod p) gK (d : ZMod p))]
    (κ : (ZMod p)ˣ) {A : (ZMod p)[X]} (hA_deg : A.natDegree = 4)
    (Q : TauCeti.Place (ZMod p) (HyperellipticField (ZMod p) gK (d : ZMod p)))
    (hinf : Q.restrict (ZMod p) (RatFunc (ZMod p)) = TauCeti.Place.infty (ZMod p)) :
    ∃ s : HyperellipticField (ZMod p) gK (d : ZMod p),
      s ≠ 0 ∧ Q.ord (s ^ 2 * algebraMap (RatFunc (ZMod p)) _
        (algebraMap (ZMod p)[X] (RatFunc (ZMod p)) (Polynomial.C (κ : ZMod p) * A))) = 0 := by
  have : FiniteDimensional (RatFunc (ZMod p)) (HyperellipticField (ZMod p) gK (d : ZMod p)) :=
    HyperellipticField.finiteDimensional_ratFunc
  have hA_ne : A ≠ 0 := fun h0 => by rw [h0, Polynomial.natDegree_zero] at hA_deg; omega
  have hrf_ne : ∀ P : (ZMod p)[X], P ≠ 0 →
      algebraMap (RatFunc (ZMod p)) (HyperellipticField (ZMod p) gK (d : ZMod p))
        (algebraMap (ZMod p)[X] (RatFunc (ZMod p)) P) ≠ 0 :=
    fun P hP => (_root_.map_ne_zero (algebraMap (RatFunc (ZMod p)) _)).mpr (RatFunc.algebraMap_ne_zero hP)
  have hκ_ord : Q.ord (algebraMap (RatFunc (ZMod p)) (HyperellipticField (ZMod p) gK (d : ZMod p))
      (algebraMap (ZMod p)[X] (RatFunc (ZMod p)) (Polynomial.C (κ : ZMod p)))) = 0 :=
    Q.ord_algebraMap (κ : ZMod p)
  let tF : HyperellipticField (ZMod p) gK (d : ZMod p) := algebraMap (RatFunc (ZMod p)) _ RatFunc.X
  refine ⟨(tF ^ 2)⁻¹, inv_ne_zero (pow_ne_zero 2 ((_root_.map_ne_zero _).mpr RatFunc.X_ne_zero)), ?_⟩
  have hmul : ((tF ^ 2)⁻¹) ^ 2 * algebraMap (RatFunc (ZMod p)) _
      (algebraMap (ZMod p)[X] (RatFunc (ZMod p)) (Polynomial.C (κ : ZMod p) * A)) =
      algebraMap (RatFunc (ZMod p)) _
        (algebraMap (ZMod p)[X] (RatFunc (ZMod p)) (Polynomial.C (κ : ZMod p))) *
      algebraMap (RatFunc (ZMod p)) _
        (algebraMap (ZMod p)[X] (RatFunc (ZMod p)) A / RatFunc.X ^ 4) := by
    simpa only [tF, map_mul, map_inv₀, map_pow] using
      congrArg (algebraMap (RatFunc (ZMod p)) (HyperellipticField (ZMod p) gK (d : ZMod p))) (by
        rw [inv_pow, ← pow_mul, show 2 * 2 = 4 from rfl, map_mul, div_eq_mul_inv]; ring :
        ((RatFunc.X : RatFunc (ZMod p)) ^ 2)⁻¹ ^ 2 *
          algebraMap (ZMod p)[X] (RatFunc (ZMod p)) (Polynomial.C (κ : ZMod p) * A) =
          algebraMap (ZMod p)[X] (RatFunc (ZMod p)) (Polynomial.C (κ : ZMod p)) *
          (algebraMap (ZMod p)[X] (RatFunc (ZMod p)) A / RatFunc.X ^ 4))
  rw [hmul, Q.ord_mul (hrf_ne _ (Polynomial.C_ne_zero.mpr κ.ne_zero))
      ((_root_.map_ne_zero (algebraMap (RatFunc (ZMod p)) _)).mpr
        (div_ne_zero (RatFunc.algebraMap_ne_zero hA_ne) (pow_ne_zero 4 RatFunc.X_ne_zero))),
    hκ_ord, zero_add, TauCeti.Place.ord_algebraMap_restrict (ZMod p) (RatFunc (ZMod p)) Q, hinf,
    TauCeti.Place.ord_infty, RatFunc.intDegree_div (RatFunc.algebraMap_ne_zero hA_ne)
      (pow_ne_zero 4 RatFunc.X_ne_zero),
    RatFunc.intDegree_polynomial,
    show (RatFunc.X : RatFunc (ZMod p)) ^ 4 =
      algebraMap (ZMod p)[X] (RatFunc (ZMod p)) (Polynomial.X ^ 4) by rw [map_pow, RatFunc.algebraMap_X],
    RatFunc.intDegree_polynomial, Polynomial.natDegree_X_pow, hA_deg]
  simp

private lemma rs_quadratic_cover_placeFrob_eq_one (hp2 : 2 < p)
    (d δ : (ZMod p)ˣ) {gK A : (ZMod p)[X]}
    [Fact (Irreducible (twistCurvePoly (ZMod p) gK (d : ZMod p)))]
    [Algebra.IsIntegral (RatFunc (ZMod p)) (HyperellipticField (ZMod p) gK (d : ZMod p))]
    (hnsq : ∀ c : ZMod p, c ≠ 0 →
      ¬ IsSquare (algebraMap (RatFunc (ZMod p)) (HyperellipticField (ZMod p) gK (d : ZMod p))
        (algebraMap (ZMod p)[X] (RatFunc (ZMod p)) (Polynomial.C c * A))))
    {Ω : Type} [Field Ω] [Algebra (ZMod p) Ω]
    [Algebra (HyperellipticField (ZMod p) gK (d : ZMod p)) Ω]
    [IsScalarTower (ZMod p) (HyperellipticField (ZMod p) gK (d : ZMod p)) Ω]
    {X : IntermediateField (HyperellipticField (ZMod p) gK (d : ZMod p)) Ω}
    (hX : IsUnramifiedAbelianCover (ZMod p) (HyperellipticField (ZMod p) gK (d : ZMod p)) ↥X)
    {r : Ω} (hr_mem : r ∈ X)
    (hr_sq : r ^ 2 = algebraMap (HyperellipticField (ZMod p) gK (d : ZMod p)) Ω
      (algebraMap (RatFunc (ZMod p)) (HyperellipticField (ZMod p) gK (d : ZMod p))
        (algebraMap (ZMod p)[X] (RatFunc (ZMod p)) (Polynomial.C (δ : ZMod p) * A))))
    (hX_fin2 : Module.finrank (HyperellipticField (ZMod p) gK (d : ZMod p)) ↥X = 2)
    {t s : ZMod p} (hs0 : s ≠ 0)
    (hs_sq : s ^ 2 = Polynomial.eval t (Polynomial.C (δ : ZMod p) * A))
    {Q : TauCeti.Place (ZMod p) (HyperellipticField (ZMod p) gK (d : ZMod p))}
    (hQP : Q.restrict (ZMod p) (RatFunc (ZMod p)) =
      TauCeti.Place.adicOfIrreducible (Polynomial.irreducible_X_sub_C t)) :
    hX.placeFrob Q = 1 := by
  have h2 : (2 : ZMod p) ≠ 0 := two_ne_zero_zmod hp2.ne'
  let F := HyperellipticField (ZMod p) gK (d : ZMod p)
  have : FiniteDimensional F ↥X := hX.finiteDimensional
  have : Algebra.IsIntegral F ↥X := Algebra.IsIntegral.of_finite F ↥X
  let u : F := algebraMap (RatFunc (ZMod p)) F
    (algebraMap (ZMod p)[X] (RatFunc (ZMod p)) (Polynomial.C (δ : ZMod p) * A))
  let rX : ↥X := ⟨r, hr_mem⟩
  have hrX_sq : rX ^ 2 = algebraMap F ↥X u := Subtype.ext hr_sq
  have hrX_gen : F⟮rX⟯ = ⊤ := eq_top_iff.mpr fun z _ => by
    have hfin := TauCeti.IntermediateField.finrank_adjoin_simple_eq_two_of_not_isSquare hrX_sq
      (hnsq (δ : ZMod p) δ.ne_zero)
    have hsub : (F⟮rX⟯ : IntermediateField F ↥X).toSubmodule = ⊤ :=
      Submodule.eq_top_of_finrank_eq (by
        change Module.finrank F ↥(F⟮rX⟯) = Module.finrank F ↥X; rw [hfin, hX_fin2])
    exact (Submodule.eq_top_iff'.mp hsub z : z ∈ F⟮rX⟯)
  have hres := rs_residue_eval_at_over_adic (F := F) hQP (Polynomial.C (δ : ZMod p) * A)
  obtain ⟨P, -, -, hP_res, -, hP_rel, -⟩ :=
    quad_splitting_over_place h2 hX_fin2 hX.isFunctionField_base Q
      hrX_gen hrX_sq (hnsq (δ : ZMod p) δ.ne_zero) hres.1 hs0 (by rw [hres.2, hs_sq])
  have hord := hX.orderOf_placeFrob_eq_relativeDegree (Q := P)
  rw [hP_res, hP_rel] at hord
  exact orderOf_eq_one_iff.mp hord

section RSFactorCoverHP5

variable (hp5 : 5 ≤ p) (d : (ZMod p)ˣ) {gK : (ZMod p)[X]}
  [Fact (Irreducible (twistCurvePoly (ZMod p) gK (d : ZMod p)))]
include hp5

private lemma rsFactor_ord_eq_zero_at_dvd
    (κ : (ZMod p)ˣ) {A B C : (ZMod p)[X]}
    (hA_ne : A ≠ 0) (hB_ne : B ≠ 0) (hC_ne : C ≠ 0)
    (hg_fac : Polynomial.C (6 * (d : ZMod p)) * A * B * C = Polynomial.C (d : ZMod p) * gK)
    (Q : TauCeti.Place (ZMod p) (HyperellipticField (ZMod p) gK (d : ZMod p)))
    (hB0 : Q.ord (algebraMap (RatFunc (ZMod p)) (HyperellipticField (ZMod p) gK (d : ZMod p))
      (algebraMap (ZMod p)[X] (RatFunc (ZMod p)) B)) = 0)
    (hC0 : Q.ord (algebraMap (RatFunc (ZMod p)) (HyperellipticField (ZMod p) gK (d : ZMod p))
      (algebraMap (ZMod p)[X] (RatFunc (ZMod p)) C)) = 0) :
    ∃ s : HyperellipticField (ZMod p) gK (d : ZMod p),
      s ≠ 0 ∧ Q.ord (s ^ 2 * algebraMap (RatFunc (ZMod p)) _
        (algebraMap (ZMod p)[X] (RatFunc (ZMod p)) (Polynomial.C (κ : ZMod p) * A))) = 0 := by
  have h6d_ne : (6 * (d : ZMod p)) ≠ 0 :=
    mul_ne_zero (not_zero_of_two_three (two_ne_zero_zmod (by omega)) (zmod_three_ne_zero (by omega)))
      d.ne_zero
  let φ : (ZMod p)[X] →+* HyperellipticField (ZMod p) gK (d : ZMod p) :=
    (algebraMap (RatFunc (ZMod p)) (HyperellipticField (ZMod p) gK (d : ZMod p))).comp
      (algebraMap (ZMod p)[X] (RatFunc (ZMod p)))
  have hφ_ne : ∀ P : (ZMod p)[X], P ≠ 0 → φ P ≠ 0 := fun P hP =>
    (_root_.map_ne_zero (algebraMap (RatFunc (ZMod p)) _)).mpr (RatFunc.algebraMap_ne_zero hP)
  have hconst_ord : ∀ c : ZMod p, Q.ord (φ (Polynomial.C c)) = 0 := fun c => Q.ord_algebraMap c
  let w₀ := HyperellipticField.genW (ZMod p) gK (d : ZMod p)
  have hw₀ : w₀ ^ 2 = φ (Polynomial.C (d : ZMod p) * gK) := rs_genW_sq gK (d : ZMod p)
  have hg_ne0 : Polynomial.C (d : ZMod p) * gK ≠ 0 := by
    rw [← hg_fac]; exact mul_ne_zero (mul_ne_zero (mul_ne_zero (Polynomial.C_ne_zero.mpr h6d_ne) hA_ne) hB_ne) hC_ne
  have hw₀_ne : w₀ ≠ 0 := fun h0 => by rw [h0, sq, zero_mul] at hw₀; exact hφ_ne _ hg_ne0 hw₀.symm
  have hw₀_ord : Q.ord (w₀ ^ 2) = Q.ord (φ A) := by
    change Q.ord (φ B) = 0 at hB0; change Q.ord (φ C) = 0 at hC0
    rw [hw₀, ← hg_fac, map_mul, map_mul, map_mul,
      Q.ord_mul (mul_ne_zero (mul_ne_zero (hφ_ne _ (Polynomial.C_ne_zero.mpr h6d_ne))
          (hφ_ne _ hA_ne)) (hφ_ne _ hB_ne)) (hφ_ne _ hC_ne),
      Q.ord_mul (mul_ne_zero (hφ_ne _ (Polynomial.C_ne_zero.mpr h6d_ne))
          (hφ_ne _ hA_ne)) (hφ_ne _ hB_ne),
      Q.ord_mul (hφ_ne _ (Polynomial.C_ne_zero.mpr h6d_ne)) (hφ_ne _ hA_ne),
      hconst_ord, hB0, hC0, zero_add, add_zero, add_zero]
  refine ⟨w₀⁻¹, inv_ne_zero hw₀_ne, ?_⟩
  change Q.ord ((w₀⁻¹) ^ 2 * φ (Polynomial.C (κ : ZMod p) * A)) = 0
  rw [inv_pow, map_mul, Q.ord_mul (inv_ne_zero (pow_ne_zero 2 hw₀_ne))
      (mul_ne_zero (hφ_ne _ (Polynomial.C_ne_zero.mpr κ.ne_zero)) (hφ_ne _ hA_ne)),
    Q.ord_inv (w₀ ^ 2), hw₀_ord,
    Q.ord_mul (hφ_ne _ (Polynomial.C_ne_zero.mpr κ.ne_zero)) (hφ_ne _ hA_ne),
    hconst_ord, zero_add, neg_add_cancel]

lemma rsFactor_exists_mul_sq_ord_eq_zero
    (κ : (ZMod p)ˣ) {A B C : (ZMod p)[X]}
    (hA_deg : A.natDegree = 4) (hB_ne : B ≠ 0) (hC_ne : C ≠ 0)
    (hAB : IsCoprime A B) (hAC : IsCoprime A C)
    (hg_fac : Polynomial.C (6 * (d : ZMod p)) * A * B * C = Polynomial.C (d : ZMod p) * gK)
    (Q : TauCeti.Place (ZMod p) (HyperellipticField (ZMod p) gK (d : ZMod p))) :
    ∃ s : HyperellipticField (ZMod p) gK (d : ZMod p),
      s ≠ 0 ∧ Q.ord (s ^ 2 * algebraMap (RatFunc (ZMod p)) _
        (algebraMap (ZMod p)[X] (RatFunc (ZMod p)) (Polynomial.C (κ : ZMod p) * A))) = 0 := by
  have : FiniteDimensional (RatFunc (ZMod p)) (HyperellipticField (ZMod p) gK (d : ZMod p)) :=
    HyperellipticField.finiteDimensional_ratFunc
  have : Algebra.IsIntegral (RatFunc (ZMod p)) (HyperellipticField (ZMod p) gK (d : ZMod p)) :=
    Algebra.IsIntegral.of_finite (RatFunc (ZMod p)) _
  have hA_ne : A ≠ 0 := fun h0 => by rw [h0, Polynomial.natDegree_zero] at hA_deg; omega
  rcases TauCeti.Place.eq_infty_or_exists_eq_adicOfIrreducible (Q.restrict (ZMod p) (RatFunc (ZMod p))) with
      hinf | ⟨q, hq_irr, hQ₀⟩
  · exact rsFactor_ord_eq_zero_at_infty d κ hA_deg Q hinf
  · have hord_not_dvd : ∀ P : (ZMod p)[X], ¬ q ∣ P →
        Q.ord (algebraMap (RatFunc (ZMod p)) (HyperellipticField (ZMod p) gK (d : ZMod p))
          (algebraMap (ZMod p)[X] (RatFunc (ZMod p)) P)) = 0 := fun P hP => by
      rw [TauCeti.Place.ord_algebraMap_restrict (ZMod p) (RatFunc (ZMod p)) Q,
        hQ₀, TauCeti.Place.ord_adicOfIrreducible_algebraMap hq_irr,
        multiplicity_eq_zero_of_not_dvd hP, Nat.cast_zero, mul_zero]
    by_cases hqA : q ∣ A
    · have hnot : ∀ P : (ZMod p)[X], IsCoprime A P → ¬ q ∣ P := fun P ⟨u, v, huv⟩ hqP =>
        hq_irr.not_isUnit (isUnit_of_dvd_one (huv ▸ dvd_add (dvd_mul_of_dvd_right hqA u)
          (dvd_mul_of_dvd_right hqP v)))
      exact rsFactor_ord_eq_zero_at_dvd hp5 d κ hA_ne hB_ne hC_ne hg_fac Q
        (hord_not_dvd B (hnot B hAB)) (hord_not_dvd C (hnot C hAC))
    · refine ⟨1, one_ne_zero, ?_⟩
      have hrf_ne : ∀ P : (ZMod p)[X], P ≠ 0 →
          algebraMap (RatFunc (ZMod p)) (HyperellipticField (ZMod p) gK (d : ZMod p))
            (algebraMap (ZMod p)[X] (RatFunc (ZMod p)) P) ≠ 0 :=
        fun P hP => (_root_.map_ne_zero _).mpr (RatFunc.algebraMap_ne_zero hP)
      have hcF : algebraMap (RatFunc (ZMod p)) (HyperellipticField (ZMod p) gK (d : ZMod p))
          (algebraMap (ZMod p)[X] (RatFunc (ZMod p)) (Polynomial.C (κ : ZMod p))) =
          algebraMap (ZMod p) _ (κ : ZMod p) := rfl
      rw [one_pow, one_mul, map_mul, map_mul,
        Q.ord_mul (hrf_ne _ (Polynomial.C_ne_zero.mpr κ.ne_zero)) (hrf_ne _ hA_ne),
        hcF, Q.ord_algebraMap (κ : ZMod p), hord_not_dvd A hqA, add_zero]

lemma rsFactor_isUnramifiedAbelianCover
    (hg_sf : Squarefree gK) (hg_deg : 0 < gK.natDegree)
    {Ω : Type*} [Field Ω] [Algebra (ZMod p) Ω]
    [Algebra (HyperellipticField (ZMod p) gK (d : ZMod p)) Ω]
    [IsScalarTower (ZMod p) (HyperellipticField (ZMod p) gK (d : ZMod p)) Ω]
    (κ : (ZMod p)ˣ) {A B C : (ZMod p)[X]}
    (hA_deg : A.natDegree = 4) (hB_ne : B ≠ 0) (hC_ne : C ≠ 0)
    (hAB : IsCoprime A B) (hAC : IsCoprime A C)
    (hg_fac : Polynomial.C (6 * (d : ZMod p)) * A * B * C = Polynomial.C (d : ZMod p) * gK)
    (hnsq : ∀ c : ZMod p, c ≠ 0 →
      ¬ IsSquare (algebraMap (RatFunc (ZMod p)) (HyperellipticField (ZMod p) gK (d : ZMod p))
        (algebraMap (ZMod p)[X] (RatFunc (ZMod p)) (Polynomial.C c * A))))
    {r : Ω}
    (hr2 : r ^ 2 = algebraMap (HyperellipticField (ZMod p) gK (d : ZMod p)) Ω
      (algebraMap (RatFunc (ZMod p)) (HyperellipticField (ZMod p) gK (d : ZMod p))
        (algebraMap (ZMod p)[X] (RatFunc (ZMod p)) (Polynomial.C (κ : ZMod p) * A)))) :
    IsUnramifiedAbelianCover (ZMod p) (HyperellipticField (ZMod p) gK (d : ZMod p))
      ↥(IntermediateField.adjoin (HyperellipticField (ZMod p) gK (d : ZMod p)) ({r} : Set Ω)) := by
  have hp2 : 2 < p := by omega
  have h2 : (2 : ZMod p) ≠ 0 := two_ne_zero_zmod hp2.ne'
  let F := HyperellipticField (ZMod p) gK (d : ZMod p)
  let u : F := algebraMap (RatFunc (ZMod p)) F
    (algebraMap (ZMod p)[X] (RatFunc (ZMod p)) (Polynomial.C (κ : ZMod p) * A))
  let L := IntermediateField.adjoin F ({r} : Set Ω)
  have hu_nsq : ¬ IsSquare u := hnsq (κ : ZMod p) κ.ne_zero
  have hfin2 : Module.finrank F ↥L = 2 :=
    TauCeti.IntermediateField.finrank_adjoin_simple_eq_two_of_not_isSquare hr2 hu_nsq
  have hfinL : FiniteDimensional F ↥L := Module.finite_of_finrank_pos (by rw [hfin2]; decide)
  have hFF_F : TauCeti.IsFunctionField (ZMod p) F := HyperellipticField.isFunctionField
  have hFF_L : TauCeti.IsFunctionField (ZMod p) ↥L := hFF_F.finite_extension
  have hexF : IsIntegrallyClosedIn (ZMod p) F :=
    HyperellipticField.isIntegrallyClosedIn h2 hg_sf hg_deg d.ne_zero
  have hnsq_mul : ∀ c : ZMod p, c ≠ 0 → ¬ IsSquare (algebraMap (ZMod p) F c * u) := fun c hc => by
    rw [show algebraMap (ZMod p) F c * u = algebraMap (RatFunc (ZMod p)) F
        (algebraMap (ZMod p)[X] (RatFunc (ZMod p)) (Polynomial.C (c * (κ : ZMod p)) * A)) by
      have hcF : algebraMap (ZMod p) F c =
          algebraMap (RatFunc (ZMod p)) F (algebraMap (ZMod p)[X] (RatFunc (ZMod p)) (Polynomial.C c)) := rfl
      dsimp only [u]; rw [hcF, ← map_mul, ← map_mul, ← mul_assoc, ← Polynomial.C_mul]]
    exact hnsq (c * (κ : ZMod p)) (mul_ne_zero hc κ.ne_zero)
  have hexL : IsIntegrallyClosedIn (ZMod p) ↥L := adjoin_sqrt_isIntegrallyClosedIn h2 hr2 hnsq_mul
  have h2F : (2 : F) ≠ 0 := by
    simpa only [map_ofNat] using (_root_.map_ne_zero (algebraMap (ZMod p) F)).mpr h2
  have hgal_comm := adjoin_sqrt_galois_and_comm hr2 hu_nsq h2F
  have : Algebra.IsIntegral F ↥L := Algebra.IsIntegral.of_finite F ↥L
  have : IsGalois F ↥L := hgal_comm.1
  have : Algebra.IsSeparable F ↥L := IsGalois.to_isSeparable
  let rL : ↥L := ⟨r, IntermediateField.subset_adjoin F {r} (Set.mem_singleton r)⟩
  have hrL2 : rL ^ 2 = algebraMap F ↥L u := Subtype.ext hr2
  have hdiff : TauCeti.Divisor.different (ZMod p) ↥L hFF_F = 0 := by
    rw [TauCeti.Divisor.different_eq_zero_iff]
    intro P'
    obtain ⟨s, hs0, hs_ord⟩ :=
      rsFactor_exists_mul_sq_ord_eq_zero hp5 d κ hA_deg hB_ne hC_ne hAB hAC hg_fac (P'.restrict (ZMod p) F)
    let y' : ↥L := algebraMap F ↥L s * rL
    have hy'2 : y' ^ 2 = algebraMap F ↥L (s ^ 2 * u) := by simp only [y', mul_pow, ← map_pow, hrL2, map_mul]
    have hy'_gen : F⟮y'⟯ = ⊤ := eq_top_iff.mpr fun z _ => by
      obtain ⟨a, b, rfl⟩ := adjoin_sqrt_repr hr2 hu_nsq z
      have hr_mem : rL ∈ F⟮y'⟯ :=
        (show rL = algebraMap F ↥L s⁻¹ * y' by
          simp only [y', ← mul_assoc, ← map_mul, inv_mul_cancel₀ hs0, map_one, one_mul]) ▸
          mul_mem (IntermediateField.algebraMap_mem _ _) (IntermediateField.mem_adjoin_simple_self F y')
      exact add_mem (IntermediateField.algebraMap_mem _ _) (mul_mem (IntermediateField.algebraMap_mem _ _) hr_mem)
    exact TauCeti.Place.differentExponent_eq_zero_of_pow_eq_of_dvd_ord (ZMod p) F
      hy'_gen hy'2 (by simpa using h2) (by rw [hs_ord]; exact dvd_zero _)
  exact ⟨hFF_F, hFF_L, hexF, hexL, hfinL, hgal_comm.1, hgal_comm.2, hdiff⟩

private lemma rs_compositum_cover_data
    (δ δ' : (ZMod p)ˣ) {A0 A1 Am1 : (ZMod p)[X]}
    (hA0_deg : A0.natDegree = 4) (hAm1_deg : Am1.natDegree = 4)
    (hA1_ne : A1 ≠ 0) (hA0_ne : A0 ≠ 0) (hAm1_ne : Am1 ≠ 0)
    (hc01 : IsCoprime A0 A1) (hc0m : IsCoprime A0 Am1) (hc1m : IsCoprime A1 Am1)
    (hg_sf : Squarefree gK) (hg_pos : 0 < gK.natDegree) (hg_deg12 : gK.natDegree = 12)
    (hg_fac1 : Polynomial.C (6 * (d : ZMod p)) * A0 * A1 * Am1 = Polynomial.C (d : ZMod p) * gK)
    (hnsq₁ : ∀ c : ZMod p, c ≠ 0 →
      ¬ IsSquare (algebraMap (RatFunc (ZMod p)) (HyperellipticField (ZMod p) gK (d : ZMod p))
        (algebraMap (ZMod p)[X] (RatFunc (ZMod p)) (Polynomial.C c * A0))))
    (hnsq₂ : ∀ c : ZMod p, c ≠ 0 →
      ¬ IsSquare (algebraMap (RatFunc (ZMod p)) (HyperellipticField (ZMod p) gK (d : ZMod p))
        (algebraMap (ZMod p)[X] (RatFunc (ZMod p)) (Polynomial.C c * Am1))))
    (hnsq₁₂ : ∀ c : ZMod p, c ≠ 0 →
      ¬ IsSquare (algebraMap (RatFunc (ZMod p)) (HyperellipticField (ZMod p) gK (d : ZMod p))
        (algebraMap (ZMod p)[X] (RatFunc (ZMod p)) (Polynomial.C c * (A0 * Am1))))) :
    ∃ (Ω : Type) (_ : Field Ω) (_ : Algebra (ZMod p) Ω)
      (_ : Algebra (HyperellipticField (ZMod p) gK (d : ZMod p)) Ω)
      (_ : IsScalarTower (ZMod p) (HyperellipticField (ZMod p) gK (d : ZMod p)) Ω)
      (X₁ X₂ : IntermediateField (HyperellipticField (ZMod p) gK (d : ZMod p)) Ω)
      (_ : IsUnramifiedAbelianCover (ZMod p) (HyperellipticField (ZMod p) gK (d : ZMod p)) ↥X₁)
      (_ : IsUnramifiedAbelianCover (ZMod p) (HyperellipticField (ZMod p) gK (d : ZMod p)) ↥X₂)
      (_ : IsIntegrallyClosedIn (ZMod p) ↥(X₁ ⊔ X₂))
      (r₁ : Ω) (r₂ : Ω),
      r₁ ∈ X₁ ∧ r₂ ∈ X₂ ∧
      r₁ ^ 2 = algebraMap (HyperellipticField (ZMod p) gK (d : ZMod p)) Ω
        (algebraMap (RatFunc (ZMod p)) (HyperellipticField (ZMod p) gK (d : ZMod p))
          (algebraMap (ZMod p)[X] (RatFunc (ZMod p)) (Polynomial.C (δ : ZMod p) * A0))) ∧
      r₂ ^ 2 = algebraMap (HyperellipticField (ZMod p) gK (d : ZMod p)) Ω
        (algebraMap (RatFunc (ZMod p)) (HyperellipticField (ZMod p) gK (d : ZMod p))
          (algebraMap (ZMod p)[X] (RatFunc (ZMod p)) (Polynomial.C (δ' : ZMod p) * Am1))) ∧
      Module.finrank (HyperellipticField (ZMod p) gK (d : ZMod p)) ↥X₁ = 2 ∧
      Module.finrank (HyperellipticField (ZMod p) gK (d : ZMod p)) ↥X₂ = 2 ∧
      Nat.card (↥(X₁ ⊔ X₂) ≃ₐ[HyperellipticField (ZMod p) gK (d : ZMod p)] ↥(X₁ ⊔ X₂)) = 4 ∧
      TauCeti.genus (ZMod p) ↥(X₁ ⊔ X₂) = 17 := by
  have hp2 : 2 < p := by omega
  have h2 : (2 : ZMod p) ≠ 0 := two_ne_zero_zmod hp2.ne'
  let F := HyperellipticField (ZMod p) gK (d : ZMod p)
  have hg_fac2 : Polynomial.C (6 * (d : ZMod p)) * Am1 * A1 * A0 = Polynomial.C (d : ZMod p) * gK := by
    rw [← hg_fac1]; ring
  let u₁ : F := algebraMap (RatFunc (ZMod p)) F
    (algebraMap (ZMod p)[X] (RatFunc (ZMod p)) (Polynomial.C (δ : ZMod p) * A0))
  let u₂ : F := algebraMap (RatFunc (ZMod p)) F
    (algebraMap (ZMod p)[X] (RatFunc (ZMod p)) (Polynomial.C (δ' : ZMod p) * Am1))
  have hexF : IsIntegrallyClosedIn (ZMod p) F :=
    HyperellipticField.isIntegrallyClosedIn h2 hg_sf hg_pos d.ne_zero
  have hmul_c : ∀ (c : ZMod p) (P : (ZMod p)[X]),
      algebraMap (ZMod p) F c *
        algebraMap (RatFunc (ZMod p)) F (algebraMap (ZMod p)[X] (RatFunc (ZMod p)) P) =
      algebraMap (RatFunc (ZMod p)) F
        (algebraMap (ZMod p)[X] (RatFunc (ZMod p)) (Polynomial.C c * P)) := fun c P => by
    have hcF : algebraMap (ZMod p) F c =
        algebraMap (RatFunc (ZMod p)) F (algebraMap (ZMod p)[X] (RatFunc (ZMod p)) (Polynomial.C c)) := rfl
    rw [hcF, ← map_mul, ← map_mul]
  have hu₁_mul : ∀ c : ZMod p, c ≠ 0 → ¬ IsSquare (algebraMap (ZMod p) F c * u₁) := fun c hc => by
    rw [hmul_c, ← mul_assoc, ← Polynomial.C_mul]
    exact hnsq₁ (c * (δ : ZMod p)) (mul_ne_zero hc δ.ne_zero)
  have hu₂_mul : ∀ c : ZMod p, c ≠ 0 → ¬ IsSquare (algebraMap (ZMod p) F c * u₂) := fun c hc => by
    rw [hmul_c, ← mul_assoc, ← Polynomial.C_mul]
    exact hnsq₂ (c * (δ' : ZMod p)) (mul_ne_zero hc δ'.ne_zero)
  have hu₁₂_mul : ∀ c : ZMod p, c ≠ 0 → ¬ IsSquare (algebraMap (ZMod p) F c * (u₁ * u₂)) := fun c hc => by
    have heq : algebraMap (ZMod p) F c * (u₁ * u₂) = algebraMap (RatFunc (ZMod p)) F
        (algebraMap (ZMod p)[X] (RatFunc (ZMod p))
          (Polynomial.C (c * (δ : ZMod p) * (δ' : ZMod p)) * (A0 * Am1))) := by
      rw [show (algebraMap (ZMod p) F c : F) =
        algebraMap (RatFunc (ZMod p)) F (algebraMap (ZMod p)[X] (RatFunc (ZMod p)) (Polynomial.C c)) from rfl]
      dsimp only [u₁, u₂]; simp only [map_mul]; ring
    rw [heq]
    exact hnsq₁₂ (c * (δ : ZMod p) * (δ' : ZMod p)) (mul_ne_zero (mul_ne_zero hc δ.ne_zero) δ'.ne_zero)
  obtain ⟨Ω, instF, instAZ, instAF, instST, r₁, r₂, hexW, hr₁_sq, hr₂_sq,
      hX₁_fin2, hX₂_fin2, hW_fin4⟩ :=
    sqrt_compositum_base hp2 hexF u₁ u₂ hu₁_mul hu₂_mul hu₁₂_mul
  let X₁ : IntermediateField F Ω := IntermediateField.adjoin F ({r₁} : Set Ω)
  let X₂ : IntermediateField F Ω := IntermediateField.adjoin F ({r₂} : Set Ω)
  have hX₁ : IsUnramifiedAbelianCover (ZMod p) F ↥X₁ :=
    rsFactor_isUnramifiedAbelianCover hp5 d hg_sf hg_pos δ hA0_deg hA1_ne hAm1_ne hc01 hc0m hg_fac1
      hnsq₁ hr₁_sq
  have hX₂ : IsUnramifiedAbelianCover (ZMod p) F ↥X₂ :=
    rsFactor_isUnramifiedAbelianCover hp5 d hg_sf hg_pos δ' hAm1_deg hA1_ne hA0_ne hc1m.symm hc0m.symm
      hg_fac2 hnsq₂ hr₂_sq
  have hW : IsUnramifiedAbelianCover (ZMod p) F ↥(X₁ ⊔ X₂) := compositum_isUnramifiedAbelianCover hX₁ hX₂ hexW
  have hgenusF : TauCeti.genus (ZMod p) F = 5 := by rw [HyperellipticField.genus_eq h2 hg_sf hg_pos d.ne_zero, hg_deg12]
  have hcard_galW : Nat.card (↥(X₁ ⊔ X₂) ≃ₐ[F] ↥(X₁ ⊔ X₂)) = 4 := by rw [hW.card_gal_eq_finrank, hW_fin4]
  have hgenusW : TauCeti.genus (ZMod p) ↥(X₁ ⊔ X₂) = 17 := by
    have hhur := hW.hurwitz; rw [hcard_galW, hgenusF] at hhur; omega
  exact ⟨Ω, instF, instAZ, instAF, instST, X₁, X₂, hX₁, hX₂, hexW,
    r₁, r₂, IntermediateField.subset_adjoin F {r₁} rfl, IntermediateField.subset_adjoin F {r₂} rfl,
    hr₁_sq, hr₂_sq, hX₁_fin2, hX₂_fin2, hcard_galW, hgenusW⟩

private lemma rs_bad_coset_two_places
    (δ δ' : (ZMod p)ˣ) {A0 A1 Am1 : (ZMod p)[X]}
    [Algebra.IsIntegral (RatFunc (ZMod p)) (HyperellipticField (ZMod p) gK (d : ZMod p))]
    (hg_sf : Squarefree gK) (hg_pos : 0 < gK.natDegree)
    (hg_fac1 : Polynomial.C (6 * (d : ZMod p)) * A0 * A1 * Am1 = Polynomial.C (d : ZMod p) * gK)
    (hnsq₁ : ∀ c : ZMod p, c ≠ 0 →
      ¬ IsSquare (algebraMap (RatFunc (ZMod p)) (HyperellipticField (ZMod p) gK (d : ZMod p))
        (algebraMap (ZMod p)[X] (RatFunc (ZMod p)) (Polynomial.C c * A0))))
    (hnsq₂ : ∀ c : ZMod p, c ≠ 0 →
      ¬ IsSquare (algebraMap (RatFunc (ZMod p)) (HyperellipticField (ZMod p) gK (d : ZMod p))
        (algebraMap (ZMod p)[X] (RatFunc (ZMod p)) (Polynomial.C c * Am1))))
    {Ω : Type} [Field Ω] [Algebra (ZMod p) Ω]
    [Algebra (HyperellipticField (ZMod p) gK (d : ZMod p)) Ω]
    [IsScalarTower (ZMod p) (HyperellipticField (ZMod p) gK (d : ZMod p)) Ω]
    {X₁ X₂ : IntermediateField (HyperellipticField (ZMod p) gK (d : ZMod p)) Ω}
    (hX₁ : IsUnramifiedAbelianCover (ZMod p) (HyperellipticField (ZMod p) gK (d : ZMod p)) ↥X₁)
    (hX₂ : IsUnramifiedAbelianCover (ZMod p) (HyperellipticField (ZMod p) gK (d : ZMod p)) ↥X₂)
    (hexW : IsIntegrallyClosedIn (ZMod p) ↥(X₁ ⊔ X₂))
    {r₁ r₂ : Ω} (hr₁_mem : r₁ ∈ X₁) (hr₂_mem : r₂ ∈ X₂)
    (hr₁_sq : r₁ ^ 2 = algebraMap (HyperellipticField (ZMod p) gK (d : ZMod p)) Ω
      (algebraMap (RatFunc (ZMod p)) (HyperellipticField (ZMod p) gK (d : ZMod p))
        (algebraMap (ZMod p)[X] (RatFunc (ZMod p)) (Polynomial.C (δ : ZMod p) * A0))))
    (hr₂_sq : r₂ ^ 2 = algebraMap (HyperellipticField (ZMod p) gK (d : ZMod p)) Ω
      (algebraMap (RatFunc (ZMod p)) (HyperellipticField (ZMod p) gK (d : ZMod p))
        (algebraMap (ZMod p)[X] (RatFunc (ZMod p)) (Polynomial.C (δ' : ZMod p) * Am1))))
    (hX₁_fin2 : Module.finrank (HyperellipticField (ZMod p) gK (d : ZMod p)) ↥X₁ = 2)
    (hX₂_fin2 : Module.finrank (HyperellipticField (ZMod p) gK (d : ZMod p)) ↥X₂ = 2)
    (hF_fin2 : Module.finrank (RatFunc (ZMod p)) (HyperellipticField (ZMod p) gK (d : ZMod p)) = 2)
    (hW : IsUnramifiedAbelianCover (ZMod p) (HyperellipticField (ZMod p) gK (d : ZMod p)) ↥(X₁ ⊔ X₂))
    {t w s₁ s₂ : ZMod p} (hw0 : w ≠ 0) (hw_curve : (d : ZMod p) * w ^ 2 = Polynomial.eval t gK)
    (hs₁ : (δ : ZMod p) * Polynomial.eval t A0 = s₁ * s₁)
    (hs₂ : (δ' : ZMod p) * Polynomial.eval t Am1 = s₂ * s₂) :
    ∃ Qs : Fin 2 → {Q : TauCeti.Place (ZMod p) (HyperellipticField (ZMod p) gK (d : ZMod p)) //
      Q.degree = 1 ∧ Q.restrict (ZMod p) (RatFunc (ZMod p)) =
        TauCeti.Place.adicOfIrreducible (Polynomial.irreducible_X_sub_C t) ∧
      hW.placeFrob Q ∈ (⊥ : Subgroup
        (↥(X₁ ⊔ X₂) ≃ₐ[HyperellipticField (ZMod p) gK (d : ZMod p)] ↥(X₁ ⊔ X₂)))},
      Function.Injective (fun i => (Qs i).1) := by
  have hp2 : 2 < p := by omega
  have h2 : (2 : ZMod p) ≠ 0 := two_ne_zero_zmod hp2.ne'
  let F := HyperellipticField (ZMod p) gK (d : ZMod p)
  have : FiniteDimensional (RatFunc (ZMod p)) F := HyperellipticField.finiteDimensional_ratFunc
  have : FiniteDimensional F ↥X₁ := hX₁.finiteDimensional
  have : Algebra.IsIntegral F ↥X₁ := Algebra.IsIntegral.of_finite F ↥X₁
  have : FiniteDimensional F ↥X₂ := hX₂.finiteDimensional
  have : Algebra.IsIntegral F ↥X₂ := Algebra.IsIntegral.of_finite F ↥X₂
  let P_t := TauCeti.Place.adicOfIrreducible (Polynomial.irreducible_X_sub_C t)
  have hP_t_deg : P_t.degree = 1 := TauCeti.Place.degree_adicOfIrreducible_X_sub_C t
  have hP_t_trivial : P_t.restrict (ZMod p) (RatFunc (ZMod p)) = P_t :=
    TauCeti.Place.integers_injective (SetLike.ext fun x =>
      TauCeti.Place.mem_integers_restrict_iff (ZMod p) (RatFunc (ZMod p)) P_t x)
  let dw : ZMod p := (d : ZMod p) * w
  have hdw0 : dw ≠ 0 := mul_ne_zero d.ne_zero hw0
  have hdw_sq : dw ^ 2 = Polynomial.eval t (Polynomial.C (d : ZMod p) * gK) := by
    simp only [dw, Polynomial.eval_mul, Polynomial.eval_C]; rw [← hw_curve]; ring
  have hgK_res := rs_residue_eval_at_over_adic (F := RatFunc (ZMod p)) hP_t_trivial
    (Polynomial.C (d : ZMod p) * gK)
  let wF : F := HyperellipticField.genW (ZMod p) gK (d : ZMod p)
  have hdg_nsq : ¬ IsSquare (algebraMap (ZMod p)[X] (RatFunc (ZMod p)) (Polynomial.C (d : ZMod p) * gK)) := by
    rw [← mul_one (Polynomial.C (d : ZMod p) * gK)]
    exact not_isSquare_ratFunc_of_factor_mul (squarefree_C_mul hg_sf d.ne_zero)
      (by rw [Polynomial.natDegree_C_mul d.ne_zero]; exact hg_pos) isCoprime_one_right
  obtain ⟨Q₁, Q₂, hQ_ne, hQ₁, hQ₂, hrel₁, hrel₂⟩ :=
    quad_splitting_over_place h2 hF_fin2 (TauCeti.IsFunctionField.ratFunc (ZMod p)) P_t
      (HyperellipticField.adjoin_genW_eq_top (K := ZMod p) (gK := gK) (d := (d : ZMod p)))
      (rs_genW_sq gK (d : ZMod p)) hdg_nsq hgK_res.1 hdw0
      (by simpa only [Algebra.algebraMap_self, RingHom.id_apply, hdw_sq] using hgK_res.2)
  have hg_eval_ne0 : Polynomial.eval t gK ≠ 0 := by rw [← hw_curve]; exact mul_ne_zero d.ne_zero (pow_ne_zero 2 hw0)
  have heval_ne0 : ∀ (Q P : (ZMod p)[X]), Polynomial.C (6 * (d : ZMod p)) * Q * P =
      Polynomial.C (d : ZMod p) * gK → Polynomial.eval t Q ≠ 0 := fun Q P hfac h0 =>
    hg_eval_ne0 ((mul_eq_zero.mp (by
      rw [← Polynomial.eval_C (a := (d : ZMod p)), ← Polynomial.eval_mul, ← hfac]; simp [h0])).resolve_left d.ne_zero)
  have hs₁0 : s₁ ≠ 0 := fun h0 => mul_ne_zero δ.ne_zero
    (heval_ne0 A0 (A1 * Am1) (by rw [← hg_fac1]; ring)) (by rwa [h0, mul_zero] at hs₁)
  have hs₂0 : s₂ ≠ 0 := fun h0 => mul_ne_zero δ'.ne_zero
    (heval_ne0 Am1 (A0 * A1) (by rw [← hg_fac1]; ring)) (by rwa [h0, mul_zero] at hs₂)
  have hQ_frob : ∀ Q : TauCeti.Place (ZMod p) F, Q.restrict (ZMod p) (RatFunc (ZMod p)) = P_t →
      hW.placeFrob Q ∈ (⊥ : Subgroup (↥(X₁ ⊔ X₂) ≃ₐ[F] ↥(X₁ ⊔ X₂))) := fun Q hQP => by
    rw [Subgroup.mem_bot]
    have := hX₁.isGalois; have := hX₂.isGalois
    have hfrob₁ := rs_quadratic_cover_placeFrob_eq_one hp2 d δ hnsq₁ hX₁ hr₁_mem hr₁_sq hX₁_fin2
      hs₁0 (by simp only [Polynomial.eval_mul, Polynomial.eval_C, sq, ← hs₁]) hQP
    have hfrob₂ := rs_quadratic_cover_placeFrob_eq_one hp2 d δ' hnsq₂ hX₂ hr₂_mem hr₂_sq hX₂_fin2
      hs₂0 (by simp only [Polynomial.eval_mul, Polynomial.eval_C, sq, ← hs₂]) hQP
    have hprod := lemma_A_6_ii hX₁ hX₂ hexW Q
    rw [hfrob₁, hfrob₂] at hprod
    exact IntermediateField.restrictNormalHomSupProd_injective X₁ X₂ (hprod.trans (map_one _).symm)
  have hdeg₁ : Q₁.degree = 1 := by
    rw [TauCeti.Place.degree_eq_degree_restrict_mul_relativeDegree (ZMod p) (RatFunc (ZMod p)) Q₁, hQ₁, hP_t_deg, hrel₁, mul_one]
  have hdeg₂ : Q₂.degree = 1 := by
    rw [TauCeti.Place.degree_eq_degree_restrict_mul_relativeDegree (ZMod p) (RatFunc (ZMod p)) Q₂, hQ₂, hP_t_deg, hrel₂, mul_one]
  refine ⟨![⟨Q₁, hdeg₁, hQ₁, hQ_frob Q₁ hQ₁⟩, ⟨Q₂, hdeg₂, hQ₂, hQ_frob Q₂ hQ₂⟩], fun i j hij => ?_⟩
  fin_cases i <;> fin_cases j <;> first | rfl | exact absurd hij hQ_ne | exact absurd hij.symm hQ_ne

private lemma rs_bad_coset_card_le_aux
    (δ δ' : (ZMod p)ˣ) {A0 A1 Am1 : (ZMod p)[X]}
    (hA0_deg : A0.natDegree = 4) (hAm1_deg : Am1.natDegree = 4)
    (hA1_ne : A1 ≠ 0) (hA0_ne : A0 ≠ 0) (hAm1_ne : Am1 ≠ 0)
    (hc01 : IsCoprime A0 A1) (hc0m : IsCoprime A0 Am1) (hc1m : IsCoprime A1 Am1)
    (hg_sf : Squarefree gK) (hg_pos : 0 < gK.natDegree) (hg_deg12 : gK.natDegree = 12)
    (hg_fac1 : Polynomial.C (6 * (d : ZMod p)) * A0 * A1 * Am1 = Polynomial.C (d : ZMod p) * gK)
    (hnsq₁ : ∀ c : ZMod p, c ≠ 0 →
      ¬ IsSquare (algebraMap (RatFunc (ZMod p)) (HyperellipticField (ZMod p) gK (d : ZMod p))
        (algebraMap (ZMod p)[X] (RatFunc (ZMod p)) (Polynomial.C c * A0))))
    (hnsq₂ : ∀ c : ZMod p, c ≠ 0 →
      ¬ IsSquare (algebraMap (RatFunc (ZMod p)) (HyperellipticField (ZMod p) gK (d : ZMod p))
        (algebraMap (ZMod p)[X] (RatFunc (ZMod p)) (Polynomial.C c * Am1))))
    (hnsq₁₂ : ∀ c : ZMod p, c ≠ 0 →
      ¬ IsSquare (algebraMap (RatFunc (ZMod p)) (HyperellipticField (ZMod p) gK (d : ZMod p))
        (algebraMap (ZMod p)[X] (RatFunc (ZMod p)) (Polynomial.C c * (A0 * Am1))))) :
    let S := Finset.univ.filter (fun t : ZMod p =>
      (∃ w : ZMod p, w ≠ 0 ∧ (d : ZMod p) * w ^ 2 = Polynomial.eval t gK) ∧
      IsSquare ((δ : ZMod p) * Polynomial.eval t A0) ∧
      IsSquare ((δ' : ZMod p) * Polynomial.eval t Am1))
    (S.card : ℝ) ≤ ((p : ℝ) + 1) / 8 + (17 / 4 : ℝ) * Real.sqrt p := by
  intro S
  classical
  let F := HyperellipticField (ZMod p) gK (d : ZMod p)
  obtain ⟨Ω, instF, instAZ, instAF, instST, X₁, X₂, hX₁, hX₂, hexW, r₁, r₂, hr₁_mem, hr₂_mem,
      hr₁_sq, hr₂_sq, hX₁_fin2, hX₂_fin2, hcard_galW, hgenusW⟩ :=
    rs_compositum_cover_data hp5 d δ δ' hA0_deg hAm1_deg hA1_ne hA0_ne hAm1_ne hc01 hc0m hc1m
      hg_sf hg_pos hg_deg12 hg_fac1 hnsq₁ hnsq₂ hnsq₁₂
  have hW : IsUnramifiedAbelianCover (ZMod p) F ↥(X₁ ⊔ X₂) :=
    compositum_isUnramifiedAbelianCover hX₁ hX₂ hexW
  have hhw_upper : (cardDegOnePlaces (ZMod p) ↥(X₁ ⊔ X₂) : ℝ) ≤
      (p : ℝ) + 1 + 34 * Real.sqrt p := by
    have hle := (abs_sub_le_iff.mp (hasse_weil_bound hW.isFunctionField_cover hW.isIntegrallyClosed_cover)).1
    rw [Nat.card_eq_fintype_card, ZMod.card p, hgenusW] at hle
    norm_num at hle; linarith
  have hfix_bot : IntermediateField.fixedField (⊥ : Subgroup (↥(X₁ ⊔ X₂) ≃ₐ[F] ↥(X₁ ⊔ X₂))) = ⊤ := by
    ext x; simp
  let e_bot : ↥(IntermediateField.fixedField (⊥ : Subgroup (↥(X₁ ⊔ X₂) ≃ₐ[F] ↥(X₁ ⊔ X₂)))) ≃ₐ[ZMod p]
      ↥(X₁ ⊔ X₂) :=
    ((IntermediateField.equivOfEq hfix_bot).trans IntermediateField.topEquiv).restrictScalars (ZMod p)
  have hcard_W_eq : cardDegOnePlaces (ZMod p) ↥(X₁ ⊔ X₂) =
      4 * Nat.card {Q : TauCeti.Place (ZMod p) F //
        Q.degree = 1 ∧ hW.placeFrob Q ∈ (⊥ : Subgroup (↥(X₁ ⊔ X₂) ≃ₐ[F] ↥(X₁ ⊔ X₂)))} := by
    rw [← cardDegOnePlaces_congr e_bot, cardDegOnePlaces_fixedField_eq hW ⊥,
      Subgroup.index_bot, hcard_galW]
  have : FiniteDimensional (RatFunc (ZMod p)) F := HyperellipticField.finiteDimensional_ratFunc
  have : Algebra.IsIntegral (RatFunc (ZMod p)) F := Algebra.IsIntegral.of_finite (RatFunc (ZMod p)) F
  have hF_fin2 : Module.finrank (RatFunc (ZMod p)) F = 2 := by
    have hnsq_tw : ¬ IsSquare (algebraMap (ZMod p)[X] (RatFunc (ZMod p))
        (Polynomial.C (d : ZMod p) * gK)) := by
      rw [← mul_one (Polynomial.C (d : ZMod p) * gK)]
      exact not_isSquare_ratFunc_of_factor_mul (squarefree_C_mul hg_sf d.ne_zero)
        (by rw [Polynomial.natDegree_C_mul d.ne_zero]; exact hg_pos) isCoprime_one_right
    have he := TauCeti.IntermediateField.finrank_adjoin_simple_eq_two_of_not_isSquare
      (rs_genW_sq gK (d : ZMod p)) hnsq_tw
    rwa [HyperellipticField.adjoin_genW_eq_top (K := ZMod p) (gK := gK) (d := (d : ZMod p)),
      IntermediateField.finrank_top'] at he
  have ht_places : ∀ t : S, ∃ Qs : Fin 2 → {Q : TauCeti.Place (ZMod p) F //
      Q.degree = 1 ∧ Q.restrict (ZMod p) (RatFunc (ZMod p)) =
        TauCeti.Place.adicOfIrreducible (Polynomial.irreducible_X_sub_C t.1) ∧
      hW.placeFrob Q ∈ (⊥ : Subgroup (↥(X₁ ⊔ X₂) ≃ₐ[F] ↥(X₁ ⊔ X₂)))},
      Function.Injective (fun i => (Qs i).1) := fun t => by
    obtain ⟨⟨w, hw0, hw_curve⟩, ⟨s₁, hs₁⟩, ⟨s₂, hs₂⟩⟩ := (Finset.mem_filter.mp t.2).2
    exact rs_bad_coset_two_places hp5 d δ δ' hg_sf hg_pos hg_fac1 hnsq₁ hnsq₂
      hX₁ hX₂ hexW hr₁_mem hr₂_mem hr₁_sq hr₂_sq hX₁_fin2 hX₂_fin2 hF_fin2 hW
      hw0 hw_curve hs₁ hs₂
  choose Qs hQs_inj using ht_places
  let f_emb : (S × Fin 2) → {Q : TauCeti.Place (ZMod p) F //
      Q.degree = 1 ∧ hW.placeFrob Q ∈ (⊥ : Subgroup (↥(X₁ ⊔ X₂) ≃ₐ[F] ↥(X₁ ⊔ X₂)))} :=
    fun ⟨t, i⟩ => ⟨(Qs t i).1, (Qs t i).2.1, (Qs t i).2.2.2⟩
  have hf_inj : Function.Injective f_emb := fun ⟨t₁, i₁⟩ ⟨t₂, i₂⟩ heq => by
    have hQeq : (Qs t₁ i₁).1 = (Qs t₂ i₂).1 := congrArg Subtype.val heq
    have hPeq : TauCeti.Place.adicOfIrreducible (Polynomial.irreducible_X_sub_C t₁.1) =
        TauCeti.Place.adicOfIrreducible (Polynomial.irreducible_X_sub_C t₂.1) :=
      (Qs t₁ i₁).2.2.1.symm.trans (hQeq ▸ (Qs t₂ i₂).2.2.1)
    have ht_eq : t₁ = t₂ := Subtype.ext (TauCeti.Place.adicOfIrreducible_X_sub_C_injective hPeq)
    subst ht_eq
    exact congrArg (t₁, ·) (hQs_inj t₁ hQeq)
  have : Finite {Q : TauCeti.Place (ZMod p) F //
      Q.degree = 1 ∧ hW.placeFrob Q ∈ (⊥ : Subgroup (↥(X₁ ⊔ X₂) ≃ₐ[F] ↥(X₁ ⊔ X₂)))} :=
    ((finite_setOf_degree_eq_one (ZMod p) F hW.isFunctionField_base).subset
      (fun _ h => h.1 : {Q : TauCeti.Place (ZMod p) F |
        Q.degree = 1 ∧ hW.placeFrob Q ∈ (⊥ : Subgroup (↥(X₁ ⊔ X₂) ≃ₐ[F] ↥(X₁ ⊔ X₂)))} ⊆
        {Q | Q.degree = 1})).to_subtype
  have hcard_le : 2 * S.card ≤ Nat.card {Q : TauCeti.Place (ZMod p) F //
      Q.degree = 1 ∧ hW.placeFrob Q ∈ (⊥ : Subgroup (↥(X₁ ⊔ X₂) ≃ₐ[F] ↥(X₁ ⊔ X₂)))} := by
    have hle := Nat.card_le_card_of_injective f_emb hf_inj
    rwa [Nat.card_prod, Nat.card_eq_fintype_card (α := Fin 2), Fintype.card_fin,
      Nat.card_eq_fintype_card (α := ↥S), Fintype.card_coe, mul_comm] at hle
  have hreal_bound : (8 : ℝ) * (S.card : ℝ) ≤ (p : ℝ) + 1 + 34 * Real.sqrt p := by
    have hcast : (8 * S.card : ℝ) ≤ (cardDegOnePlaces (ZMod p) ↥(X₁ ⊔ X₂) : ℝ) := by
      exact_mod_cast (by rw [hcard_W_eq]; omega : 8 * S.card ≤ cardDegOnePlaces (ZMod p) ↥(X₁ ⊔ X₂))
    linarith
  linarith

end RSFactorCoverHP5

end RSFactorCover

section RSBadCosetBounds

variable {p : ℕ} [Fact p.Prime] (hp5 : 5 ≤ p)
include hp5

theorem rs_bad_coset_card_le
    (d δ δ' : (ZMod p)ˣ) :
    let gK := rubinSilverbergCurve.g.map (Int.castRingHom (ZMod p))
    let A0 := rsA0.map (Int.castRingHom (ZMod p))
    let Am1 := rsAm1.map (Int.castRingHom (ZMod p))
    let S := Finset.univ.filter (fun t : ZMod p =>
      (∃ w : ZMod p, w ≠ 0 ∧ (d : ZMod p) * w ^ 2 = Polynomial.eval t gK) ∧
      IsSquare ((δ : ZMod p) * Polynomial.eval t A0) ∧
      IsSquare ((δ' : ZMod p) * Polynomial.eval t Am1))
    (S.card : ℝ) ≤ ((p : ℝ) + 1) / 8 + (17 / 4 : ℝ) * Real.sqrt p := by
  intro gK A0 Am1 S
  have hp2 : 2 < p := by omega
  have h2 : (2 : ZMod p) ≠ 0 := two_ne_zero_zmod hp2.ne'
  have h3 : (3 : ZMod p) ≠ 0 := zmod_three_ne_zero (by omega)
  have : Fact (Irreducible (twistCurvePoly (ZMod p) gK (d : ZMod p))) :=
    ⟨irreducible_twistCurvePoly_rubinSilverberg h2 h3 d.ne_zero⟩
  let A1 := rsA1.map (Int.castRingHom (ZMod p))
  have hg_deg12 : gK.natDegree = 12 := by
    dsimp only [gK]; rw [rubinSilverbergCurve_g, rubinSilverbergG_map_natDegree h2 h3]
  exact rs_bad_coset_card_le_aux hp5 d δ δ' natDegree_rsA0_map natDegree_rsAm1_map
    (separable_rsA1 h2).ne_zero (separable_rsA0 h2).ne_zero (separable_rsAm1 h2).ne_zero
    (isCoprime_rsA0_rsA1 h2 h3) (isCoprime_rsA0_rsAm1 h2 h3) (isCoprime_rsA1_rsAm1 h2 h3)
    (squarefree_rubinSilverbergG_map h2 h3) (by omega) hg_deg12 (rs_g_map_eq_prod (d : ZMod p)).symm
    (fun c hc => (not_isSquare_rs_const_mul hp5 d c hc).1)
    (fun c hc => (not_isSquare_rs_const_mul hp5 d c hc).2.1)
    (fun c hc => (not_isSquare_rs_const_mul hp5 d c hc).2.2)

theorem rs_non_spanning_card_le (hp8 : p % 8 = 5)
    (d : (ZMod p)ˣ) :
    let hp2 : 2 < p := by omega
    let hp_ne2 : p ≠ 2 := by omega
    let h2 : (2 : ZMod p) ≠ 0 := two_ne_zero_zmod hp2.ne'
    let h3 : (3 : ZMod p) ≠ 0 := zmod_three_ne_zero (by omega)
    let _ : (cmCurve.twistCurve (d : ZMod p)).IsElliptic :=
      cmCurve_twist_isElliptic h2 d.ne_zero
    let T₁ : (cmCurve.twistCurve (d : ZMod p)).toAffine.Point :=
      .some (d : ZMod p) 0 (cmCurve_twist_nonsingular_T₁ h2 d.ne_zero)
    let gK := rubinSilverbergCurve.g.map (Int.castRingHom (ZMod p))
    let S := Finset.univ.filter (fun t : ZMod p =>
      ∃ (ht : t * (t ^ 4 - 1) ≠ 0) (w : ZMod p), w ≠ 0 ∧
        ∃ (hcurve : (d : ZMod p) * w ^ 2 = Polynomial.eval t gK),
        AddSubgroup.closure
          { twoDescentMap p hp_ne2 d T₁,
            twoDescentMap p hp_ne2 d (rsPoint₁ (d : ZMod p) h2 h3 ht hcurve),
            twoDescentMap p hp_ne2 d (rsPoint₂ (d : ZMod p) h2 h3 ht hcurve),
            twoDescentMap p hp_ne2 d (rsPoint₃ (d : ZMod p) h2 h3 ht hcurve) } ≠ ⊤)
    (S.card : ℝ) ≤ ((p : ℝ) + 1) / 8 + (17 / 4 : ℝ) * Real.sqrt p := by
  intro hp2 hp_ne2 h2 h3 _ T₁ gK S
  obtain ⟨δ, δ', hcrit⟩ := rs_twoDescent_coset_criterion hp5 hp8
  have hsub : S ⊆ Finset.univ.filter (fun t : ZMod p =>
      (∃ w : ZMod p, w ≠ 0 ∧ (d : ZMod p) * w ^ 2 = Polynomial.eval t gK) ∧
      IsSquare ((δ : ZMod p) * Polynomial.eval t (rsA0.map (Int.castRingHom (ZMod p)))) ∧
      IsSquare ((δ' : ZMod p) * Polynomial.eval t (rsAm1.map (Int.castRingHom (ZMod p))))) := fun t ht => by
    obtain ⟨ht0, w, hw0, hcurve, hne⟩ := (Finset.mem_filter.mp ht).2
    obtain ⟨hs₁, hs₂⟩ := hcrit d ht0 hw0 hcurve hne
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ t, ⟨w, hw0, hcurve⟩, hs₁, hs₂⟩
  exact le_trans (Nat.cast_le.mpr (Finset.card_le_card hsub)) (rs_bad_coset_card_le hp5 d δ δ')

end RSBadCosetBounds

end Lemma88

end Kummer
