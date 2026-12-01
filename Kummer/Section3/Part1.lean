/-
Copyright (c) 2026 Kummer Formalisation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Kummer.External
public import Kummer.Section2.KummerSurface
public import Kummer.Section2.Twists
public import Kummer.Preliminaries.CurvesAndCovers
public import Kummer.Preliminaries.WeilBound
import Mathlib.Algebra.Polynomial.RingDivision
import Mathlib.Data.Nat.ChineseRemainder
import Mathlib.NumberTheory.Padics.Hensel
import Mathlib.RingTheory.Polynomial.GaussLemma
import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.FunctionField.InfinityPlace.Basic
import TauCeti.FieldTheory.FunctionField.Place.Extension.Fibre
import TauCeti.FieldTheory.FunctionField.Place.RatFunc.Basic
import TauCeti.FieldTheory.FunctionField.Place.RatFunc.Order

/-!
# Section 3: Morphisms from hyperelliptic curves, p-adic lift, and strategy/notation

This file formalizes Section 3 of `p_adic_Kummer_density_v2-2.pdf`:

1. **Hyperelliptic places and morphism evaluation**:
   - `placeOfAffinePoint`: canonical degree-one place on `C_d` associated to an affine point `(t, w)`.
   - `evalPlace` and `evalPoint`: everywhere-defined evaluation of an odd morphism `ϕ : C_d → E_d`,
     extending `OddMorphismData.evalAffinePoint` across denominator zeros.
   - `not_dvd_card_of_ne_prime`: Hasse bound consequence `7 ≤ p → #E(𝔽_p) ≠ p → p ∤ #E(𝔽_p)`.
   - `lemma_3_1`: Lemma 3.1(i)–(iii) (twist compatibility, reduction mod `p`, fibre size `≤ deg ϕ`).
2. **Normalized polynomials, Lemma 3.3, unramified locus, and Proposition 3.4**:
   - Normalized primitive integer representations of `r(t)` and `-x(t)/r(t)` via Gauss's lemma.
   - `lemma_3_3`: Finite-field generation and its lift to `E_d(ℚ_p)`.
   - `OddMorphismData.IsUnramifiedAt`: Unramifiedness of `ϕ` at `(t₀, w₀) ∈ C_{d₀}(𝔽_p)` and explicit
     derivative characterizations in all three cases.
   - `prop_3_4`: Proposition 3.4 (in `v2-2`; note there is no Proposition 3.2 in `v2-2` as 3.2 is
     `Notation 3.2`), constructing `s₀ ∈ ℤ` such that for all lifts `d'` of `d₀` and all `s ∈ ℤ_p`
     with `‖s - s₀‖ ≤ p⁻²`, `[N]ϕ_{d'}(s, w(s))` has `v_p(z) = 1` and topologically generates `E¹(ℚ_p)`.
3. **Notation 3.5, Remark 3.6, Lemmas 3.7–3.9, and local-to-dense bridges**:
   - `ellMulQuot`, `primeSetP1`, `primeSetP2`, `goodTSet`, `spanPrimeSet`, `spanSquarefreeSet`.
   - `remark_3_6`, `lemma_3_7`, `lemma_3_8`, `lemma_3_9`.
   - Single-prime and `S`-set local-to-dense / CRT bridges for Sections 4–8 and Theorems 1.6–1.7.
-/

@[expose] public section

open Filter Function Metric Polynomial Set Topology WeierstrassCurve WeierstrassCurve.Affine
open scoped Classical IntermediateField RatFunc

namespace Kummer

/-! ## Section 1: Elliptic Hasse Bound Prime-Avoidance and Basic Algebra Helpers -/

section EllipticPrimeAvoidance

lemma finite_point_of_finite {F : Type*} [Field F] [Finite F]
    (W : WeierstrassCurve F) : Finite W.toAffine.Point :=
  Finite.of_injective (fun P ↦ match P with | .zero => none | .some x y _ => some (x, y))
    fun P Q h ↦ by
      cases P <;> cases Q <;> simp_all

/-- By Hasse's theorem, for any prime `p ≥ 7` and any elliptic curve `W / 𝔽_p`,
`#W(𝔽_p) ≠ p` implies `p ∤ #W(𝔽_p)`. -/
theorem not_dvd_card_of_ne_prime {p : ℕ} [hp : Fact p.Prime] (hp7 : 7 ≤ p)
    (W : WeierstrassCurve (ZMod p)) [W.IsElliptic]
    (hne : Nat.card W.toAffine.Point ≠ p) :
    ¬ p ∣ Nat.card W.toAffine.Point := by
  have : Finite W.toAffine.Point := finite_point_of_finite W
  rintro ⟨k, hk⟩
  have hpos : 0 < Nat.card W.toAffine.Point := Nat.card_pos
  have hk2 : 2 ≤ k := by
    rcases (by omega : k = 0 ∨ k = 1 ∨ 2 ≤ k) with rfl | rfl | hk2
    · simp at hk; omega
    · exact absurd (by simpa using hk) hne
    · exact hk2
  have htrace := W.frobeniusTrace_sq_le_four_mul_card
  have hcard := W.frobeniusTrace_eq_card_point (F := ZMod p)
  rw [Nat.card_zmod p] at htrace hcard
  have hpZ : (7 : ℤ) ≤ p := by exact_mod_cast hp7
  have hN_ge : (2 : ℤ) * p ≤ Nat.card W.toAffine.Point := by
    exact_mod_cast hk ▸ (by nlinarith : (2 : ℕ) * p ≤ p * k)
  have hap : (p : ℤ) - 1 ≤ -W.frobeniusTrace := by linarith
  have hsq : ((p : ℤ) - 1) ^ 2 ≤ W.frobeniusTrace ^ 2 := by nlinarith
  nlinarith

section EllipticGoodP

variable {E : EllipticModelℤ} {p : ℕ} [Fact p.Prime]

/-- For a prime `p` with `E.HasGoodReductionAt p`, any unit `d₀ ≠ 0` in `ZMod p` yields an
elliptic curve `E.twistCurve d₀`. -/
lemma isElliptic_twist_zmod_of_ne_zero (hgood : E.HasGoodReductionAt p)
    {d₀ : ZMod p} (hd₀ : d₀ ≠ 0) :
    (E.twistCurve d₀).IsElliptic :=
  haveI : (E.toWeierstrassCurve (ZMod p)).IsElliptic := E.isElliptic_zmod hgood
  isElliptic_twist_of_isElliptic E hd₀

lemma prime_ne_two_of_elliptic_good (hgood : E.HasGoodReductionAt p) : p ≠ 2 := by
  intro rfl
  apply hgood.2
  refine ⟨-(4 * E.a ^ 3 + 27 * E.b ^ 2) * 8, ?_⟩
  simp only [EllipticModelℤ.discr]; ring

end EllipticGoodP

end EllipticPrimeAvoidance

/-! ## Section 2: Degree-One Places on Hyperelliptic Function Fields and Morphism Evaluation -/

section HyperellipticPlaces

open TauCeti

private lemma one_lt_valuation_iff_ord_neg {k F : Type*} [Field k] [Field F] [Algebra k F]
    (P : Place k F) {f : F} (hf : f ≠ 0) :
    1 < P.valuation f ↔ P.ord f < 0 := by
  rw [P.valuation_eq_exp_neg_ord hf, ← WithZero.exp_zero, WithZero.exp_lt_exp]; omega

lemma hyperelliptic_genW_not_mem_range_ratFunc {K : Type*} [Field K] {gK : K[X]} {d : K}
    [Fact (Irreducible (twistCurvePoly K gK d))] :
    HyperellipticField.genW K gK d ∉ Set.range (algebraMap (RatFunc K) (HyperellipticField K gK d)) := by
  rintro ⟨r, hr⟩
  have htop : (⊤ : IntermediateField (RatFunc K) (HyperellipticField K gK d)) ≤ ⊥ := by
    rw [← HyperellipticField.adjoin_genW_eq_top (K := K) (gK := gK) (d := d),
      IntermediateField.adjoin_le_iff]
    rintro z hz
    rw [Set.mem_singleton_iff.mp hz]
    exact ⟨r, hr⟩
  have hfin := HyperellipticField.finrank_ratFunc (K := K) (gK := gK) (d := d)
  have hrank1 : Module.finrank (RatFunc K) (HyperellipticField K gK d) = 1 := by
    simpa using congrArg (fun L : IntermediateField (RatFunc K) (HyperellipticField K gK d) ↦
      Module.finrank (RatFunc K) L) (le_antisymm htop bot_le)
  omega

private lemma ramificationIdx_eq_two_of_w_eq_zero {K : Type*} [Field K] {gK : K[X]}
    (hg : Squarefree gK) (hdeg : 0 < gK.natDegree) {d : K} (hd : d ≠ 0)
    [Fact (Irreducible (twistCurvePoly K gK d))] (pt : HyperellipticAffinePoint gK d)
    (hw0 : pt.w = 0) :
    have : FiniteDimensional (RatFunc K) (HyperellipticField K gK d) :=
      HyperellipticField.finiteDimensional_ratFunc
    have : Algebra.IsIntegral (RatFunc K) (HyperellipticField K gK d) :=
      Algebra.IsIntegral.of_finite (RatFunc K) _
    (Place.adicOfIrreducible (Polynomial.irreducible_X_sub_C pt.t)).ord
        (algebraMap K[X] (RatFunc K) (C d * gK)) = 1 ∧
      ∀ Q : Place K (HyperellipticField K gK d),
        Q.restrict K (RatFunc K) = Place.adicOfIrreducible (Polynomial.irreducible_X_sub_C pt.t) →
        Place.ramificationIdx (RatFunc K) Q = 2 := by
  have : FiniteDimensional (RatFunc K) (HyperellipticField K gK d) :=
    HyperellipticField.finiteDimensional_ratFunc
  have : Algebra.IsIntegral (RatFunc K) (HyperellipticField K gK d) :=
    Algebra.IsIntegral.of_finite (RatFunc K) _
  let Pt := Place.adicOfIrreducible (Polynomial.irreducible_X_sub_C pt.t)
  obtain ⟨q, hgq⟩ := Polynomial.dvd_iff_isRoot.mpr (by simpa [hw0] using pt.eq.symm : gK.eval pt.t = 0)
  have hq_ndvd : ¬ X - C pt.t ∣ q := fun hqdvd ↦ by
    have hdvd2 : (X - C pt.t) * (X - C pt.t) ∣ gK := by
      conv_rhs => rw [hgq]
      exact mul_dvd_mul_left _ hqdvd
    exact (irreducible_X_sub_C pt.t).not_isUnit (hg _ hdvd2)
  have hq0 : q ≠ 0 := fun h0 ↦ ne_zero_of_natDegree_gt hdeg (by simp [hgq, h0])
  have hord_g : Pt.ord (algebraMap K[X] (RatFunc K) (C d * gK)) = 1 := by
    have hCg : C d * gK = (X - C pt.t) * (C d * q) := by
      rw [congrArg (C d * ·) hgq]; ring
    rw [hCg, map_mul,
      Pt.ord_mul (RatFunc.algebraMap_ne_zero (X_sub_C_ne_zero pt.t))
        (RatFunc.algebraMap_ne_zero (mul_ne_zero (C_ne_zero.mpr hd) hq0)),
      Place.ord_adicOfIrreducible_algebraMap_irreducible _ (irreducible_X_sub_C pt.t),
      Place.ord_adicOfIrreducible_algebraMap]
    have h2q : multiplicity (X - C pt.t) (C d * q) = 0 :=
      multiplicity_eq_zero_of_not_dvd fun hdvd ↦ hq_ndvd
        (((irreducible_X_sub_C pt.t).prime.dvd_or_dvd hdvd).resolve_left fun hC ↦
          (irreducible_X_sub_C pt.t).not_isUnit (isUnit_of_dvd_unit hC (isUnit_C.mpr hd.isUnit)))
    simp [h2q]
  refine ⟨hord_g, fun Q hQ ↦ ?_⟩
  have h2y : (2 : ℤ) * Q.ord (HyperellipticField.genW K gK d) =
      Place.ramificationIdx (RatFunc K) Q * 1 := by
    have : (2 : ℤ) * Q.ord (HyperellipticField.genW K gK d) =
        Q.ord (HyperellipticField.genW K gK d ^ 2) := by
      rw [Q.ord_pow]; norm_cast
    rw [this, HyperellipticField.genW_sq_eq_C_mul,
      Place.ord_algebraMap_restrict K (RatFunc K) Q, hQ, hord_g]
  have hdvd2 : 2 ∣ Place.ramificationIdx (RatFunc K) Q :=
    Int.natCast_dvd_natCast.mp ⟨Q.ord (HyperellipticField.genW K gK d), by omega⟩
  have hfin := HyperellipticField.finrank_ratFunc (K := K) (gK := gK) (d := d)
  exact Nat.le_antisymm (hfin ▸ Place.ramificationIdx_le_finrank (RatFunc K) Q)
    (Nat.le_of_dvd (Place.ramificationIdx_pos (RatFunc K) Q) hdvd2)

private lemma genW_mem_integers_of_restrict {K : Type*} [Field K] {gK : K[X]} {d : K}
    [Fact (Irreducible (twistCurvePoly K gK d))] {t : K} {Q : Place K (HyperellipticField K gK d)}
    (hQ :
      have : FiniteDimensional (RatFunc K) (HyperellipticField K gK d) :=
        HyperellipticField.finiteDimensional_ratFunc
      have : Algebra.IsIntegral (RatFunc K) (HyperellipticField K gK d) :=
        Algebra.IsIntegral.of_finite (RatFunc K) _
      Q.restrict K (RatFunc K) = Place.adicOfIrreducible (Polynomial.irreducible_X_sub_C t)) :
    HyperellipticField.genW K gK d ∈ Q.integers := by
  have : FiniteDimensional (RatFunc K) (HyperellipticField K gK d) :=
    HyperellipticField.finiteDimensional_ratFunc
  have : Algebra.IsIntegral (RatFunc K) (HyperellipticField K gK d) :=
    Algebra.IsIntegral.of_finite (RatFunc K) _
  rw [Q.mem_integers_iff_ord_nonneg]
  have h2w : (2 : ℤ) * Q.ord (HyperellipticField.genW K gK d) =
      Q.ord (HyperellipticField.genW K gK d ^ 2) := by
    rw [Q.ord_pow]; norm_cast
  rw [HyperellipticField.genW_sq_eq_C_mul, Place.ord_algebraMap_restrict K (RatFunc K) Q, hQ,
    Place.ord_adicOfIrreducible_algebraMap] at h2w
  have : 0 ≤ (Place.ramificationIdx (RatFunc K) Q : ℤ) *
      ↑(multiplicity (X - C t) (C d * gK)) := by positivity
  omega

private lemma ord_smul_genW_sub {K : Type*} [Field K] {gK : K[X]} {d : K}
    [Fact (Irreducible (twistCurvePoly K gK d))]
    (Q : Place K (HyperellipticField K gK d)) (c : K) :
    (HyperellipticField.hyperellipticInv K gK d • Q).ord
        (HyperellipticField.genW K gK d - algebraMap K (HyperellipticField K gK d) c) =
      Q.ord (HyperellipticField.genW K gK d + algebraMap K (HyperellipticField K gK d) c) := by
  have h1 := Place.ord_smul_sub_eq_ord_add (k := K)
    (HyperellipticField.hyperellipticInv K gK d) Q
    (HyperellipticField.hyperellipticInv_genW K gK d) (algebraMap K (RatFunc K) c)
  rw [← IsScalarTower.algebraMap_apply K (RatFunc K) (HyperellipticField K gK d)] at h1
  exact h1

private lemma ord_smul_genW_add {K : Type*} [Field K] {gK : K[X]} {d : K}
    [Fact (Irreducible (twistCurvePoly K gK d))]
    (Q : Place K (HyperellipticField K gK d)) (c : K) :
    (HyperellipticField.hyperellipticInv K gK d • Q).ord
        (HyperellipticField.genW K gK d + algebraMap K (HyperellipticField K gK d) c) =
      Q.ord (HyperellipticField.genW K gK d - algebraMap K (HyperellipticField K gK d) c) := by
  have h := ord_smul_genW_sub Q (-c)
  rw [map_neg, sub_neg_eq_add, ← sub_eq_add_neg] at h
  exact h

private lemma ord_add_eq_zero_and_ne_smul {K : Type*} [Field K] (h2 : (2 : K) ≠ 0)
    {gK : K[X]} {d : K} (hd : d ≠ 0) [Fact (Irreducible (twistCurvePoly K gK d))]
    (pt : HyperellipticAffinePoint gK d) (hw0 : pt.w ≠ 0)
    {Q : Place K (HyperellipticField K gK d)}
    (hQ :
      have : FiniteDimensional (RatFunc K) (HyperellipticField K gK d) :=
        HyperellipticField.finiteDimensional_ratFunc
      have : Algebra.IsIntegral (RatFunc K) (HyperellipticField K gK d) :=
        Algebra.IsIntegral.of_finite (RatFunc K) _
      Q.restrict K (RatFunc K) = Place.adicOfIrreducible (Polynomial.irreducible_X_sub_C pt.t))
    (hpos : 0 < Q.ord (HyperellipticField.genW K gK d -
      algebraMap K (HyperellipticField K gK d) (d * pt.w))) :
    Q.ord (HyperellipticField.genW K gK d + algebraMap K (HyperellipticField K gK d) (d * pt.w)) = 0 ∧
      Q ≠ HyperellipticField.hyperellipticInv K gK d • Q := by
  let wgen := HyperellipticField.genW K gK d
  have hint1 : 0 ≤ Q.ord (wgen + algebraMap K (HyperellipticField K gK d) (d * pt.w)) :=
    Q.mem_integers_iff_ord_nonneg.mp
      (add_mem (genW_mem_integers_of_restrict hQ) (Q.algebraMap_mem_integers _))
  have hdiff : algebraMap K (HyperellipticField K gK d) (2 * d * pt.w) =
      (wgen + algebraMap K (HyperellipticField K gK d) (d * pt.w)) -
        (wgen - algebraMap K (HyperellipticField K gK d) (d * pt.w)) := by
    simp only [map_mul, map_ofNat]; ring
  have hmin := Q.min_ord_le_ord_add (f := wgen + algebraMap K (HyperellipticField K gK d) (d * pt.w))
    (g := -(wgen - algebraMap K (HyperellipticField K gK d) (d * pt.w))) (by
      rw [← sub_eq_add_neg, ← hdiff]
      simpa using (algebraMap K (HyperellipticField K gK d)).injective.ne
        (mul_ne_zero (mul_ne_zero h2 hd) hw0))
  rw [Q.ord_neg, ← sub_eq_add_neg, ← hdiff, Q.ord_algebraMap (2 * d * pt.w)] at hmin
  have hadd0 : Q.ord (wgen + algebraMap K (HyperellipticField K gK d) (d * pt.w)) = 0 := by
    dsimp only [wgen] at hmin hint1 ⊢; omega
  refine ⟨hadd0, fun hEq ↦ ?_⟩
  have h1 := congrArg (fun R : Place K (HyperellipticField K gK d) ↦
    R.ord (wgen + algebraMap K (HyperellipticField K gK d) (d * pt.w))) hEq
  rw [ord_smul_genW_add] at h1
  dsimp only [wgen] at h1 hadd0
  omega

private lemma ramificationIdx_mul_relativeDegree_eq_one_of_ne_smul {K : Type*} [Field K]
    {gK : K[X]} {d : K} [Fact (Irreducible (twistCurvePoly K gK d))] {t : K}
    {Q : Place K (HyperellipticField K gK d)}
    (hQ :
      have : FiniteDimensional (RatFunc K) (HyperellipticField K gK d) :=
        HyperellipticField.finiteDimensional_ratFunc
      have : Algebra.IsIntegral (RatFunc K) (HyperellipticField K gK d) :=
        Algebra.IsIntegral.of_finite (RatFunc K) _
      Q.restrict K (RatFunc K) = Place.adicOfIrreducible (Polynomial.irreducible_X_sub_C t))
    (hne : Q ≠ HyperellipticField.hyperellipticInv K gK d • Q) :
    have : FiniteDimensional (RatFunc K) (HyperellipticField K gK d) :=
      HyperellipticField.finiteDimensional_ratFunc
    have : Algebra.IsIntegral (RatFunc K) (HyperellipticField K gK d) :=
      Algebra.IsIntegral.of_finite (RatFunc K) _
    Place.ramificationIdx (RatFunc K) Q * Place.relativeDegree K (RatFunc K) Q = 1 := by
  have : FiniteDimensional (RatFunc K) (HyperellipticField K gK d) :=
    HyperellipticField.finiteDimensional_ratFunc
  have : Algebra.IsIntegral (RatFunc K) (HyperellipticField K gK d) :=
    Algebra.IsIntegral.of_finite (RatFunc K) _
  let σ := HyperellipticField.hyperellipticInv K gK d
  have hsum2 := Place.sum_ramificationIdx_mul_relativeDegree_le_finrank K (RatFunc K)
    (Place.adicOfIrreducible (Polynomial.irreducible_X_sub_C t)) {Q, σ • Q} (fun R hR ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hR
      rcases hR with rfl | rfl
      · exact hQ
      · rw [Place.restrict_smul]; exact hQ)
  rw [Finset.sum_pair hne, HyperellipticField.finrank_ratFunc] at hsum2
  have hQ1 : 1 ≤ Place.ramificationIdx (RatFunc K) Q * Place.relativeDegree K (RatFunc K) Q :=
    Nat.mul_pos (Place.ramificationIdx_pos (RatFunc K) Q) (Place.one_le_relativeDegree K (RatFunc K) Q)
  have hσ1 : 1 ≤ Place.ramificationIdx (RatFunc K) (σ • Q) *
      Place.relativeDegree K (RatFunc K) (σ • Q) :=
    Nat.mul_pos (Place.ramificationIdx_pos (RatFunc K) (σ • Q))
      (Place.one_le_relativeDegree K (RatFunc K) (σ • Q))
  dsimp only [σ] at hsum2 hσ1
  omega

section AffinePointPlaceData

variable {K : Type*} [Field K] (h2 : (2 : K) ≠ 0) {gK : K[X]} (hg : Squarefree gK)
  (hdeg : 0 < gK.natDegree) {d : K} (hd : d ≠ 0)
  [Fact (Irreducible (twistCurvePoly K gK d))] (pt : HyperellipticAffinePoint gK d)

include h2 hg hdeg hd

/-- Any place `P` of `HyperellipticField K gK d` over `X - pt.t` with `0 < P.ord (genW - d * pt.w)`
is uniquely determined by these two properties. -/
theorem place_of_affinePoint_unique_data :
    have : FiniteDimensional (RatFunc K) (HyperellipticField K gK d) :=
      HyperellipticField.finiteDimensional_ratFunc
    have : Algebra.IsIntegral (RatFunc K) (HyperellipticField K gK d) :=
      Algebra.IsIntegral.of_finite (RatFunc K) (HyperellipticField K gK d)
    ∃! P : Place K (HyperellipticField K gK d),
      P.restrict K (RatFunc K) = Place.adicOfIrreducible (Polynomial.irreducible_X_sub_C pt.t) ∧
      0 < P.ord (HyperellipticField.genW K gK d -
        algebraMap K (HyperellipticField K gK d) (d * pt.w)) := by
  have hfinD : FiniteDimensional (RatFunc K) (HyperellipticField K gK d) :=
    HyperellipticField.finiteDimensional_ratFunc
  have hInt : Algebra.IsIntegral (RatFunc K) (HyperellipticField K gK d) :=
    Algebra.IsIntegral.of_finite (RatFunc K) (HyperellipticField K gK d)
  let wgen := HyperellipticField.genW K gK d
  let Pt := Place.adicOfIrreducible (Polynomial.irreducible_X_sub_C pt.t)
  let σ := HyperellipticField.hyperellipticInv K gK d
  have hfin := HyperellipticField.finrank_ratFunc (K := K) (gK := gK) (d := d)
  have hF_fn : IsFunctionField K (HyperellipticField K gK d) := HyperellipticField.isFunctionField
  have hw_sq : wgen ^ 2 = algebraMap (RatFunc K) (HyperellipticField K gK d)
      (algebraMap K[X] (RatFunc K) (Polynomial.C d * gK)) :=
    HyperellipticField.genW_sq_eq_C_mul
  have hnot_range : wgen ∉ Set.range (algebraMap (RatFunc K) (HyperellipticField K gK d)) :=
    hyperelliptic_genW_not_mem_range_ratFunc
  have hne_sub : ∀ c : K, wgen - algebraMap K (HyperellipticField K gK d) c ≠ 0 := fun c h0 ↦
    hnot_range ⟨algebraMap K (RatFunc K) c, by rw [← IsScalarTower.algebraMap_apply, ← sub_eq_zero.mp h0]⟩
  have hne_add : ∀ c : K, wgen + algebraMap K (HyperellipticField K gK d) c ≠ 0 := fun c h0 ↦
    hnot_range ⟨-algebraMap K (RatFunc K) c, by
      rw [map_neg, ← IsScalarTower.algebraMap_apply]
      exact (eq_neg_of_add_eq_zero_left h0).symm⟩
  by_cases hw0 : pt.w = 0
  · obtain ⟨hord_g, hram⟩ := ramificationIdx_eq_two_of_w_eq_zero hg hdeg hd pt hw0
    obtain ⟨P, hP⟩ := Place.restrict_surjective_of_finiteDimensional
      (IsFunctionField.ratFunc K) hF_fn Pt
    change P.restrict K (RatFunc K) = Pt at hP
    have hPram : Place.ramificationIdx (RatFunc K) P = 2 := hram P hP
    have hP_ord : 0 < P.ord (wgen - algebraMap K (HyperellipticField K gK d) (d * pt.w)) := by
      have h2y : (2 : ℤ) * P.ord wgen = Place.ramificationIdx (RatFunc K) P * 1 := by
        have : (2 : ℤ) * P.ord wgen = P.ord (wgen ^ 2) := by
          rw [P.ord_pow]; norm_cast
        rw [this, hw_sq, Place.ord_algebraMap_restrict K (RatFunc K) P, hP, hord_g]
      rw [hPram] at h2y
      rw [hw0, mul_zero, map_zero, sub_zero]
      omega
    refine ⟨P, ⟨hP, hP_ord⟩, fun Q ⟨hQ, _⟩ ↦ ?_⟩
    by_contra hQP
    have hsum := Place.sum_ramificationIdx_mul_relativeDegree_le_finrank K (RatFunc K) Pt {P, Q}
      (fun R hR ↦ by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hR
        rcases hR with rfl | rfl <;> [exact hP; exact hQ])
    rw [Finset.sum_pair (Ne.symm hQP), hPram, hram Q hQ, hfin] at hsum
    have hp1 := Place.one_le_relativeDegree K (RatFunc K) P
    have hq1 := Place.one_le_relativeDegree K (RatFunc K) Q
    nlinarith
  · have hprod_pos : ∀ Q : Place K (HyperellipticField K gK d), Q.restrict K (RatFunc K) = Pt →
        0 < Q.ord (wgen - algebraMap K (HyperellipticField K gK d) (d * pt.w)) +
            Q.ord (wgen + algebraMap K (HyperellipticField K gK d) (d * pt.w)) := by
      intro Q hQ
      have hsub0 := hne_sub (d * pt.w)
      have hadd0 := hne_add (d * pt.w)
      rw [← Q.ord_mul hsub0 hadd0]
      have hdw_eq : (d * pt.w) ^ 2 = d * gK.eval pt.t := by rw [← pt.eq]; ring
      have hdiff_fac : (wgen - algebraMap K (HyperellipticField K gK d) (d * pt.w)) *
            (wgen + algebraMap K (HyperellipticField K gK d) (d * pt.w)) =
          algebraMap (RatFunc K) (HyperellipticField K gK d)
            (algebraMap K[X] (RatFunc K) (C d * gK - C (d * gK.eval pt.t))) := by
        rw [show (wgen - algebraMap K (HyperellipticField K gK d) (d * pt.w)) *
              (wgen + algebraMap K (HyperellipticField K gK d) (d * pt.w)) =
            wgen ^ 2 - (algebraMap K (HyperellipticField K gK d) (d * pt.w)) ^ 2 by ring,
          hw_sq, ← map_pow, hdw_eq, IsScalarTower.algebraMap_apply K (RatFunc K) _,
          show algebraMap K (RatFunc K) (d * gK.eval pt.t) =
            algebraMap K[X] (RatFunc K) (C (d * gK.eval pt.t)) by rw [RatFunc.algebraMap_C]; rfl,
          ← map_sub, ← map_sub]
      rw [hdiff_fac, Place.ord_algebraMap_restrict K (RatFunc K) Q, hQ,
        Place.ord_adicOfIrreducible_algebraMap]
      have hpoly0 : C d * gK - C (d * gK.eval pt.t) ≠ 0 := fun h0 ↦ by
        rw [h0, map_zero, map_zero] at hdiff_fac
        exact mul_ne_zero hsub0 hadd0 hdiff_fac
      have hdvd : X - C pt.t ∣ C d * gK - C (d * gK.eval pt.t) := by
        rw [Polynomial.dvd_iff_isRoot, Polynomial.IsRoot.def]; simp
      have hpos_m : 1 ≤ multiplicity (X - C pt.t) (C d * gK - C (d * gK.eval pt.t)) :=
        (FiniteMultiplicity.of_not_isUnit (irreducible_X_sub_C pt.t).not_isUnit hpoly0).pow_dvd_iff_le_multiplicity.mp
          (by simpa using hdvd)
      have he_pos := Place.ramificationIdx_pos (RatFunc K) Q
      positivity
    obtain ⟨Q₀, hQ₀⟩ := Place.restrict_surjective_of_finiteDimensional
      (IsFunctionField.ratFunc K) hF_fn Pt
    change Q₀.restrict K (RatFunc K) = Pt at hQ₀
    obtain ⟨P, hP_res, hP_pos⟩ : ∃ P : Place K (HyperellipticField K gK d),
        P.restrict K (RatFunc K) = Pt ∧
        0 < P.ord (wgen - algebraMap K (HyperellipticField K gK d) (d * pt.w)) := by
      have hp := hprod_pos Q₀ hQ₀
      by_cases hsub : 0 < Q₀.ord (wgen - algebraMap K (HyperellipticField K gK d) (d * pt.w))
      · exact ⟨Q₀, hQ₀, hsub⟩
      · refine ⟨σ • Q₀, by rw [Place.restrict_smul]; exact hQ₀, ?_⟩
        rw [ord_smul_genW_sub]; dsimp only [wgen] at hp hsub ⊢; omega
    obtain ⟨hP_add0, hP_ne_σ⟩ := ord_add_eq_zero_and_ne_smul h2 hd pt hw0 hP_res hP_pos
    refine ⟨P, ⟨hP_res, hP_pos⟩, fun Q ⟨hQ_res, hQ_pos⟩ ↦ ?_⟩
    by_contra hQP
    have hQ_ne_σP : Q ≠ σ • P := fun hEq ↦ by
      have h1 : Q.ord (wgen - algebraMap K (HyperellipticField K gK d) (d * pt.w)) =
          P.ord (wgen + algebraMap K (HyperellipticField K gK d) (d * pt.w)) := by
        rw [hEq, ord_smul_genW_sub]
      dsimp only [wgen] at h1 hP_add0 hQ_pos; omega
    have hsum3 := Place.sum_ramificationIdx_mul_relativeDegree_le_finrank K (RatFunc K) Pt
      {Q, P, σ • P} (fun R hR ↦ by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hR
        rcases hR with rfl | rfl | rfl
        · exact hQ_res
        · exact hP_res
        · rw [Place.restrict_smul]; exact hP_res)
    have hmem_pair : Q ∉ ({P, σ • P} : Finset (Place K (HyperellipticField K gK d))) := by
      simp [hQP, hQ_ne_σP]
    rw [Finset.sum_insert hmem_pair, Finset.sum_pair hP_ne_σ, hfin] at hsum3
    have h1 := Nat.mul_pos (Place.ramificationIdx_pos (RatFunc K) P) (Place.one_le_relativeDegree K (RatFunc K) P)
    have h2' := Nat.mul_pos (Place.ramificationIdx_pos (RatFunc K) (σ • P))
      (Place.one_le_relativeDegree K (RatFunc K) (σ • P))
    have h3 := Nat.mul_pos (Place.ramificationIdx_pos (RatFunc K) Q) (Place.one_le_relativeDegree K (RatFunc K) Q)
    dsimp only [σ] at h2' hsum3
    omega

lemma degree_eq_one_of_restrict_ord {P : Place K (HyperellipticField K gK d)}
    (hP_res :
      have : FiniteDimensional (RatFunc K) (HyperellipticField K gK d) :=
        HyperellipticField.finiteDimensional_ratFunc
      have : Algebra.IsIntegral (RatFunc K) (HyperellipticField K gK d) :=
        Algebra.IsIntegral.of_finite (RatFunc K) (HyperellipticField K gK d)
      P.restrict K (RatFunc K) = Place.adicOfIrreducible (Polynomial.irreducible_X_sub_C pt.t))
    (hP_pos : 0 < P.ord (HyperellipticField.genW K gK d -
      algebraMap K (HyperellipticField K gK d) (d * pt.w))) :
    P.degree = 1 := by
  have hfinD : FiniteDimensional (RatFunc K) (HyperellipticField K gK d) :=
    HyperellipticField.finiteDimensional_ratFunc
  have hInt : Algebra.IsIntegral (RatFunc K) (HyperellipticField K gK d) :=
    Algebra.IsIntegral.of_finite (RatFunc K) (HyperellipticField K gK d)
  let Pt := Place.adicOfIrreducible (Polynomial.irreducible_X_sub_C pt.t)
  have hrel1 : Place.relativeDegree K (RatFunc K) P = 1 := by
    by_cases hw0 : pt.w = 0
    · have hram2 := (ramificationIdx_eq_two_of_w_eq_zero hg hdeg hd pt hw0).2 P hP_res
      have hsum := Place.sum_ramificationIdx_mul_relativeDegree_le_finrank K (RatFunc K) Pt {P}
        (fun R hR ↦ by rw [Finset.mem_singleton.mp hR]; exact hP_res)
      rw [Finset.sum_singleton, hram2, HyperellipticField.finrank_ratFunc] at hsum
      have hrel_pos := Place.one_le_relativeDegree K (RatFunc K) P
      omega
    · have hne := (ord_add_eq_zero_and_ne_smul h2 hd pt hw0 hP_res hP_pos).2
      have hmul1 := ramificationIdx_mul_relativeDegree_eq_one_of_ne_smul hP_res hne
      have hram1 := Place.ramificationIdx_pos (RatFunc K) P
      have hrel1 := Place.one_le_relativeDegree K (RatFunc K) P
      nlinarith
  rw [Place.degree_eq_degree_restrict_mul_relativeDegree K (RatFunc K) P, hP_res,
    Place.degree_adicOfIrreducible_X_sub_C, hrel1, mul_one]

end AffinePointPlaceData

section PlaceOfAffinePoint

variable {K : Type*} [Field K] (h2 : (2 : K) ≠ 0)
  (Crv : HyperellipticCurveData) (hg : Squarefree (Crv.g.map (Int.castRingHom K)))
  (hdeg : 0 < (Crv.g.map (Int.castRingHom K)).natDegree)
  {d : K} (hd : d ≠ 0) [Fact (Irreducible (twistCurvePoly K (Crv.g.map (Int.castRingHom K)) d))]

include h2 hg hdeg hd

/-- The canonical degree-one place on `HyperellipticField K (Crv.g.map (Int.castRingHom K)) d`
attached to an affine point `pt`. -/
noncomputable def placeOfAffinePoint
    (pt : HyperellipticAffinePoint (Crv.g.map (Int.castRingHom K)) d) :
    {P : Place K (HyperellipticField K (Crv.g.map (Int.castRingHom K)) d) // P.degree = 1} :=
  have : FiniteDimensional (RatFunc K) (HyperellipticField K (Crv.g.map (Int.castRingHom K)) d) :=
    HyperellipticField.finiteDimensional_ratFunc
  have : Algebra.IsIntegral (RatFunc K) (HyperellipticField K (Crv.g.map (Int.castRingHom K)) d) :=
    Algebra.IsIntegral.of_finite (RatFunc K) _
  have huniq := place_of_affinePoint_unique_data h2 hg hdeg hd pt
  have hspec := Classical.choose_spec huniq.exists
  ⟨Classical.choose huniq.exists, degree_eq_one_of_restrict_ord h2 hg hdeg hd pt hspec.1 hspec.2⟩

lemma placeOfAffinePoint_restrict
    (pt : HyperellipticAffinePoint (Crv.g.map (Int.castRingHom K)) d) :
    have : FiniteDimensional (RatFunc K) (HyperellipticField K (Crv.g.map (Int.castRingHom K)) d) :=
      HyperellipticField.finiteDimensional_ratFunc
    have : Algebra.IsIntegral (RatFunc K) (HyperellipticField K (Crv.g.map (Int.castRingHom K)) d) :=
      Algebra.IsIntegral.of_finite (RatFunc K) _
    (placeOfAffinePoint h2 Crv hg hdeg hd pt).1.restrict K (RatFunc K) =
      Place.adicOfIrreducible (Polynomial.irreducible_X_sub_C pt.t) := by
  have : FiniteDimensional (RatFunc K) (HyperellipticField K (Crv.g.map (Int.castRingHom K)) d) :=
    HyperellipticField.finiteDimensional_ratFunc
  have : Algebra.IsIntegral (RatFunc K) (HyperellipticField K (Crv.g.map (Int.castRingHom K)) d) :=
    Algebra.IsIntegral.of_finite (RatFunc K) _
  exact (Classical.choose_spec (place_of_affinePoint_unique_data h2 hg hdeg hd pt).exists).1

lemma placeOfAffinePoint_ord_sub_pos
    (pt : HyperellipticAffinePoint (Crv.g.map (Int.castRingHom K)) d) :
    0 < (placeOfAffinePoint h2 Crv hg hdeg hd pt).1.ord
      (HyperellipticField.genW K (Crv.g.map (Int.castRingHom K)) d -
        algebraMap K (HyperellipticField K (Crv.g.map (Int.castRingHom K)) d) (d * pt.w)) :=
  have : FiniteDimensional (RatFunc K) (HyperellipticField K (Crv.g.map (Int.castRingHom K)) d) :=
    HyperellipticField.finiteDimensional_ratFunc
  have : Algebra.IsIntegral (RatFunc K) (HyperellipticField K (Crv.g.map (Int.castRingHom K)) d) :=
    Algebra.IsIntegral.of_finite (RatFunc K) _
  (Classical.choose_spec (place_of_affinePoint_unique_data h2 hg hdeg hd pt).exists).2

lemma placeOfAffinePoint_eq_of_restrict_ord
    (pt : HyperellipticAffinePoint (Crv.g.map (Int.castRingHom K)) d)
    {P : Place K (HyperellipticField K (Crv.g.map (Int.castRingHom K)) d)}
    (hres :
      have : FiniteDimensional (RatFunc K) (HyperellipticField K (Crv.g.map (Int.castRingHom K)) d) :=
        HyperellipticField.finiteDimensional_ratFunc
      have : Algebra.IsIntegral (RatFunc K) (HyperellipticField K (Crv.g.map (Int.castRingHom K)) d) :=
        Algebra.IsIntegral.of_finite (RatFunc K) _
      P.restrict K (RatFunc K) = Place.adicOfIrreducible (Polynomial.irreducible_X_sub_C pt.t))
    (hord : 0 < P.ord (HyperellipticField.genW K (Crv.g.map (Int.castRingHom K)) d -
      algebraMap K (HyperellipticField K (Crv.g.map (Int.castRingHom K)) d) (d * pt.w))) :
    (placeOfAffinePoint h2 Crv hg hdeg hd pt).1 = P := by
  have : FiniteDimensional (RatFunc K) (HyperellipticField K (Crv.g.map (Int.castRingHom K)) d) :=
    HyperellipticField.finiteDimensional_ratFunc
  have : Algebra.IsIntegral (RatFunc K) (HyperellipticField K (Crv.g.map (Int.castRingHom K)) d) :=
    Algebra.IsIntegral.of_finite (RatFunc K) _
  exact (place_of_affinePoint_unique_data h2 hg hdeg hd pt).unique
    (Classical.choose_spec (place_of_affinePoint_unique_data h2 hg hdeg hd pt).exists) ⟨hres, hord⟩

lemma ramificationIdx_placeOfAffinePoint_of_w_ne_zero
    (pt : HyperellipticAffinePoint (Crv.g.map (Int.castRingHom K)) d) (hw0 : pt.w ≠ 0)
    [FiniteDimensional (RatFunc K) (HyperellipticField K (Crv.g.map (Int.castRingHom K)) d)] :
    Place.ramificationIdx (RatFunc K) (placeOfAffinePoint h2 Crv hg hdeg hd pt).1 = 1 := by
  have hInt : Algebra.IsIntegral (RatFunc K)
      (HyperellipticField K (Crv.g.map (Int.castRingHom K)) d) :=
    Algebra.IsIntegral.of_finite (RatFunc K) _
  have hP_res := placeOfAffinePoint_restrict h2 Crv hg hdeg hd pt
  have hP_pos := placeOfAffinePoint_ord_sub_pos h2 Crv hg hdeg hd pt
  have hne := (ord_add_eq_zero_and_ne_smul h2 hd pt hw0 hP_res hP_pos).2
  have hmul1 := ramificationIdx_mul_relativeDegree_eq_one_of_ne_smul hP_res hne
  have hram1 := Place.ramificationIdx_pos (RatFunc K) (placeOfAffinePoint h2 Crv hg hdeg hd pt).1
  have hrel1 := Place.one_le_relativeDegree K (RatFunc K) (placeOfAffinePoint h2 Crv hg hdeg hd pt).1
  nlinarith

lemma placeOfAffinePoint_inv
    (pt : HyperellipticAffinePoint (Crv.g.map (Int.castRingHom K)) d) :
    (placeOfAffinePoint h2 Crv hg hdeg hd pt.inv).1 =
      HyperellipticField.hyperellipticInv K (Crv.g.map (Int.castRingHom K)) d •
        (placeOfAffinePoint h2 Crv hg hdeg hd pt).1 := by
  have : FiniteDimensional (RatFunc K) (HyperellipticField K (Crv.g.map (Int.castRingHom K)) d) :=
    HyperellipticField.finiteDimensional_ratFunc
  have : Algebra.IsIntegral (RatFunc K) (HyperellipticField K (Crv.g.map (Int.castRingHom K)) d) :=
    Algebra.IsIntegral.of_finite (RatFunc K) _
  refine placeOfAffinePoint_eq_of_restrict_ord h2 Crv hg hdeg hd pt.inv ?_ ?_
  · dsimp only
    rw [Place.restrict_smul]
    exact placeOfAffinePoint_restrict h2 Crv hg hdeg hd pt
  · show 0 < (HyperellipticField.hyperellipticInv K (Crv.g.map (Int.castRingHom K)) d •
        (placeOfAffinePoint h2 Crv hg hdeg hd pt).1).ord
      (HyperellipticField.genW K _ d - algebraMap K _ (d * -pt.w))
    rw [mul_neg, map_neg, sub_neg_eq_add, ord_smul_genW_add]
    exact placeOfAffinePoint_ord_sub_pos h2 Crv hg hdeg hd pt

lemma placeOfAffinePoint_injective :
    Function.Injective (fun pt : HyperellipticAffinePoint (Crv.g.map (Int.castRingHom K)) d ↦
      (placeOfAffinePoint h2 Crv hg hdeg hd pt).1) := by
  intro pt₁ pt₂ hEq
  dsimp only at hEq
  let wgen := HyperellipticField.genW K (Crv.g.map (Int.castRingHom K)) d
  let P := (placeOfAffinePoint h2 Crv hg hdeg hd pt₁).1
  have ht : pt₁.t = pt₂.t := Place.adicOfIrreducible_X_sub_C_injective <| by
    dsimp only
    rw [← placeOfAffinePoint_restrict h2 Crv hg hdeg hd pt₁,
      ← placeOfAffinePoint_restrict h2 Crv hg hdeg hd pt₂, hEq]
  have h1 : 0 < P.ord (wgen - algebraMap K _ (d * pt₁.w)) :=
    placeOfAffinePoint_ord_sub_pos h2 Crv hg hdeg hd pt₁
  have h2_ord : 0 < P.ord (wgen - algebraMap K _ (d * pt₂.w)) := by
    change 0 < (placeOfAffinePoint h2 Crv hg hdeg hd pt₁).1.ord _
    rw [hEq]
    exact placeOfAffinePoint_ord_sub_pos h2 Crv hg hdeg hd pt₂
  have hw : pt₁.w = pt₂.w := by
    by_contra hne
    have hdw_ne : d * (pt₂.w - pt₁.w) ≠ 0 := mul_ne_zero hd (sub_ne_zero.mpr (Ne.symm hne))
    have hdiff : algebraMap K (HyperellipticField K (Crv.g.map (Int.castRingHom K)) d)
          (d * (pt₂.w - pt₁.w)) =
        (wgen - algebraMap K _ (d * pt₁.w)) - (wgen - algebraMap K _ (d * pt₂.w)) := by
      simp only [map_mul, map_sub]; ring
    have hmin := P.min_ord_le_ord_add (f := wgen - algebraMap K _ (d * pt₁.w))
      (g := -(wgen - algebraMap K _ (d * pt₂.w))) (by
        rw [← sub_eq_add_neg, ← hdiff]
        simpa using (algebraMap K (HyperellipticField K (Crv.g.map (Int.castRingHom K)) d)).injective.ne hdw_ne)
    rw [P.ord_neg, ← sub_eq_add_neg, ← hdiff, P.ord_algebraMap (d * (pt₂.w - pt₁.w))] at hmin
    omega
  ext <;> assumption

end PlaceOfAffinePoint

section EvalPlace

variable {E : EllipticModelℤ} {Crv : HyperellipticCurveData}
  (ϕ : OddMorphismData E Crv.g) (K : Type*) [Field K]
  (d : K) [Fact (Irreducible (twistCurvePoly K (Crv.g.map (Int.castRingHom K)) d))]
  [(E.twistCurve d).IsElliptic]
  (hx : ϕ.xDenK K ≠ 0) (hr : ϕ.rDenK K ≠ 0)
  (hnc : ∀ c : K, ϕ.twistXRat K d ≠ RatFunc.C c)

/-- Everywhere-defined evaluation of an odd morphism `ϕ` at any degree-one place `P` of `K(C_d)`. -/
noncomputable def evalPlace
    (P : {Q : Place K (HyperellipticField K (Crv.g.map (Int.castRingHom K)) d) // Q.degree = 1}) :
    (E.twistCurve d).toAffine.Point :=
  let W := (E.twistCurve d).toAffine
  let φ := ϕ.pullbackAlgHom K d hx hr hnc
  letI : Algebra W.FunctionField (HyperellipticField K (Crv.g.map (Int.castRingHom K)) d) :=
    φ.toRingHom.toAlgebra
  have : IsScalarTower K W.FunctionField (HyperellipticField K (Crv.g.map (Int.castRingHom K)) d) :=
    IsScalarTower.of_algebraMap_eq fun x ↦ (φ.commutes x).symm
  have : FiniteDimensional W.FunctionField (HyperellipticField K (Crv.g.map (Int.castRingHom K)) d) :=
    finiteDimensional_of_algHom_functionField W HyperellipticField.isFunctionField φ
  let PW : Place K W.FunctionField := P.1.restrict K W.FunctionField
  have hPW_deg : PW.degree = 1 := by
    have hle := Place.degree_restrict_le K W.FunctionField P.1
    have hpos := PW.one_le_degree_of_isFunctionField W.isFunctionField
    have hP1 : P.1.degree = 1 := P.2
    dsimp only [PW] at hle hpos ⊢; omega
  (W.pointEquivDegreeOnePlace).symm ⟨PW, hPW_deg⟩

lemma evalPlace_restrict_eq
    (P : {Q : Place K (HyperellipticField K (Crv.g.map (Int.castRingHom K)) d) // Q.degree = 1}) :
    let W := (E.twistCurve d).toAffine
    let φ := ϕ.pullbackAlgHom K d hx hr hnc
    letI : Algebra W.FunctionField (HyperellipticField K (Crv.g.map (Int.castRingHom K)) d) :=
      φ.toRingHom.toAlgebra
    have : IsScalarTower K W.FunctionField
        (HyperellipticField K (Crv.g.map (Int.castRingHom K)) d) :=
      IsScalarTower.of_algebraMap_eq fun x ↦ (φ.commutes x).symm
    have : FiniteDimensional W.FunctionField
        (HyperellipticField K (Crv.g.map (Int.castRingHom K)) d) :=
      finiteDimensional_of_algHom_functionField W HyperellipticField.isFunctionField φ
    P.1.restrict K W.FunctionField =
      (W.pointEquivDegreeOnePlace (evalPlace ϕ K d hx hr hnc P)).1 := by
  intro W φ _ _
  dsimp only [evalPlace, W]
  rw [Equiv.apply_symm_apply]

private lemma evalPlace_eq_zero_of_restrict_valuation_gt_one
    (P : {Q : Place K (HyperellipticField K (Crv.g.map (Int.castRingHom K)) d) // Q.degree = 1})
    (hX_val :
      let W := (E.twistCurve d).toAffine
      let φ := ϕ.pullbackAlgHom K d hx hr hnc
      letI : Algebra W.FunctionField (HyperellipticField K (Crv.g.map (Int.castRingHom K)) d) :=
        φ.toRingHom.toAlgebra
      have : IsScalarTower K W.FunctionField
          (HyperellipticField K (Crv.g.map (Int.castRingHom K)) d) :=
        IsScalarTower.of_algebraMap_eq fun x ↦ (φ.commutes x).symm
      have : FiniteDimensional W.FunctionField
          (HyperellipticField K (Crv.g.map (Int.castRingHom K)) d) :=
        finiteDimensional_of_algHom_functionField W HyperellipticField.isFunctionField φ
      1 < (P.1.restrict K W.FunctionField).valuation W.genericX) :
    evalPlace ϕ K d hx hr hnc P = 0 := by
  let W := (E.twistCurve d).toAffine
  let φ := ϕ.pullbackAlgHom K d hx hr hnc
  let _ : Algebra W.FunctionField (HyperellipticField K (Crv.g.map (Int.castRingHom K)) d) :=
    φ.toRingHom.toAlgebra
  have : IsScalarTower K W.FunctionField
      (HyperellipticField K (Crv.g.map (Int.castRingHom K)) d) :=
    IsScalarTower.of_algebraMap_eq fun x ↦ (φ.commutes x).symm
  have : FiniteDimensional W.FunctionField
      (HyperellipticField K (Crv.g.map (Int.castRingHom K)) d) :=
    finiteDimensional_of_algHom_functionField W HyperellipticField.isFunctionField φ
  have hX_alg : 1 < (P.1.restrict K W.FunctionField).valuation
      (algebraMap K[X] W.FunctionField Polynomial.X) := by
    have hgx : algebraMap K[X] W.FunctionField Polynomial.X = W.genericX := by
      simp [WeierstrassCurve.Affine.genericX_def,
        IsScalarTower.algebraMap_apply K[X] W.CoordinateRing W.FunctionField]
    rw [hgx]
    exact hX_val
  have heqv : (P.1.restrict K W.FunctionField).valuation.IsEquiv (Place.infinity W).valuation := by
    rw [Place.valuation_infinity]
    exact W.isEquiv_infinityPlace_of_one_lt
      (v := (P.1.restrict K W.FunctionField).valuation) hX_alg
  apply (W.pointEquivDegreeOnePlace).injective
  apply Subtype.ext
  rw [← evalPlace_restrict_eq ϕ K d hx hr hnc P, Place.eq_of_isEquiv heqv]
  exact (coe_pointEquivDegreeOnePlace_zero W).symm

private lemma evalPlace_eq_some_of_restrict_valuation_lt_one
    (P : {Q : Place K (HyperellipticField K (Crv.g.map (Int.castRingHom K)) d) // Q.degree = 1})
    {x₀ y₀ : K} (hns : (E.twistCurve d).toAffine.Nonsingular x₀ y₀)
    (hPW_valX :
      let W := (E.twistCurve d).toAffine
      let φ := ϕ.pullbackAlgHom K d hx hr hnc
      letI : Algebra W.FunctionField (HyperellipticField K (Crv.g.map (Int.castRingHom K)) d) :=
        φ.toRingHom.toAlgebra
      have : IsScalarTower K W.FunctionField
          (HyperellipticField K (Crv.g.map (Int.castRingHom K)) d) :=
        IsScalarTower.of_algebraMap_eq fun x ↦ (φ.commutes x).symm
      have : FiniteDimensional W.FunctionField
          (HyperellipticField K (Crv.g.map (Int.castRingHom K)) d) :=
        finiteDimensional_of_algHom_functionField W HyperellipticField.isFunctionField φ
      (P.1.restrict K W.FunctionField).valuation (W.genericX - algebraMap K W.FunctionField x₀) < 1)
    (hPW_valY :
      let W := (E.twistCurve d).toAffine
      let φ := ϕ.pullbackAlgHom K d hx hr hnc
      letI : Algebra W.FunctionField (HyperellipticField K (Crv.g.map (Int.castRingHom K)) d) :=
        φ.toRingHom.toAlgebra
      have : IsScalarTower K W.FunctionField
          (HyperellipticField K (Crv.g.map (Int.castRingHom K)) d) :=
        IsScalarTower.of_algebraMap_eq fun x ↦ (φ.commutes x).symm
      have : FiniteDimensional W.FunctionField
          (HyperellipticField K (Crv.g.map (Int.castRingHom K)) d) :=
        finiteDimensional_of_algHom_functionField W HyperellipticField.isFunctionField φ
      (P.1.restrict K W.FunctionField).valuation (W.genericY - algebraMap K W.FunctionField y₀) < 1) :
    evalPlace ϕ K d hx hr hnc P = WeierstrassCurve.Affine.Point.some x₀ y₀ hns := by
  let W := (E.twistCurve d).toAffine
  let φ := ϕ.pullbackAlgHom K d hx hr hnc
  let _ : Algebra W.FunctionField (HyperellipticField K (Crv.g.map (Int.castRingHom K)) d) :=
    φ.toRingHom.toAlgebra
  have : IsScalarTower K W.FunctionField
      (HyperellipticField K (Crv.g.map (Int.castRingHom K)) d) :=
    IsScalarTower.of_algebraMap_eq fun x ↦ (φ.commutes x).symm
  have : FiniteDimensional W.FunctionField
      (HyperellipticField K (Crv.g.map (Int.castRingHom K)) d) :=
    finiteDimensional_of_algHom_functionField W HyperellipticField.isFunctionField φ
  let PW := P.1.restrict K W.FunctionField
  have hPW_le_X : PW.valuation (algebraMap K[X] W.FunctionField Polynomial.X) ≤ 1 := by
    have hgx : algebraMap K[X] W.FunctionField Polynomial.X = W.genericX := by
      simp [WeierstrassCurve.Affine.genericX_def,
        IsScalarTower.algebraMap_apply K[X] W.CoordinateRing W.FunctionField]
    rw [hgx, show W.genericX = (W.genericX - algebraMap K W.FunctionField x₀) +
        algebraMap K W.FunctionField x₀ by ring]
    refine (PW.valuation.map_add _ _).trans (max_le hPW_valX.le ?_)
    rw [← PW.mem_integers_iff]; exact PW.algebraMap_mem_integers x₀
  obtain ⟨𝔮, h𝔮⟩ := (Place.exists_eq_ofPrime_iff_valuation_X_le_one PW).mpr hPW_le_X
  change PW.valuation (W.genericX - algebraMap K W.FunctionField x₀) < 1 at hPW_valX
  change PW.valuation (W.genericY - algebraMap K W.FunctionField y₀) < 1 at hPW_valY
  rw [← WeierstrassCurve.Affine.algebraMap_XClass, ← h𝔮] at hPW_valX
  rw [← WeierstrassCurve.Affine.algebraMap_YClass, ← h𝔮] at hPW_valY
  have h𝔮_eq : 𝔮 = CoordinateRing.pointPlace hns.left :=
    CoordinateRing.eq_pointPlace_of_mem_asIdeal hns.left
      ((Place.valuation_ofPrime_algebraMap_lt_one_iff K W.FunctionField 𝔮).mp hPW_valX)
      ((Place.valuation_ofPrime_algebraMap_lt_one_iff K W.FunctionField 𝔮).mp hPW_valY)
  apply (W.pointEquivDegreeOnePlace).injective
  apply Subtype.ext
  rw [← evalPlace_restrict_eq ϕ K d hx hr hnc P]
  change PW = (W.pointEquivDegreeOnePlace (.some x₀ y₀ hns)).1
  rw [coe_pointEquivDegreeOnePlace_some, ← h𝔮_eq, h𝔮]

lemma evalPlace_eq_zero_of_ord_genericX_neg
    (P : {Q : Place K (HyperellipticField K (Crv.g.map (Int.castRingHom K)) d) // Q.degree = 1})
    (hneg : P.1.ord (algebraMap (RatFunc K)
      (HyperellipticField K (Crv.g.map (Int.castRingHom K)) d) (ϕ.twistXRat K d)) < 0) :
    evalPlace ϕ K d hx hr hnc P = 0 := by
  let W := (E.twistCurve d).toAffine
  let φ := ϕ.pullbackAlgHom K d hx hr hnc
  let _ : Algebra W.FunctionField (HyperellipticField K (Crv.g.map (Int.castRingHom K)) d) :=
    φ.toRingHom.toAlgebra
  have : IsScalarTower K W.FunctionField
      (HyperellipticField K (Crv.g.map (Int.castRingHom K)) d) :=
    IsScalarTower.of_algebraMap_eq fun x ↦ (φ.commutes x).symm
  have : FiniteDimensional W.FunctionField
      (HyperellipticField K (Crv.g.map (Int.castRingHom K)) d) :=
    finiteDimensional_of_algHom_functionField W HyperellipticField.isFunctionField φ
  refine evalPlace_eq_zero_of_restrict_valuation_gt_one ϕ K d hx hr hnc P ?_
  have hord_x : (P.1.restrict K W.FunctionField).ord W.genericX < 0 := by
    have hmul := Place.ord_algebraMap_restrict K W.FunctionField P.1 W.genericX
    have he_pos : (0 : ℤ) < Place.ramificationIdx W.FunctionField P.1 := by
      exact_mod_cast Place.ramificationIdx_pos W.FunctionField P.1
    change P.1.ord (φ W.genericX) = _ at hmul
    rw [ϕ.pullbackAlgHom_genericX K d hx hr hnc] at hmul
    nlinarith
  exact (one_lt_valuation_iff_ord_neg (P.1.restrict K W.FunctionField) fun h0 ↦ by
    rw [h0, (P.1.restrict K W.FunctionField).ord_zero] at hord_x; omega).mpr hord_x

lemma evalPlace_eq_some_of_valuation_lt_one
    (P : {Q : Place K (HyperellipticField K (Crv.g.map (Int.castRingHom K)) d) // Q.degree = 1})
    {x₀ y₀ : K} (hns : (E.twistCurve d).toAffine.Nonsingular x₀ y₀)
    (hvalX : P.1.valuation (algebraMap (RatFunc K)
      (HyperellipticField K (Crv.g.map (Int.castRingHom K)) d) (ϕ.twistXRat K d) -
      algebraMap K (HyperellipticField K (Crv.g.map (Int.castRingHom K)) d) x₀) < 1)
    (hvalY : P.1.valuation (algebraMap (RatFunc K)
      (HyperellipticField K (Crv.g.map (Int.castRingHom K)) d)
        (algebraMap K (RatFunc K) d * ϕ.rRat K) *
        HyperellipticField.genW K (Crv.g.map (Int.castRingHom K)) d -
      algebraMap K (HyperellipticField K (Crv.g.map (Int.castRingHom K)) d) y₀) < 1) :
    evalPlace ϕ K d hx hr hnc P = WeierstrassCurve.Affine.Point.some x₀ y₀ hns := by
  let W := (E.twistCurve d).toAffine
  let φ := ϕ.pullbackAlgHom K d hx hr hnc
  let _ : Algebra W.FunctionField (HyperellipticField K (Crv.g.map (Int.castRingHom K)) d) :=
    φ.toRingHom.toAlgebra
  have : IsScalarTower K W.FunctionField
      (HyperellipticField K (Crv.g.map (Int.castRingHom K)) d) :=
    IsScalarTower.of_algebraMap_eq fun x ↦ (φ.commutes x).symm
  have : FiniteDimensional W.FunctionField
      (HyperellipticField K (Crv.g.map (Int.castRingHom K)) d) :=
    finiteDimensional_of_algHom_functionField W HyperellipticField.isFunctionField φ
  have hequiv : (P.1.valuation.comap (φ : W.FunctionField →+*
      HyperellipticField K (Crv.g.map (Int.castRingHom K)) d)).IsEquiv
      (P.1.restrict K W.FunctionField).valuation :=
    (Place.restrict_eq_iff_isEquiv_comap K W.FunctionField P.1 _).mp rfl
  refine evalPlace_eq_some_of_restrict_valuation_lt_one ϕ K d hx hr hnc P hns ?_ ?_
  · rw [← hequiv.lt_one_iff_lt_one, Valuation.comap_apply]
    change P.1.valuation (φ (W.genericX - algebraMap K W.FunctionField x₀)) < 1
    rwa [map_sub, ϕ.pullbackAlgHom_genericX, φ.commutes]
  · rw [← hequiv.lt_one_iff_lt_one, Valuation.comap_apply]
    change P.1.valuation (φ (W.genericY - algebraMap K W.FunctionField y₀)) < 1
    rwa [map_sub, ϕ.pullbackAlgHom_genericY, φ.commutes]

lemma evalPlace_inv
    (P : {Q : Place K (HyperellipticField K (Crv.g.map (Int.castRingHom K)) d) // Q.degree = 1}) :
    let σ := HyperellipticField.hyperellipticInv K (Crv.g.map (Int.castRingHom K)) d
    evalPlace ϕ K d hx hr hnc ⟨σ • P.1, by rw [Place.degree_smul]; exact P.2⟩ =
      -evalPlace ϕ K d hx hr hnc P := by
  let W := (E.twistCurve d).toAffine
  let φ := ϕ.pullbackAlgHom K d hx hr hnc
  let σ := HyperellipticField.hyperellipticInv K (Crv.g.map (Int.castRingHom K)) d
  let _ : Algebra W.FunctionField (HyperellipticField K (Crv.g.map (Int.castRingHom K)) d) :=
    φ.toRingHom.toAlgebra
  have : IsScalarTower K W.FunctionField
      (HyperellipticField K (Crv.g.map (Int.castRingHom K)) d) :=
    IsScalarTower.of_algebraMap_eq fun x ↦ (φ.commutes x).symm
  have : FiniteDimensional W.FunctionField
      (HyperellipticField K (Crv.g.map (Int.castRingHom K)) d) :=
    finiteDimensional_of_algHom_functionField W HyperellipticField.isFunctionField φ
  let Q := evalPlace ϕ K d hx hr hnc P
  let P' : {R : Place K (HyperellipticField K (Crv.g.map (Int.castRingHom K)) d) // R.degree = 1} :=
    ⟨σ • P.1, by rw [Place.degree_smul]; exact P.2⟩
  have hPQ : P.1.restrict K W.FunctionField = (W.pointEquivDegreeOnePlace Q).1 :=
    evalPlace_restrict_eq ϕ K d hx hr hnc P
  have heqv : (P.1.valuation.comap (φ : W.FunctionField →+*
      HyperellipticField K (Crv.g.map (Int.castRingHom K)) d)).IsEquiv
      (P.1.restrict K W.FunctionField).valuation :=
    (Place.restrict_eq_iff_isEquiv_comap K W.FunctionField P.1 _).mp rfl
  have heqv' : (P'.1.valuation.comap (φ : W.FunctionField →+*
      HyperellipticField K (Crv.g.map (Int.castRingHom K)) d)).IsEquiv
      (P'.1.restrict K W.FunctionField).valuation :=
    (Place.restrict_eq_iff_isEquiv_comap K W.FunctionField P'.1 _).mp rfl
  have hσ_φ : ∀ z : W.FunctionField,
      σ.symm (φ z) = φ ((TauCeti.Isogeny.negIsogeny W).fieldPullback z) := fun z ↦ by
    rw [HyperellipticField.hyperellipticInv_symm]
    exact AlgHom.congr_fun (ϕ.hyperellipticInv_comp_pullbackAlgHom K d hx hr hnc) z
  have hval_lt : ∀ z : W.FunctionField,
      (P'.1.restrict K W.FunctionField).valuation z < 1 ↔
        (P.1.restrict K W.FunctionField).valuation
          ((TauCeti.Isogeny.negIsogeny W).fieldPullback z) < 1 := fun z ↦ by
    rw [← heqv'.lt_one_iff_lt_one, ← heqv.lt_one_iff_lt_one]
    change P'.1.valuation (φ z) < 1 ↔
      P.1.valuation (φ ((TauCeti.Isogeny.negIsogeny W).fieldPullback z)) < 1
    rw [show P'.1 = σ • P.1 from rfl, Place.valuation_smul, hσ_φ]
  rcases hQ : Q with _ | ⟨x₀, y₀, hns⟩
  · have hX_gt : 1 < (P'.1.restrict K W.FunctionField).valuation W.genericX := by
      rw [← heqv'.one_lt_iff_one_lt]
      change 1 < P'.1.valuation (φ W.genericX)
      rw [show P'.1 = σ • P.1 from rfl, Place.valuation_smul, hσ_φ]
      change 1 < (P.1.valuation.comap (φ : W.FunctionField →+* _))
        ((TauCeti.Isogeny.negIsogeny W).fieldPullback W.genericX)
      rw [heqv.one_lt_iff_one_lt, TauCeti.Isogeny.fieldPullback_negIsogeny_genericX,
        hPQ, hQ, coe_pointEquivDegreeOnePlace_zero, Place.valuation_infinity,
        WeierstrassCurve.Affine.infinityPlace_genericX, ← WithZero.exp_zero, WithZero.exp_lt_exp]
      decide
    have hQ'_zero : evalPlace ϕ K d hx hr hnc P' = 0 :=
      evalPlace_eq_zero_of_restrict_valuation_gt_one ϕ K d hx hr hnc P' hX_gt
    change evalPlace ϕ K d hx hr hnc P' = -Q
    rw [hQ'_zero, hQ, ← WeierstrassCurve.Affine.Point.zero_def, neg_zero]
  · have hPW_eq : P.1.restrict K W.FunctionField =
        Place.ofPrime K W.FunctionField (CoordinateRing.pointPlace hns.left) := by
      rw [hPQ, hQ, coe_pointEquivDegreeOnePlace_some]
    have hP'X : (P'.1.restrict K W.FunctionField).valuation
        (W.genericX - algebraMap K W.FunctionField x₀) < 1 := by
      rw [hval_lt, map_sub, TauCeti.Isogeny.fieldPullback_negIsogeny_genericX, AlgHom.commutes, hPW_eq]
      exact WeierstrassCurve.Affine.valuation_pointPlace_genericX_sub_lt_one W hns.left
    have hP'Y : (P'.1.restrict K W.FunctionField).valuation
        (W.genericY - algebraMap K W.FunctionField (-y₀)) < 1 := by
      have ha₁ : (W⁄W.FunctionField).a₁ = 0 := by
        simp [WeierstrassCurve.Affine.baseChange, WeierstrassCurve.baseChange, WeierstrassCurve.map,
          show W.a₁ = 0 from rfl]
      have ha₃ : (W⁄W.FunctionField).a₃ = 0 := by
        simp [WeierstrassCurve.Affine.baseChange, WeierstrassCurve.baseChange, WeierstrassCurve.map,
          show W.a₃ = 0 from rfl]
      rw [hval_lt, map_sub, TauCeti.Isogeny.fieldPullback_negIsogeny_genericY,
        WeierstrassCurve.Affine.negY, ha₁, ha₃, AlgHom.commutes, map_neg,
        show -W.genericY - 0 * W.genericX - 0 - -algebraMap K W.FunctionField y₀ =
          -(W.genericY - algebraMap K W.FunctionField y₀) by ring,
        Valuation.map_neg, hPW_eq]
      exact WeierstrassCurve.Affine.valuation_pointPlace_genericY_sub_lt_one W hns.left
    have hneg_ns' : W.Nonsingular x₀ (-y₀) := by
      rw [WeierstrassCurve.Affine.nonsingular_iff] at hns ⊢
      refine ⟨?_, ?_⟩
      · have heq₀ := (WeierstrassCurve.Affine.equation_iff _ _).mp hns.1
        rw [WeierstrassCurve.Affine.equation_iff]
        simp only [W, EllipticModelℤ.twistCurve, zero_mul, add_zero] at heq₀ ⊢
        linear_combination heq₀
      · simp only [W, EllipticModelℤ.twistCurve, zero_mul, mul_zero, add_zero, sub_zero] at hns ⊢
        exact hns.2.imp id fun hy' h0 ↦ hy' (by linear_combination -h0)
    have hQ'_eq : evalPlace ϕ K d hx hr hnc P' = WeierstrassCurve.Affine.Point.some x₀ (-y₀) hneg_ns' :=
      evalPlace_eq_some_of_restrict_valuation_lt_one ϕ K d hx hr hnc P' hneg_ns' hP'X hP'Y
    change evalPlace ϕ K d hx hr hnc P' = -Q
    rw [hQ'_eq, hQ, WeierstrassCurve.Affine.Point.neg_some]
    congr 1; simp [WeierstrassCurve.Affine.negY, EllipticModelℤ.twistCurve]

/-- Fibre cardinality bound for `evalPlace`: at most `[K(t) : K(x(t))]` degree-one places map to
any point `Q : E_d(K)`. -/
theorem card_fibre_evalPlace_le (Q : (E.twistCurve d).toAffine.Point) :
    {P : {R : Place K (HyperellipticField K (Crv.g.map (Int.castRingHom K)) d) // R.degree = 1} |
      evalPlace ϕ K d hx hr hnc P = Q}.ncard ≤
      Module.finrank (AlgHom.fieldRange (ϕ.pullbackAlgHom K d hx hr hnc))
        (HyperellipticField K (Crv.g.map (Int.castRingHom K)) d) := by
  let W := (E.twistCurve d).toAffine
  let F := HyperellipticField K (Crv.g.map (Int.castRingHom K)) d
  let φ := ϕ.pullbackAlgHom K d hx hr hnc
  let _ : Algebra W.FunctionField F := φ.toRingHom.toAlgebra
  have : IsScalarTower K W.FunctionField F :=
    IsScalarTower.of_algebraMap_eq fun x ↦ (φ.commutes x).symm
  have : FiniteDimensional W.FunctionField F :=
    finiteDimensional_of_algHom_functionField W HyperellipticField.isFunctionField φ
  let PW := (W.pointEquivDegreeOnePlace Q).1
  have hfib_fin : {R : Place K F | R.restrict K W.FunctionField = PW}.Finite :=
    Place.finite_setOf_restrict_eq K W.FunctionField PW
  have hsub : Subtype.val '' {P : {R : Place K F // R.degree = 1} | evalPlace ϕ K d hx hr hnc P = Q} ⊆
      {R : Place K F | R.restrict K W.FunctionField = PW} := by
    rintro _ ⟨P, hPQ, rfl⟩
    change P.1.restrict K W.FunctionField = PW
    rw [evalPlace_restrict_eq ϕ K d hx hr hnc P, hPQ]
  have hle_fib : {P : {R : Place K F // R.degree = 1} | evalPlace ϕ K d hx hr hnc P = Q}.ncard ≤
      {R : Place K F | R.restrict K W.FunctionField = PW}.ncard := by
    rw [← Set.ncard_image_of_injective _ Subtype.val_injective]
    exact Set.ncard_le_ncard hsub hfib_fin
  have hfib_le := Place.ncard_setOf_restrict_eq_le_finrank (k' := K) (F' := F) K W.FunctionField PW
  let e : W.FunctionField ≃ₐ[K] AlgHom.fieldRange φ := AlgEquiv.ofInjectiveField φ
  have hfr : Module.finrank W.FunctionField F = Module.finrank (AlgHom.fieldRange φ) F :=
    Algebra.finrank_eq_of_equiv_equiv e.toRingEquiv (RingEquiv.refl F) (RingHom.ext fun _ ↦ rfl)
  exact hle_fib.trans (hfib_le.trans_eq hfr)

end EvalPlace

/-- Degree `[ℚ(t) : ℚ(x(t))]` of `ϕ` as a morphism `C → E`. -/
noncomputable def oddMorphismDeg {E : EllipticModelℤ} {Crv : HyperellipticCurveData}
    (ϕ : OddMorphismData E Crv.g) : ℕ :=
  Module.finrank ℚ⟮ϕ.xRat ℚ⟯ (RatFunc ℚ)

lemma finrank_pullbackAlgHom_eq_oddMorphismDeg_zmod {E : EllipticModelℤ}
    {Crv : HyperellipticCurveData} (ϕ : OddMorphismData E Crv.g) {p : ℕ} [Fact p.Prime]
    (hp : ϕ.HasGoodReductionAt p) {d : ZMod p} (hd : d ≠ 0)
    [Fact (Irreducible (twistCurvePoly (ZMod p) (Crv.g.map (Int.castRingHom (ZMod p))) d))] :
    Module.finrank (AlgHom.fieldRange (ϕ.pullbackAlgHom (ZMod p) d hp.xDenK_ne_zero_zmod
        hp.rDenK_ne_zero_zmod (ϕ.twistXRat_ne_C_of_xRat_ne_C hd hp.xRat_ne_C_zmod)))
      (HyperellipticField (ZMod p) (Crv.g.map (Int.castRingHom (ZMod p))) d) =
      oddMorphismDeg ϕ := by
  rw [ϕ.finrank_pullbackAlgHom (ZMod p) hd hp.xDenK_ne_zero_zmod hp.rDenK_ne_zero_zmod
    hp.xRat_ne_C_zmod, hp.finrank_xRat_zmod_eq_rat]
  rfl

private lemma place_valuation_rat_sub_eval_lt_one {K F : Type*} [Field K] [Field F] [Algebra K F]
    [Algebra (RatFunc K) F] [IsScalarTower K (RatFunc K) F]
    [Algebra.IsIntegral (RatFunc K) F] {t : K} {P : Place K F}
    (hP : P.restrict K (RatFunc K) = Place.adicOfIrreducible (Polynomial.irreducible_X_sub_C t))
    (c : K) {f g : K[X]} (hg : g ≠ 0) (hgt : g.eval t ≠ 0) :
    P.valuation (algebraMap (RatFunc K) F (algebraMap K (RatFunc K) c *
        (algebraMap K[X] (RatFunc K) f / algebraMap K[X] (RatFunc K) g)) -
      algebraMap K F (c * (f.eval t / g.eval t))) < 1 := by
  let Pt := Place.adicOfIrreducible (Polynomial.irreducible_X_sub_C t)
  let rat : RatFunc K := algebraMap K (RatFunc K) c *
    (algebraMap K[X] (RatFunc K) f / algebraMap K[X] (RatFunc K) g)
  let val : K := c * (f.eval t / g.eval t)
  have hsub_eq : algebraMap (RatFunc K) F rat - algebraMap K F val =
      algebraMap (RatFunc K) F (rat - algebraMap K (RatFunc K) val) := by
    rw [map_sub, ← IsScalarTower.algebraMap_apply]
  rw [hsub_eq]
  by_cases h0 : rat - algebraMap K (RatFunc K) val = 0
  · rw [h0, map_zero, map_zero]; exact zero_lt_one
  · have hrat : rat - algebraMap K (RatFunc K) val =
        algebraMap K[X] (RatFunc K) (C c * (C (g.eval t) * f - C (f.eval t) * g)) /
        algebraMap K[X] (RatFunc K) (C (g.eval t) * g) := by
      dsimp only [rat, val]
      have hden_alg : algebraMap K[X] (RatFunc K) g ≠ 0 := RatFunc.algebraMap_ne_zero hg
      have hgt_C : RatFunc.C (g.eval t) ≠ 0 := (map_ne_zero (RatFunc.C : K →+* RatFunc K)).mpr hgt
      simp only [map_mul, map_div₀, map_sub, RatFunc.algebraMap_eq_C, RatFunc.algebraMap_C]
      field_simp [hden_alg, hgt_C]
    have hnum0 : C c * (C (g.eval t) * f - C (f.eval t) * g) ≠ 0 := fun hc0 ↦
      h0 (by rw [hrat, hc0, map_zero, zero_div])
    have hord_pt : 0 < Pt.ord (rat - algebraMap K (RatFunc K) val) := by
      rw [hrat, Pt.ord_div (RatFunc.algebraMap_ne_zero hnum0)
          (RatFunc.algebraMap_ne_zero (mul_ne_zero (C_ne_zero.mpr hgt) hg)),
        Place.ord_adicOfIrreducible_algebraMap, Place.ord_adicOfIrreducible_algebraMap]
      have hdvd_num : X - C t ∣ C c * (C (g.eval t) * f - C (f.eval t) * g) := by
        rw [Polynomial.dvd_iff_isRoot, Polynomial.IsRoot.def]; simp [mul_comm]
      have h1 : 1 ≤ multiplicity (X - C t) _ :=
        (FiniteMultiplicity.of_not_isUnit (irreducible_X_sub_C t).not_isUnit hnum0).pow_dvd_iff_le_multiplicity.mp
          (by simpa using hdvd_num)
      have h2' : multiplicity (X - C t) (C (g.eval t) * g) = 0 := by
        apply multiplicity_eq_zero_of_not_dvd
        rw [Polynomial.dvd_iff_isRoot, Polynomial.IsRoot.def, eval_mul, eval_C]
        exact mul_ne_zero hgt hgt
      omega
    rw [P.valuation_lt_one_iff_ord_pos ((_root_.map_ne_zero (algebraMap (RatFunc K) F)).mpr h0),
      Place.ord_algebraMap_restrict K (RatFunc K) P, hP]
    exact mul_pos (by exact_mod_cast Place.ramificationIdx_pos (RatFunc K) P) hord_pt

section EvalPoint

variable {E : EllipticModelℤ} {Crv : HyperellipticCurveData}
  (ϕ : OddMorphismData E Crv.g) (K : Type*) [Field K]

section EvalPointCore

variable (h2 : (2 : K) ≠ 0) (hg : Squarefree (Crv.g.map (Int.castRingHom K)))
  (hdeg : 0 < (Crv.g.map (Int.castRingHom K)).natDegree)
  {d : K} (hd : d ≠ 0)
  [Fact (Irreducible (twistCurvePoly K (Crv.g.map (Int.castRingHom K)) d))]
  [(E.twistCurve d).IsElliptic]
  (hx : ϕ.xDenK K ≠ 0) (hr : ϕ.rDenK K ≠ 0)
  (hnc : ∀ c : K, ϕ.xRat K ≠ RatFunc.C c)

include h2 hg hdeg hd hx hr hnc

/-- Everywhere-defined evaluation of an odd morphism `ϕ` at any affine point `pt` of `C_d(K)`. -/
noncomputable def evalPoint
    (pt : HyperellipticAffinePoint (Crv.g.map (Int.castRingHom K)) d) :
    (E.twistCurve d).toAffine.Point :=
  evalPlace ϕ K d hx hr (ϕ.twistXRat_ne_C_of_xRat_ne_C hd hnc)
    (placeOfAffinePoint h2 Crv hg hdeg hd pt)

lemma evalPoint_inv
    (pt : HyperellipticAffinePoint (Crv.g.map (Int.castRingHom K)) d) :
    evalPoint ϕ K h2 hg hdeg hd hx hr hnc pt.inv =
      -evalPoint ϕ K h2 hg hdeg hd hx hr hnc pt := by
  dsimp only [evalPoint]
  have hsub : placeOfAffinePoint h2 Crv hg hdeg hd pt.inv =
      ⟨HyperellipticField.hyperellipticInv K (Crv.g.map (Int.castRingHom K)) d •
        (placeOfAffinePoint h2 Crv hg hdeg hd pt).1, by
        rw [Place.degree_smul]
        exact (placeOfAffinePoint h2 Crv hg hdeg hd pt).2⟩ :=
    Subtype.ext (placeOfAffinePoint_inv h2 Crv hg hdeg hd pt)
  rw [hsub]
  exact evalPlace_inv ϕ K d hx hr (ϕ.twistXRat_ne_C_of_xRat_ne_C hd hnc)
    (placeOfAffinePoint h2 Crv hg hdeg hd pt)

lemma evalPoint_eq_zero_of_xDen_eq_zero
    (hcop : IsCoprime (ϕ.xNumK K) (ϕ.xDenK K))
    (pt : HyperellipticAffinePoint (Crv.g.map (Int.castRingHom K)) d)
    (hxd0 : (ϕ.xDenK K).eval pt.t = 0) :
    evalPoint ϕ K h2 hg hdeg hd hx hr hnc pt = 0 := by
  have hfinD : FiniteDimensional (RatFunc K)
      (HyperellipticField K (Crv.g.map (Int.castRingHom K)) d) :=
    HyperellipticField.finiteDimensional_ratFunc
  have hInt : Algebra.IsIntegral (RatFunc K)
      (HyperellipticField K (Crv.g.map (Int.castRingHom K)) d) :=
    Algebra.IsIntegral.of_finite (RatFunc K) _
  let P := placeOfAffinePoint h2 Crv hg hdeg hd pt
  let Pt := Place.adicOfIrreducible (Polynomial.irreducible_X_sub_C pt.t)
  have hP_res : P.1.restrict K (RatFunc K) = Pt :=
    placeOfAffinePoint_restrict h2 Crv hg hdeg hd pt
  have he_pos : (0 : ℤ) < Place.ramificationIdx (RatFunc K) P.1 := by
    exact_mod_cast Place.ramificationIdx_pos (RatFunc K) P.1
  have hxn_ne0 : (ϕ.xNumK K).eval pt.t ≠ 0 := fun h0 ↦ by
    rcases hcop with ⟨u, v, huv⟩
    have huv_t := congrArg (Polynomial.eval pt.t) huv
    simp [h0, hxd0] at huv_t
  have hnum_ne0 : ϕ.xNumK K ≠ 0 := fun h0 ↦ hxn_ne0 (by simp [h0])
  have hord_pt : Pt.ord (ϕ.twistXRat K d) < 0 := by
    rw [OddMorphismData.twistXRat, OddMorphismData.xRat, mul_div_assoc',
      show algebraMap K (RatFunc K) d = algebraMap K[X] (RatFunc K) (C d) by
        rw [RatFunc.algebraMap_C]; rfl, ← map_mul,
      Pt.ord_div (RatFunc.algebraMap_ne_zero (mul_ne_zero (C_ne_zero.mpr hd) hnum_ne0))
        (RatFunc.algebraMap_ne_zero hx),
      Place.ord_adicOfIrreducible_algebraMap, Place.ord_adicOfIrreducible_algebraMap]
    have h1 : multiplicity (X - C pt.t) (C d * ϕ.xNumK K) = 0 :=
      multiplicity_eq_zero_of_not_dvd fun hdvd ↦ by
        rw [Polynomial.dvd_iff_isRoot, Polynomial.IsRoot.def, eval_mul, eval_C] at hdvd
        exact hxn_ne0 ((mul_eq_zero.mp hdvd).resolve_left hd)
    have h2' : 1 ≤ multiplicity (X - C pt.t) (ϕ.xDenK K) :=
      (FiniteMultiplicity.of_not_isUnit (irreducible_X_sub_C pt.t).not_isUnit hx).pow_dvd_iff_le_multiplicity.mp
        (by simpa [Polynomial.dvd_iff_isRoot, Polynomial.IsRoot.def] using hxd0)
    omega
  refine evalPlace_eq_zero_of_ord_genericX_neg ϕ K d hx hr
    (ϕ.twistXRat_ne_C_of_xRat_ne_C hd hnc) P ?_
  rw [Place.ord_algebraMap_restrict K (RatFunc K) P.1 (ϕ.twistXRat K d), hP_res]
  nlinarith

lemma ncard_fibre_evalPoint_le (Q : (E.twistCurve d).toAffine.Point) :
    {pt : HyperellipticAffinePoint (Crv.g.map (Int.castRingHom K)) d |
      evalPoint ϕ K h2 hg hdeg hd hx hr hnc pt = Q}.ncard ≤
      Module.finrank (AlgHom.fieldRange (ϕ.pullbackAlgHom K d hx hr
        (ϕ.twistXRat_ne_C_of_xRat_ne_C hd hnc)))
        (HyperellipticField K (Crv.g.map (Int.castRingHom K)) d) := by
  let F := HyperellipticField K (Crv.g.map (Int.castRingHom K)) d
  let W := (E.twistCurve d).toAffine
  let φ := ϕ.pullbackAlgHom K d hx hr (ϕ.twistXRat_ne_C_of_xRat_ne_C hd hnc)
  let _ : Algebra W.FunctionField F := φ.toRingHom.toAlgebra
  have : IsScalarTower K W.FunctionField F :=
    IsScalarTower.of_algebraMap_eq fun x ↦ (φ.commutes x).symm
  have : FiniteDimensional W.FunctionField F :=
    finiteDimensional_of_algHom_functionField W HyperellipticField.isFunctionField φ
  let f := placeOfAffinePoint h2 Crv hg hdeg hd
  have hf_inj : Function.Injective f := fun pt₁ pt₂ h ↦
    placeOfAffinePoint_injective h2 Crv hg hdeg hd (congrArg Subtype.val h)
  have hsub : f '' {pt | evalPoint ϕ K h2 hg hdeg hd hx hr hnc pt = Q} ⊆
      {P : {R : Place K F // R.degree = 1} |
        evalPlace ϕ K d hx hr (ϕ.twistXRat_ne_C_of_xRat_ne_C hd hnc) P = Q} := by
    rintro _ ⟨pt, hpt, rfl⟩; exact hpt
  have hfin_places : {P : {R : Place K F // R.degree = 1} |
      evalPlace ϕ K d hx hr (ϕ.twistXRat_ne_C_of_xRat_ne_C hd hnc) P = Q}.Finite := by
    have hfib_fin : {R : Place K F | R.restrict K W.FunctionField =
        (W.pointEquivDegreeOnePlace Q).1}.Finite :=
      Place.finite_setOf_restrict_eq K W.FunctionField (W.pointEquivDegreeOnePlace Q).1
    refine Set.Finite.of_finite_image (hfib_fin.subset ?_) Subtype.val_injective.injOn
    rintro _ ⟨P, hPQ, rfl⟩
    change P.1.restrict K W.FunctionField = (W.pointEquivDegreeOnePlace Q).1
    rw [evalPlace_restrict_eq ϕ K d hx hr (ϕ.twistXRat_ne_C_of_xRat_ne_C hd hnc) P, hPQ]
  calc {pt | evalPoint ϕ K h2 hg hdeg hd hx hr hnc pt = Q}.ncard
      = (f '' {pt | evalPoint ϕ K h2 hg hdeg hd hx hr hnc pt = Q}).ncard :=
        (Set.ncard_image_of_injective _ hf_inj).symm
    _ ≤ {P : {R : Place K F // R.degree = 1} |
          evalPlace ϕ K d hx hr (ϕ.twistXRat_ne_C_of_xRat_ne_C hd hnc) P = Q}.ncard :=
        Set.ncard_le_ncard hsub hfin_places
    _ ≤ Module.finrank (AlgHom.fieldRange φ) F :=
        card_fibre_evalPlace_le ϕ K d hx hr (ϕ.twistXRat_ne_C_of_xRat_ne_C hd hnc) Q

end EvalPointCore

private lemma evalPlace_valX_lt_one_of_xDen_eval_ne_zero
    (h2 : (2 : K) ≠ 0) (hg : Squarefree (Crv.g.map (Int.castRingHom K)))
    (hdeg : 0 < (Crv.g.map (Int.castRingHom K)).natDegree)
    {d : K} (hd : d ≠ 0) [Fact (Irreducible (twistCurvePoly K (Crv.g.map (Int.castRingHom K)) d))]
    (hx : ϕ.xDenK K ≠ 0) (pt : HyperellipticAffinePoint (Crv.g.map (Int.castRingHom K)) d)
    (hxpt : (ϕ.xDenK K).eval pt.t ≠ 0) :
    (placeOfAffinePoint h2 Crv hg hdeg hd pt).1.valuation
      (algebraMap (RatFunc K) (HyperellipticField K (Crv.g.map (Int.castRingHom K)) d)
          (ϕ.twistXRat K d) -
        algebraMap K _ (d * ((ϕ.xNumK K).eval pt.t / (ϕ.xDenK K).eval pt.t))) < 1 := by
  have : FiniteDimensional (RatFunc K) (HyperellipticField K (Crv.g.map (Int.castRingHom K)) d) :=
    HyperellipticField.finiteDimensional_ratFunc
  have : Algebra.IsIntegral (RatFunc K) (HyperellipticField K (Crv.g.map (Int.castRingHom K)) d) :=
    Algebra.IsIntegral.of_finite (RatFunc K) _
  exact place_valuation_rat_sub_eval_lt_one
    (placeOfAffinePoint_restrict h2 Crv hg hdeg hd pt) d hx hxpt

private lemma evalPlace_valY_lt_one_of_frac
    (h2 : (2 : K) ≠ 0) (hg : Squarefree (Crv.g.map (Int.castRingHom K)))
    (hdeg : 0 < (Crv.g.map (Int.castRingHom K)).natDegree)
    {d : K} (hd : d ≠ 0) [Fact (Irreducible (twistCurvePoly K (Crv.g.map (Int.castRingHom K)) d))]
    (hr : ϕ.rDenK K ≠ 0)
    {r₁ r₂ : Polynomial ℤ} (hfrac : r₁ * ϕ.rDen = ϕ.rNum * r₂) (hr₂ : r₂.map (Int.castRingHom K) ≠ 0)
    (pt : HyperellipticAffinePoint (Crv.g.map (Int.castRingHom K)) d)
    (hr₂pt : (r₂.map (Int.castRingHom K)).eval pt.t ≠ 0) :
    let P := placeOfAffinePoint h2 Crv hg hdeg hd pt
    let y₀ : K := d ^ 2 * ((r₁.map (Int.castRingHom K)).eval pt.t /
      (r₂.map (Int.castRingHom K)).eval pt.t) * pt.w
    P.1.valuation (algebraMap (RatFunc K)
        (HyperellipticField K (Crv.g.map (Int.castRingHom K)) d)
          (algebraMap K (RatFunc K) d * ϕ.rRat K) *
        HyperellipticField.genW K (Crv.g.map (Int.castRingHom K)) d - algebraMap K _ y₀) < 1 := by
  have : FiniteDimensional (RatFunc K) (HyperellipticField K (Crv.g.map (Int.castRingHom K)) d) :=
    HyperellipticField.finiteDimensional_ratFunc
  have : Algebra.IsIntegral (RatFunc K) (HyperellipticField K (Crv.g.map (Int.castRingHom K)) d) :=
    Algebra.IsIntegral.of_finite (RatFunc K) _
  let P := placeOfAffinePoint h2 Crv hg hdeg hd pt
  let r₁K := r₁.map (Int.castRingHom K)
  let r₂K := r₂.map (Int.castRingHom K)
  let wgen := HyperellipticField.genW K (Crv.g.map (Int.castRingHom K)) d
  have heq_frac_K : r₁K * ϕ.rDenK K = ϕ.rNumK K * r₂K := by
    have h := congrArg (Polynomial.map (Int.castRingHom K)) hfrac
    simpa only [r₁K, r₂K, Polynomial.map_mul, OddMorphismData.rDenK, OddMorphismData.rNumK] using h
  have hr_rat : ϕ.rRat K = algebraMap K[X] (RatFunc K) r₁K /
      algebraMap K[X] (RatFunc K) r₂K := by
    rw [OddMorphismData.rRat, div_eq_div_iff (RatFunc.algebraMap_ne_zero hr)
      (RatFunc.algebraMap_ne_zero hr₂), ← map_mul, ← map_mul]
    exact congrArg (algebraMap K[X] (RatFunc K)) heq_frac_K.symm
  let F := HyperellipticField K (Crv.g.map (Int.castRingHom K)) d
  let dr : RatFunc K := algebraMap K (RatFunc K) d * ϕ.rRat K
  let r₀ : K := d * (r₁K.eval pt.t / r₂K.eval pt.t)
  have hdr_sub_lt : P.1.valuation (algebraMap (RatFunc K) F dr - algebraMap K F r₀) < 1 := by
    have h := place_valuation_rat_sub_eval_lt_one
      (placeOfAffinePoint_restrict h2 Crv hg hdeg hd pt) d (f := r₁K) hr₂ hr₂pt
    change P.1.valuation (algebraMap (RatFunc K) F dr - algebraMap K F r₀) < 1
    simpa only [dr, r₀, hr_rat] using h
  have hdr_val : P.1.valuation (algebraMap (RatFunc K) F dr) ≤ 1 := by
    rw [show algebraMap (RatFunc K) F dr =
        (algebraMap (RatFunc K) F dr - algebraMap K F r₀) + algebraMap K F r₀ by ring]
    refine (P.1.valuation.map_add _ _).trans (max_le hdr_sub_lt.le ?_)
    rw [← P.1.mem_integers_iff]; exact P.1.algebraMap_mem_integers _
  have hwgen_sub_ord := placeOfAffinePoint_ord_sub_pos h2 Crv hg hdeg hd pt
  have hwgen_sub_lt : P.1.valuation (wgen - algebraMap K F (d * pt.w)) < 1 :=
    (P.1.valuation_lt_one_iff_ord_pos (fun h0 ↦ by
      rw [h0, P.1.ord_zero] at hwgen_sub_ord; exact hwgen_sub_ord.false)).mpr hwgen_sub_ord
  have h1 : P.1.valuation (algebraMap (RatFunc K) F dr * (wgen - algebraMap K F (d * pt.w))) < 1 := by
    rw [map_mul]
    calc P.1.valuation (algebraMap (RatFunc K) F dr) *
          P.1.valuation (wgen - algebraMap K F (d * pt.w))
        ≤ 1 * P.1.valuation (wgen - algebraMap K F (d * pt.w)) := by gcongr
      _ < 1 := by simpa using hwgen_sub_lt
  have h2' : P.1.valuation ((algebraMap (RatFunc K) F dr - algebraMap K F r₀) *
      algebraMap K F (d * pt.w)) < 1 := by
    rw [map_mul]
    have hdw_le : P.1.valuation (algebraMap K F (d * pt.w)) ≤ 1 := by
      rw [← P.1.mem_integers_iff]; exact P.1.algebraMap_mem_integers _
    calc P.1.valuation (algebraMap (RatFunc K) F dr - algebraMap K F r₀) *
          P.1.valuation (algebraMap K F (d * pt.w))
        ≤ P.1.valuation (algebraMap (RatFunc K) F dr - algebraMap K F r₀) * 1 := by gcongr
      _ < 1 := by simpa using hdr_sub_lt
  have hsum_lt := (P.1.valuation.map_add _ _).trans_lt (max_lt h1 h2')
  refine (congrArg P.1.valuation ?_).trans_lt hsum_lt
  have hy0_cast : algebraMap K F (d ^ 2 * (r₁K.eval pt.t / r₂K.eval pt.t) * pt.w) =
      algebraMap K F r₀ * algebraMap K F (d * pt.w) := by
    rw [show d ^ 2 * (r₁K.eval pt.t / r₂K.eval pt.t) * pt.w = r₀ * (d * pt.w) by
      dsimp only [r₀]; ring, map_mul]
  dsimp only [P, dr, wgen]
  rw [hy0_cast]
  ring

lemma evalPoint_eq_evalAffinePoint
    [(E.toWeierstrassCurve K).IsElliptic]
    (h2 : (2 : K) ≠ 0) (hg : Squarefree (Crv.g.map (Int.castRingHom K)))
    (hdeg : 0 < (Crv.g.map (Int.castRingHom K)).natDegree)
    {d : K} (hd : d ≠ 0) [Fact (Irreducible (twistCurvePoly K (Crv.g.map (Int.castRingHom K)) d))]
    [(E.twistCurve d).IsElliptic]
    (hx : ϕ.xDenK K ≠ 0) (hr : ϕ.rDenK K ≠ 0)
    (hnc : ∀ c : K, ϕ.xRat K ≠ RatFunc.C c)
    (pt : HyperellipticAffinePoint (Crv.g.map (Int.castRingHom K)) d)
    (hxpt : (ϕ.xDenK K).eval pt.t ≠ 0) (hrpt : (ϕ.rDenK K).eval pt.t ≠ 0) :
    evalPoint ϕ K h2 hg hdeg hd hx hr hnc pt = ϕ.evalAffinePoint hd pt hxpt hrpt :=
  evalPlace_eq_some_of_valuation_lt_one ϕ K d hx hr
    (ϕ.twistXRat_ne_C_of_xRat_ne_C hd hnc) (placeOfAffinePoint h2 Crv hg hdeg hd pt)
    (WeierstrassCurve.Affine.equation_iff_nonsingular.mp (ϕ.equation_evalAffinePoint pt hxpt hrpt))
    (evalPlace_valX_lt_one_of_xDen_eval_ne_zero ϕ K h2 hg hdeg hd hx pt hxpt)
    (evalPlace_valY_lt_one_of_frac ϕ K h2 hg hdeg hd hr rfl hr pt hrpt)

end EvalPoint

private lemma weierstrass_cast_some {K : Type*} [Field K] {V₁ V₂ : WeierstrassCurve K} (e : V₁ = V₂)
    {x y : K} (hQ : V₁.toAffine.Nonsingular x y) :
    AddEquiv.cast (M := fun V : WeierstrassCurve K ↦ V.toAffine.Point) e (.some x y hQ) =
      .some x y (by subst e; exact hQ) := by
  subst e; rfl

private lemma weierstrass_cast_symm_some {K : Type*} [Field K] {V₁ V₂ : WeierstrassCurve K}
    (e : V₁ = V₂) {x y : K} (hQ : V₂.toAffine.Nonsingular x y) :
    (AddEquiv.cast (M := fun V : WeierstrassCurve K ↦ V.toAffine.Point) e).symm (.some x y hQ) =
      .some x y (by subst e; exact hQ) := by
  subst e; rfl

private lemma affine_cast_some {L : Type*} [Field L] {V₁ V₂ : WeierstrassCurve.Affine L}
    (e : V₁ = V₂) {x y : L} (hQ : V₁.Nonsingular x y) :
    AddEquiv.cast (M := fun V : WeierstrassCurve.Affine L ↦ V.Point) e (.some x y hQ) =
      .some x y (by subst e; exact hQ) := by
  subst e; rfl

section TwistScale

private lemma placeOfAffinePoint_twistScale_comm {K : Type*} [Field K]
    (Crv : HyperellipticCurveData) {d₀ : K} (lam : Kˣ)
    (c : K) :
    (HyperellipticField.twistScaleEquiv (Crv.g.map (Int.castRingHom K)) d₀ lam)
        (algebraMap K (HyperellipticField K (Crv.g.map (Int.castRingHom K)) (d₀ * (lam : K) ^ 2)) c) =
      algebraMap K (HyperellipticField K (Crv.g.map (Int.castRingHom K)) d₀) c := by
  rw [IsScalarTower.algebraMap_apply K (RatFunc K) _,
    (HyperellipticField.twistScaleEquiv (Crv.g.map (Int.castRingHom K)) d₀ lam).commutes,
    ← IsScalarTower.algebraMap_apply K (RatFunc K) _]

section PlaceTwistScale

variable {K : Type*} [Field K] (h2 : (2 : K) ≠ 0) (Crv : HyperellipticCurveData)
  (hg : Squarefree (Crv.g.map (Int.castRingHom K)))
  (hdeg : 0 < (Crv.g.map (Int.castRingHom K)).natDegree)
  {d₀ : K} (hd₀ : d₀ ≠ 0) (lam : Kˣ)
  [Fact (Irreducible (twistCurvePoly K (Crv.g.map (Int.castRingHom K)) d₀))]
  [Fact (Irreducible (twistCurvePoly K (Crv.g.map (Int.castRingHom K)) (d₀ * (lam : K) ^ 2)))]
  (pt : HyperellipticAffinePoint (Crv.g.map (Int.castRingHom K)) (d₀ * (lam : K) ^ 2))

include h2 hg hdeg hd₀

private lemma placeOfAffinePoint_twistScale :
    let gK := Crv.g.map (Int.castRingHom K)
    let τ := HyperellipticField.twistScaleEquiv gK d₀ lam
    let hd₁ : d₀ * (lam : K) ^ 2 ≠ 0 := mul_ne_zero hd₀ (pow_ne_zero 2 lam.ne_zero)
    (placeOfAffinePoint h2 Crv hg hdeg hd₀ (pt.twistScale gK d₀ lam)).1 =
      Place.equivOfRingEquiv (RingEquiv.refl K) τ.toRingEquiv
        (placeOfAffinePoint_twistScale_comm Crv lam)
        (placeOfAffinePoint h2 Crv hg hdeg hd₁ pt).1 := by
  intro gK τ hd₁
  let F₁ := HyperellipticField K gK (d₀ * (lam : K) ^ 2)
  let F₀ := HyperellipticField K gK d₀
  let P₁ := placeOfAffinePoint h2 Crv hg hdeg hd₁ pt
  let pt₀ := pt.twistScale gK d₀ lam
  have hfinD₀ : FiniteDimensional (RatFunc K) F₀ := HyperellipticField.finiteDimensional_ratFunc
  have hInt₀ : Algebra.IsIntegral (RatFunc K) F₀ := Algebra.IsIntegral.of_finite (RatFunc K) _
  have hfinD₁ : FiniteDimensional (RatFunc K) F₁ := HyperellipticField.finiteDimensional_ratFunc
  have hInt₁ : Algebra.IsIntegral (RatFunc K) F₁ := Algebra.IsIntegral.of_finite (RatFunc K) _
  let Q := Place.equivOfRingEquiv (RingEquiv.refl K) τ.toRingEquiv
    (placeOfAffinePoint_twistScale_comm Crv lam) P₁.1
  refine placeOfAffinePoint_eq_of_restrict_ord h2 Crv hg hdeg hd₀ pt₀ (P := Q) ?_ ?_
  · rw [Place.restrict_eq_iff_isEquiv_comap]
    have hval_eq : Q.valuation.comap (algebraMap (RatFunc K) F₀) =
        P₁.1.valuation.comap (algebraMap (RatFunc K) F₁) := by
      ext r
      dsimp only [Q, Valuation.comap_apply]
      rw [Place.valuation_equivOfRingEquiv (RingEquiv.refl K) τ.toRingEquiv
        (placeOfAffinePoint_twistScale_comm Crv lam) P₁.1]
      change P₁.1.valuation (τ.symm (algebraMap (RatFunc K) F₀ r)) =
        P₁.1.valuation (algebraMap (RatFunc K) F₁ r)
      rw [show τ.symm (algebraMap (RatFunc K) F₀ r) = algebraMap (RatFunc K) F₁ r from
        τ.injective (by rw [τ.apply_symm_apply, τ.commutes])]
    have heqv₁ : (P₁.1.valuation.comap (algebraMap (RatFunc K) F₁)).IsEquiv
        (Place.adicOfIrreducible (Polynomial.irreducible_X_sub_C pt₀.t)).valuation := by
      rw [show pt₀.t = pt.t from HyperellipticAffinePoint.twistScale_t gK d₀ lam pt,
        ← placeOfAffinePoint_restrict h2 Crv hg hdeg hd₁ pt]
      exact (Place.restrict_eq_iff_isEquiv_comap K (RatFunc K) P₁.1 _).mp rfl
    change (Q.valuation.comap (algebraMap (RatFunc K) F₀)).IsEquiv _
    dsimp only [F₀, F₁, gK] at hval_eq heqv₁ ⊢
    rwa [hval_eq]
  · have hτ_genW : τ.symm (HyperellipticField.genW K gK d₀) =
        algebraMap K F₁ ((lam⁻¹ : Kˣ) : K) * HyperellipticField.genW K gK (d₀ * (lam : K) ^ 2) :=
      τ.injective (by
        rw [τ.apply_symm_apply, map_mul, IsScalarTower.algebraMap_apply K (RatFunc K) F₁,
          τ.commutes, ← IsScalarTower.algebraMap_apply K (RatFunc K) F₀,
          HyperellipticField.twistScaleEquiv_genW, ← mul_assoc, ← map_mul,
          Units.inv_mul, map_one, one_mul])
    have hdiff_τ : τ.symm (HyperellipticField.genW K gK d₀ - algebraMap K F₀ (d₀ * pt₀.w)) =
        algebraMap K F₁ ((lam⁻¹ : Kˣ) : K) *
          (HyperellipticField.genW K gK (d₀ * (lam : K) ^ 2) -
            algebraMap K F₁ (d₀ * (lam : K) ^ 2 * pt.w)) := by
      rw [map_sub, hτ_genW,
        show τ.symm (algebraMap K F₀ (d₀ * pt₀.w)) = algebraMap K F₁ (d₀ * pt₀.w) from
          τ.injective (by
            rw [τ.apply_symm_apply, IsScalarTower.algebraMap_apply K (RatFunc K) F₁,
              τ.commutes, ← IsScalarTower.algebraMap_apply K (RatFunc K) F₀]),
        show d₀ * pt₀.w = (lam⁻¹ : Kˣ) * (d₀ * (lam : K) ^ 2 * pt.w) by
          dsimp only [pt₀]; rw [HyperellipticAffinePoint.twistScale_w, Units.val_inv_eq_inv_val]
          field_simp [lam.ne_zero],
        map_mul]
      ring
    dsimp only [Q]
    rw [Place.ord_equivOfRingEquiv (RingEquiv.refl K) τ.toRingEquiv
      (placeOfAffinePoint_twistScale_comm Crv lam) P₁.1]
    change 0 < P₁.1.ord (τ.symm (HyperellipticField.genW K gK d₀ - algebraMap K F₀ (d₀ * pt₀.w)))
    rw [hdiff_τ, P₁.1.ord_mul (by simp) (fun h0 ↦ by
      have hord := placeOfAffinePoint_ord_sub_pos h2 Crv hg hdeg hd₁ pt
      rw [h0, P₁.1.ord_zero] at hord; exact hord.false),
      P₁.1.ord_algebraMap ((lam⁻¹ : Kˣ) : K), zero_add]
    exact placeOfAffinePoint_ord_sub_pos h2 Crv hg hdeg hd₁ pt

private lemma placeOfAffinePoint_twistScale_ord
    (z : HyperellipticField K (Crv.g.map (Int.castRingHom K)) d₀) :
    (placeOfAffinePoint h2 Crv hg hdeg hd₀
        (pt.twistScale (Crv.g.map (Int.castRingHom K)) d₀ lam)).1.ord z =
      (placeOfAffinePoint h2 Crv hg hdeg (mul_ne_zero hd₀ (pow_ne_zero 2 lam.ne_zero)) pt).1.ord
        ((HyperellipticField.twistScaleEquiv (Crv.g.map (Int.castRingHom K)) d₀ lam).symm z) := by
  rw [placeOfAffinePoint_twistScale h2 Crv hg hdeg hd₀ lam pt]
  exact Place.ord_equivOfRingEquiv (RingEquiv.refl K) _
    (placeOfAffinePoint_twistScale_comm Crv lam)
    (placeOfAffinePoint h2 Crv hg hdeg (mul_ne_zero hd₀ (pow_ne_zero 2 lam.ne_zero)) pt).1 z

private lemma placeOfAffinePoint_twistScale_valuation
    (z : HyperellipticField K (Crv.g.map (Int.castRingHom K)) d₀) :
    (placeOfAffinePoint h2 Crv hg hdeg hd₀
        (pt.twistScale (Crv.g.map (Int.castRingHom K)) d₀ lam)).1.valuation z =
      (placeOfAffinePoint h2 Crv hg hdeg (mul_ne_zero hd₀ (pow_ne_zero 2 lam.ne_zero)) pt).1.valuation
        ((HyperellipticField.twistScaleEquiv (Crv.g.map (Int.castRingHom K)) d₀ lam).symm z) := by
  rw [placeOfAffinePoint_twistScale h2 Crv hg hdeg hd₀ lam pt]
  exact Place.valuation_equivOfRingEquiv (RingEquiv.refl K) _
    (placeOfAffinePoint_twistScale_comm Crv lam)
    (placeOfAffinePoint h2 Crv hg hdeg (mul_ne_zero hd₀ (pow_ne_zero 2 lam.ne_zero)) pt).1 z

end PlaceTwistScale

section EvalTwistScale

variable {E : EllipticModelℤ} {Crv : HyperellipticCurveData} (ϕ : OddMorphismData E Crv.g)

private lemma twistScaleEquiv_symm_sub_x {K : Type*} [Field K]
    {d₀ : K} (lam : Kˣ)
    [Fact (Irreducible (twistCurvePoly K (Crv.g.map (Int.castRingHom K)) d₀))]
    [Fact (Irreducible (twistCurvePoly K (Crv.g.map (Int.castRingHom K)) (d₀ * (lam : K) ^ 2)))]
    (x' : K) :
    let gK := Crv.g.map (Int.castRingHom K)
    let τ := HyperellipticField.twistScaleEquiv gK d₀ lam
    τ.symm (algebraMap (RatFunc K) (HyperellipticField K gK d₀) (ϕ.twistXRat K d₀) -
        algebraMap K (HyperellipticField K gK d₀) (((lam⁻¹ : Kˣ) : K) ^ 2 * x')) =
      algebraMap K (HyperellipticField K gK (d₀ * (lam : K) ^ 2)) (((lam⁻¹ : Kˣ) : K) ^ 2) *
        (algebraMap (RatFunc K) (HyperellipticField K gK (d₀ * (lam : K) ^ 2))
            (ϕ.twistXRat K (d₀ * (lam : K) ^ 2)) -
          algebraMap K (HyperellipticField K gK (d₀ * (lam : K) ^ 2)) x') := by
  intro gK τ
  have hτ_K : ∀ c : K,
      τ (algebraMap K (HyperellipticField K gK (d₀ * (lam : K) ^ 2)) c) =
        algebraMap K (HyperellipticField K gK d₀) c := fun c ↦ by
    rw [IsScalarTower.algebraMap_apply K (RatFunc K) _, τ.commutes,
      ← IsScalarTower.algebraMap_apply K (RatFunc K) _]
  have hrat_eq : ϕ.twistXRat K d₀ =
      algebraMap K (RatFunc K) (((lam⁻¹ : Kˣ) : K) ^ 2) * ϕ.twistXRat K (d₀ * (lam : K) ^ 2) := by
    simp only [OddMorphismData.twistXRat, map_mul, map_pow, Units.val_inv_eq_inv_val, map_inv₀]
    field_simp [(by simp : (algebraMap K (RatFunc K) (lam : K)) ≠ 0)]
  apply τ.injective
  rw [τ.apply_symm_apply]
  simp only [map_mul, map_sub, τ.commutes, hτ_K]
  rw [hrat_eq, map_mul (algebraMap (RatFunc K) (HyperellipticField K gK d₀)),
    ← IsScalarTower.algebraMap_apply K (RatFunc K) (HyperellipticField K gK d₀)]
  ring

private lemma twistScaleEquiv_symm_sub_y {K : Type*} [Field K]
    {d₀ : K} (lam : Kˣ)
    [Fact (Irreducible (twistCurvePoly K (Crv.g.map (Int.castRingHom K)) d₀))]
    [Fact (Irreducible (twistCurvePoly K (Crv.g.map (Int.castRingHom K)) (d₀ * (lam : K) ^ 2)))]
    (y' : K) :
    let gK := Crv.g.map (Int.castRingHom K)
    let τ := HyperellipticField.twistScaleEquiv gK d₀ lam
    τ.symm (algebraMap (RatFunc K) (HyperellipticField K gK d₀)
          (algebraMap K (RatFunc K) d₀ * ϕ.rRat K) * HyperellipticField.genW K gK d₀ -
        algebraMap K (HyperellipticField K gK d₀) (((lam⁻¹ : Kˣ) : K) ^ 3 * y')) =
      algebraMap K (HyperellipticField K gK (d₀ * (lam : K) ^ 2)) (((lam⁻¹ : Kˣ) : K) ^ 3) *
        (algebraMap (RatFunc K) (HyperellipticField K gK (d₀ * (lam : K) ^ 2))
            (algebraMap K (RatFunc K) (d₀ * (lam : K) ^ 2) * ϕ.rRat K) *
            HyperellipticField.genW K gK (d₀ * (lam : K) ^ 2) -
          algebraMap K (HyperellipticField K gK (d₀ * (lam : K) ^ 2)) y') := by
  intro gK τ
  have hτ_K : ∀ c : K,
      τ (algebraMap K (HyperellipticField K gK (d₀ * (lam : K) ^ 2)) c) =
        algebraMap K (HyperellipticField K gK d₀) c := fun c ↦ by
    rw [IsScalarTower.algebraMap_apply K (RatFunc K) _, τ.commutes,
      ← IsScalarTower.algebraMap_apply K (RatFunc K) _]
  apply τ.injective
  rw [τ.apply_symm_apply]
  simp only [map_mul, map_sub, τ.commutes, hτ_K,
    ← IsScalarTower.algebraMap_apply K (RatFunc K) (HyperellipticField K gK d₀),
    map_pow, Units.val_inv_eq_inv_val, map_inv₀]
  dsimp only [τ]
  rw [HyperellipticField.twistScaleEquiv_genW]
  field_simp [(by simp : algebraMap K (HyperellipticField K gK d₀) (lam : K) ≠ 0)]

private lemma evalPoint_twistScale_zero (K : Type*) [Field K]
    (h2 : (2 : K) ≠ 0) (hg : Squarefree (Crv.g.map (Int.castRingHom K)))
    (hdeg : 0 < (Crv.g.map (Int.castRingHom K)).natDegree)
    {d₀ : K} (hd₀ : d₀ ≠ 0) (lam : Kˣ)
    [Fact (Irreducible (twistCurvePoly K (Crv.g.map (Int.castRingHom K)) d₀))]
    [Fact (Irreducible (twistCurvePoly K (Crv.g.map (Int.castRingHom K)) (d₀ * (lam : K) ^ 2)))]
    [(E.twistCurve d₀).IsElliptic]
    [(E.twistCurve (d₀ * (lam : K) ^ 2)).IsElliptic]
    (hx : ϕ.xDenK K ≠ 0) (hr : ϕ.rDenK K ≠ 0)
    (hnc : ∀ c : K, ϕ.xRat K ≠ RatFunc.C c)
    (pt : HyperellipticAffinePoint (Crv.g.map (Int.castRingHom K)) (d₀ * (lam : K) ^ 2))
    (hzero : evalPoint ϕ K h2 hg hdeg (mul_ne_zero hd₀ (pow_ne_zero 2 lam.ne_zero)) hx hr hnc pt =
      .zero) :
    twistScaleEllipticPoint E d₀ lam
        (evalPoint ϕ K h2 hg hdeg (mul_ne_zero hd₀ (pow_ne_zero 2 lam.ne_zero)) hx hr hnc pt) =
      evalPoint ϕ K h2 hg hdeg hd₀ hx hr hnc
        (pt.twistScale (Crv.g.map (Int.castRingHom K)) d₀ lam) := by
  let gK := Crv.g.map (Int.castRingHom K)
  let d₁ := d₀ * (lam : K) ^ 2
  have hd₁ : d₁ ≠ 0 := mul_ne_zero hd₀ (pow_ne_zero 2 lam.ne_zero)
  let F₁ := HyperellipticField K gK d₁
  let F₀ := HyperellipticField K gK d₀
  let W₁ := (E.twistCurve d₁).toAffine
  let τ : F₁ ≃ₐ[RatFunc K] F₀ := HyperellipticField.twistScaleEquiv gK d₀ lam
  let P₁ := placeOfAffinePoint h2 Crv hg hdeg hd₁ pt
  let pt₀ := pt.twistScale gK d₀ lam
  let P₀ := placeOfAffinePoint h2 Crv hg hdeg hd₀ pt₀
  let φ₁ := ϕ.pullbackAlgHom K d₁ hx hr (ϕ.twistXRat_ne_C_of_xRat_ne_C hd₁ hnc)
  let _ : Algebra W₁.FunctionField F₁ := φ₁.toRingHom.toAlgebra
  have : IsScalarTower K W₁.FunctionField F₁ :=
    IsScalarTower.of_algebraMap_eq fun x ↦ (φ₁.commutes x).symm
  have : FiniteDimensional W₁.FunctionField F₁ :=
    finiteDimensional_of_algHom_functionField W₁ HyperellipticField.isFunctionField φ₁
  have hPW₁ : P₁.1.restrict K W₁.FunctionField = Place.infinity W₁ := by
    have := evalPlace_restrict_eq ϕ K d₁ hx hr (ϕ.twistXRat_ne_C_of_xRat_ne_C hd₁ hnc) P₁
    dsimp only at this
    rwa [show evalPlace ϕ K d₁ hx hr _ P₁ = .zero from hzero, coe_pointEquivDegreeOnePlace_zero] at this
  have hW_ord : (P₁.1.restrict K W₁.FunctionField).ord W₁.genericX < 0 := by
    rw [hPW₁]
    have hne0 : W₁.genericX ≠ 0 := fun h0 ↦ by
      have := W₁.infinityPlace_genericX; rw [h0, map_zero] at this
      exact WithZero.exp_ne_zero this.symm
    have heq : (Place.infinity W₁).ord W₁.genericX = -2 :=
      (Place.ord_eq_iff_valuation_eq_exp_neg (Place.infinity W₁) hne0).mpr (by
        rw [Place.valuation_infinity, WeierstrassCurve.Affine.infinityPlace_genericX]; norm_num)
    omega
  have hP₁_neg : P₁.1.ord (algebraMap (RatFunc K) F₁ (ϕ.twistXRat K d₁)) < 0 := by
    have hmul := Place.ord_algebraMap_restrict K W₁.FunctionField P₁.1 W₁.genericX
    have he_pos : (0 : ℤ) < Place.ramificationIdx W₁.FunctionField P₁.1 := by
      exact_mod_cast Place.ramificationIdx_pos W₁.FunctionField P₁.1
    change P₁.1.ord (φ₁ W₁.genericX) = _ at hmul
    rw [ϕ.pullbackAlgHom_genericX K d₁ hx hr (ϕ.twistXRat_ne_C_of_xRat_ne_C hd₁ hnc)] at hmul
    rw [hmul]; exact mul_neg_of_pos_of_neg he_pos hW_ord
  have hP₀_neg : P₀.1.ord (algebraMap (RatFunc K) F₀ (ϕ.twistXRat K d₀)) < 0 := by
    rw [placeOfAffinePoint_twistScale_ord h2 Crv hg hdeg hd₀ lam pt]
    have hrat_eq : ϕ.twistXRat K d₀ =
        algebraMap K (RatFunc K) (((lam⁻¹ : Kˣ) : K) ^ 2) * ϕ.twistXRat K d₁ := by
      simp only [OddMorphismData.twistXRat, d₁, map_mul, map_pow, Units.val_inv_eq_inv_val, map_inv₀]
      field_simp [(by simp : (algebraMap K (RatFunc K) (lam : K)) ≠ 0)]
    have hcomm2 : τ.symm (algebraMap (RatFunc K) F₀ (ϕ.twistXRat K d₀)) =
        algebraMap K F₁ (((lam⁻¹ : Kˣ) : K) ^ 2) * algebraMap (RatFunc K) F₁ (ϕ.twistXRat K d₁) :=
      τ.injective (by
        rw [τ.apply_symm_apply, map_mul, IsScalarTower.algebraMap_apply K (RatFunc K) F₁,
          τ.commutes, τ.commutes, ← IsScalarTower.algebraMap_apply K (RatFunc K) F₀,
          hrat_eq, map_mul, IsScalarTower.algebraMap_apply K (RatFunc K) F₀])
    change P₁.1.ord (τ.symm (algebraMap (RatFunc K) F₀ (ϕ.twistXRat K d₀))) < 0
    rw [hcomm2, P₁.1.ord_mul (by simp) (fun h0 ↦ by
      rw [h0, P₁.1.ord_zero] at hP₁_neg; exact hP₁_neg.false), P₁.1.ord_algebraMap, zero_add]
    exact hP₁_neg
  have hP₀_zero := evalPlace_eq_zero_of_ord_genericX_neg ϕ K d₀ hx hr
    (ϕ.twistXRat_ne_C_of_xRat_ne_C hd₀ hnc) P₀ hP₀_neg
  rw [hzero, show (WeierstrassCurve.Affine.Point.zero :
    (E.twistCurve (d₀ * (lam : K) ^ 2)).toAffine.Point) = 0 from rfl, map_zero]
  exact hP₀_zero.symm

lemma evalPoint_twistScale (K : Type*) [Field K]
    [(E.toWeierstrassCurve K).IsElliptic]
    (h2 : (2 : K) ≠ 0) (hg : Squarefree (Crv.g.map (Int.castRingHom K)))
    (hdeg : 0 < (Crv.g.map (Int.castRingHom K)).natDegree)
    {d₀ : K} (hd₀ : d₀ ≠ 0) (lam : Kˣ)
    [Fact (Irreducible (twistCurvePoly K (Crv.g.map (Int.castRingHom K)) d₀))]
    [Fact (Irreducible (twistCurvePoly K (Crv.g.map (Int.castRingHom K)) (d₀ * (lam : K) ^ 2)))]
    (hx : ϕ.xDenK K ≠ 0) (hr : ϕ.rDenK K ≠ 0)
    (hnc : ∀ c : K, ϕ.xRat K ≠ RatFunc.C c)
    (pt : HyperellipticAffinePoint (Crv.g.map (Int.castRingHom K)) (d₀ * (lam : K) ^ 2)) :
    have : (E.twistCurve d₀).IsElliptic := isElliptic_twist_of_isElliptic E hd₀
    have : (E.twistCurve (d₀ * (lam : K) ^ 2)).IsElliptic :=
      isElliptic_twist_of_isElliptic E (mul_ne_zero hd₀ (pow_ne_zero 2 lam.ne_zero))
    twistScaleEllipticPoint E d₀ lam
        (evalPoint ϕ K h2 hg hdeg (mul_ne_zero hd₀ (pow_ne_zero 2 lam.ne_zero)) hx hr hnc pt) =
      evalPoint ϕ K h2 hg hdeg hd₀ hx hr hnc
        (pt.twistScale (Crv.g.map (Int.castRingHom K)) d₀ lam) := by
  intro hEll₀ hEll₁
  let gK := Crv.g.map (Int.castRingHom K)
  let d₁ := d₀ * (lam : K) ^ 2
  have hd₁ : d₁ ≠ 0 := mul_ne_zero hd₀ (pow_ne_zero 2 lam.ne_zero)
  let F₁ := HyperellipticField K gK d₁
  let F₀ := HyperellipticField K gK d₀
  let W₁ := (E.twistCurve d₁).toAffine
  let W₀ := (E.twistCurve d₀).toAffine
  let P₁ := placeOfAffinePoint h2 Crv hg hdeg hd₁ pt
  let pt₀ := pt.twistScale gK d₀ lam
  let P₀ := placeOfAffinePoint h2 Crv hg hdeg hd₀ pt₀
  let φ₁ := ϕ.pullbackAlgHom K d₁ hx hr (ϕ.twistXRat_ne_C_of_xRat_ne_C hd₁ hnc)
  let _ : Algebra W₁.FunctionField F₁ := φ₁.toRingHom.toAlgebra
  have : IsScalarTower K W₁.FunctionField F₁ :=
    IsScalarTower.of_algebraMap_eq fun x ↦ (φ₁.commutes x).symm
  have : FiniteDimensional W₁.FunctionField F₁ :=
    finiteDimensional_of_algHom_functionField W₁ HyperellipticField.isFunctionField φ₁
  rcases hQ₁_cases : evalPoint ϕ K h2 hg hdeg hd₁ hx hr hnc pt with _ | ⟨x', y', hns'⟩
  · have hres := evalPoint_twistScale_zero ϕ K h2 hg hdeg hd₀ lam hx hr hnc pt hQ₁_cases
    rwa [hQ₁_cases] at hres
  · have hPW_eq : P₁.1.restrict K W₁.FunctionField =
        Place.ofPrime K W₁.FunctionField (CoordinateRing.pointPlace hns'.left) := by
      have hPW₁ := evalPlace_restrict_eq ϕ K d₁ hx hr (ϕ.twistXRat_ne_C_of_xRat_ne_C hd₁ hnc) P₁
      rw [hPW₁]
      change (W₁.pointEquivDegreeOnePlace (evalPoint ϕ K h2 hg hdeg hd₁ hx hr hnc pt)).1 = _
      rw [hQ₁_cases, coe_pointEquivDegreeOnePlace_some]
    have hcomap_lt : ∀ z : W₁.FunctionField,
        (P₁.1.restrict K W₁.FunctionField).valuation z < 1 → P₁.1.valuation (φ₁ z) < 1 := by
      intro z hz
      have hequiv : (P₁.1.valuation.comap (φ₁ : W₁.FunctionField →+* F₁)).IsEquiv
          (P₁.1.restrict K W₁.FunctionField).valuation :=
        (Place.restrict_eq_iff_isEquiv_comap K W₁.FunctionField P₁.1 _).mp rfl
      exact hequiv.lt_one_iff_lt_one.mpr hz
    have hvalX₁ : P₁.1.valuation (algebraMap (RatFunc K) F₁ (ϕ.twistXRat K d₁) -
        algebraMap K F₁ x') < 1 := by
      have h := hcomap_lt _ (hPW_eq ▸ WeierstrassCurve.Affine.valuation_pointPlace_genericX_sub_lt_one W₁ hns'.left)
      rwa [map_sub, ϕ.pullbackAlgHom_genericX, φ₁.commutes] at h
    have hvalY₁ : P₁.1.valuation (algebraMap (RatFunc K) F₁ (algebraMap K (RatFunc K) d₁ * ϕ.rRat K) *
        HyperellipticField.genW K gK d₁ - algebraMap K F₁ y') < 1 := by
      have h := hcomap_lt _ (hPW_eq ▸ WeierstrassCurve.Affine.valuation_pointPlace_genericY_sub_lt_one W₁ hns'.left)
      rwa [map_sub, ϕ.pullbackAlgHom_genericY, φ₁.commutes] at h
    let x₀ : K := ((lam⁻¹ : Kˣ) : K) ^ 2 * x'
    let y₀ : K := ((lam⁻¹ : Kˣ) : K) ^ 3 * y'
    have hns₀ : W₀.Nonsingular x₀ y₀ := by
      have hvar := twistPointAddEquiv_symm_some E hd₀ (by dsimp only [d₁]; ring) lam.ne_zero hns'
      simpa [W₀, x₀, y₀, Units.val_inv_eq_inv_val] using hvar.1
    have hvalX₀ : P₀.1.valuation (algebraMap (RatFunc K) F₀ (ϕ.twistXRat K d₀) -
        algebraMap K F₀ x₀) < 1 := by
      rw [placeOfAffinePoint_twistScale_valuation h2 Crv hg hdeg hd₀ lam pt,
        twistScaleEquiv_symm_sub_x ϕ lam x', map_mul,
        P₁.1.isTrivialOn.eq_one _ (pow_ne_zero 2 lam⁻¹.ne_zero), one_mul]
      exact hvalX₁
    have hvalY₀ : P₀.1.valuation (algebraMap (RatFunc K) F₀ (algebraMap K (RatFunc K) d₀ * ϕ.rRat K) *
        HyperellipticField.genW K gK d₀ - algebraMap K F₀ y₀) < 1 := by
      rw [placeOfAffinePoint_twistScale_valuation h2 Crv hg hdeg hd₀ lam pt,
        twistScaleEquiv_symm_sub_y ϕ lam y', map_mul,
        P₁.1.isTrivialOn.eq_one _ (pow_ne_zero 3 lam⁻¹.ne_zero), one_mul]
      exact hvalY₁
    dsimp only [evalPoint, pt₀]
    rw [evalPlace_eq_some_of_valuation_lt_one ϕ K d₀ hx hr
      (ϕ.twistXRat_ne_C_of_xRat_ne_C hd₀ hnc) P₀ hns₀ hvalX₀ hvalY₀]
    apply (twistScaleEllipticPoint E d₀ lam).eq_symm_apply.mp
    dsimp only [twistScaleEllipticPoint, AddEquiv.symm_trans_apply, AddEquiv.symm_symm]
    rw [weierstrass_cast_symm_some, WeierstrassCurve.Affine.Point.coe_addEquivVariableChange,
      WeierstrassCurve.Affine.Point.equivVariableChange_some]
    congr 1 <;> simp [x₀, y₀, Units.val_inv_eq_inv_val]

end EvalTwistScale

end TwistScale

end HyperellipticPlaces

/-! ## Section 2: Normalized Rational Fractions, Reduction Mod `p`, and Lemma 3.1 -/

section NormalizedFractionsAndLemma31

open TauCeti

lemma curve_sqfree_of_charZero (Crv : HyperellipticCurveData) (K : Type*) [Field K]
    [CharZero K] : Squarefree (Crv.g.map (Int.castRingHom K)) := by
  have hsepℚ : (Crv.g.map (Int.castRingHom ℚ)).Separable :=
    PerfectField.separable_iff_squarefree.mpr Crv.sqfree_rat
  rw [show Crv.g.map (Int.castRingHom K) = (Crv.g.map (Int.castRingHom ℚ)).map (algebraMap ℚ K) by
    rw [Polynomial.map_map]; congr 1; ext n; simp]
  exact hsepℚ.map.squarefree

private lemma isCoprime_of_isUnit_left {R : Type*} [CommRing R] {a b : R} (ha : IsUnit a) :
    IsCoprime a b :=
  ⟨(ha.unit⁻¹ : Rˣ), 0, by simp⟩

section PadicIntPolyEval

variable {p : ℕ} [Fact p.Prime]

lemma padicInt_eval_coe (q : Polynomial ℤ) (t : ℤ_[p]) :
    (((q.map (Int.castRingHom ℤ_[p])).eval t : ℤ_[p]) : ℚ_[p]) =
      (q.map (Int.castRingHom ℚ_[p])).eval (t : ℚ_[p]) := by
  have h : q.map (Int.castRingHom ℚ_[p]) =
      (q.map (Int.castRingHom ℤ_[p])).map (algebraMap ℤ_[p] ℚ_[p]) := by
    rw [Polynomial.map_map]; congr 1
  change algebraMap ℤ_[p] ℚ_[p] ((q.map (Int.castRingHom ℤ_[p])).eval t) =
    (q.map (Int.castRingHom ℚ_[p])).eval (algebraMap ℤ_[p] ℚ_[p] t)
  rw [h, Polynomial.eval_map_apply]

lemma padicInt_eval_toZMod (q : Polynomial ℤ) (t : ℤ_[p]) :
    PadicInt.toZMod ((q.map (Int.castRingHom ℤ_[p])).eval t) =
      (q.map (Int.castRingHom (ZMod p))).eval t.toZMod := by
  have h : q.map (Int.castRingHom (ZMod p)) =
      (q.map (Int.castRingHom ℤ_[p])).map PadicInt.toZMod := by
    rw [Polynomial.map_map]; congr 1; ext n; simp
  rw [h, Polynomial.eval_map_apply]

private lemma padicInt_eval_div_lift (q : Polynomial ℤ) (t : ℤ_[p])
    (hz : (q.map (Int.castRingHom (ZMod p))).eval t.toZMod ≠ 0) :
    (q.map (Int.castRingHom ℚ_[p])).eval (t : ℚ_[p]) ≠ 0 ∧
      ∃ u : ℤ_[p], (u : ℚ_[p]) = ((q.map (Int.castRingHom ℚ_[p])).eval (t : ℚ_[p]))⁻¹ ∧
        u.toZMod = ((q.map (Int.castRingHom (ZMod p))).eval t.toZMod)⁻¹ := by
  let qℤ := (q.map (Int.castRingHom ℤ_[p])).eval t
  have hzm : qℤ.toZMod = (q.map (Int.castRingHom (ZMod p))).eval t.toZMod := padicInt_eval_toZMod q t
  have hcoe : (qℤ : ℚ_[p]) = (q.map (Int.castRingHom ℚ_[p])).eval (t : ℚ_[p]) := padicInt_eval_coe q t
  have hu : IsUnit qℤ := by
    rw [← not_not (a := IsUnit qℤ), ← padicInt_toZMod_eq_zero_iff, hzm]; exact hz
  have hq0 : (qℤ : ℚ_[p]) ≠ 0 := fun h0 ↦ by
    have hqℤ0 : qℤ = 0 := PadicInt.coe_inj.mp h0
    exact hz (by rw [← hzm, hqℤ0, map_zero])
  refine ⟨hcoe ▸ hq0, ((hu.unit⁻¹ : ℤ_[p]ˣ) : ℤ_[p]), ?_, ?_⟩
  · rw [← hcoe]; exact eq_inv_of_mul_eq_one_left (by
      calc ((hu.unit⁻¹ : ℤ_[p]ˣ) : ℚ_[p]) * (qℤ : ℚ_[p])
          = (((hu.unit⁻¹ * hu.unit : ℤ_[p]ˣ) : ℤ_[p]) : ℚ_[p]) := by push_cast; rfl
        _ = 1 := by simp)
  · rw [← hzm]; exact eq_inv_of_mul_eq_one_left (by
      calc PadicInt.toZMod ((hu.unit⁻¹ : ℤ_[p]ˣ) : ℤ_[p]) * qℤ.toZMod
          = PadicInt.toZMod ((hu.unit⁻¹ * hu.unit : ℤ_[p]ˣ) : ℤ_[p]) := by rw [← map_mul]; rfl
        _ = 1 := by simp)

end PadicIntPolyEval

private lemma multiplicity_le_of_dvd_right {R : Type*} [CommMonoidWithZero R]
    {a b c : R} (hfm : FiniteMultiplicity a c) (h : b ∣ c) :
    multiplicity a b ≤ multiplicity a c := by
  rw [← Nat.cast_le (α := ℕ∞), ← (hfm.of_dvd h).emultiplicity_eq_multiplicity,
    ← hfm.emultiplicity_eq_multiplicity]
  exact emultiplicity_le_emultiplicity_of_dvd_right h

/-- Normalized integer rational representation `p / q = (m * a₀) / (n * b₀)` in `ℚ(X)`,
where `a₀, b₀ ∈ ℤ[X]` are primitive polynomials coprime in `ℚ[X]`, `n > 0`, and `gcd(|m|, n) = 1`. -/
structure NormalizedFrac (p q : Polynomial ℤ) where
  /-- Integer numerator scalar factor `m`. -/
  m : ℤ
  /-- Positive natural denominator scalar factor `n`. -/
  n : ℕ
  /-- Primitive integer numerator polynomial `a₀`. -/
  a₀ : Polynomial ℤ
  /-- Primitive integer denominator polynomial `b₀`. -/
  b₀ : Polynomial ℤ
  hn_pos : 0 < n
  hcop_mn : Nat.Coprime m.natAbs n
  ha₀_prim : a₀.IsPrimitive
  hb₀_prim : b₀.IsPrimitive
  ha₀_ne : a₀ ≠ 0
  hb₀_ne : b₀ ≠ 0
  hcop_ab : IsCoprime (a₀.map (Int.castRingHom ℚ)) (b₀.map (Int.castRingHom ℚ))
  heq : (Polynomial.C m * a₀) * q = p * (Polynomial.C (n : ℤ) * b₀)

namespace NormalizedFrac

section NormalizedFracAPI

variable {p q : Polynomial ℤ} (f : NormalizedFrac p q)

/-- The normalized integer numerator polynomial `C m * a₀`. -/
noncomputable def num : Polynomial ℤ := Polynomial.C f.m * f.a₀

/-- The normalized integer denominator polynomial `C n * b₀`. -/
noncomputable def den : Polynomial ℤ := Polynomial.C (f.n : ℤ) * f.b₀

lemma den_ne_zero : f.den ≠ 0 :=
  mul_ne_zero (Polynomial.C_ne_zero.mpr (Int.natCast_ne_zero.mpr f.hn_pos.ne')) f.hb₀_ne

lemma num_ne_zero (hm : f.m ≠ 0) : f.num ≠ 0 :=
  mul_ne_zero (Polynomial.C_ne_zero.mpr hm) f.ha₀_ne

lemma heq' : f.num * q = p * f.den := f.heq

lemma map_field_eq (K : Type*) [Field K] :
    f.num.map (Int.castRingHom K) * q.map (Int.castRingHom K) =
      p.map (Int.castRingHom K) * f.den.map (Int.castRingHom K) := by
  simpa only [num, den, Polynomial.map_mul] using congrArg (Polynomial.map (Int.castRingHom K)) f.heq

end NormalizedFracAPI

end NormalizedFrac

lemma clear_rat_poly_denom (uℚ : Polynomial ℚ) (hu0 : uℚ ≠ 0) :
    ∃ D : ℕ, ∃ uℤ : Polynomial ℤ, 0 < D ∧ uℤ ≠ 0 ∧
      uℤ.map (Int.castRingHom ℚ) = Polynomial.C (D : ℚ) * uℚ := by
  let D : ℕ := ∏ i ∈ uℚ.support, (uℚ.coeff i).den
  have hD_pos : 0 < D := Finset.prod_pos fun i _ ↦ (uℚ.coeff i).pos
  let uℤ : Polynomial ℤ :=
    ∑ i ∈ uℚ.support, Polynomial.monomial i ((uℚ.coeff i).num * ↑(D / (uℚ.coeff i).den))
  have hmap : uℤ.map (Int.castRingHom ℚ) = Polynomial.C (D : ℚ) * uℚ := by
    ext k
    simp only [uℤ, Polynomial.coeff_map, Int.coe_castRingHom, Polynomial.coeff_C_mul,
      Polynomial.finsetSum_coeff, Polynomial.coeff_monomial, Finsupp.single_apply,
      Finset.sum_ite_eq']
    split_ifs with hk
    · have hdvd : (uℚ.coeff k).den ∣ D := Finset.dvd_prod_of_mem _ hk
      have hden0 : ((uℚ.coeff k).den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (uℚ.coeff k).den_nz
      simp only [Int.cast_mul, Int.cast_natCast, Nat.cast_div hdvd hden0,
        show ((uℚ.coeff k).num : ℚ) = uℚ.coeff k * ((uℚ.coeff k).den : ℚ) from
          (Rat.mul_den_eq_num _).symm]
      field_simp [hden0]
    · rw [not_ne_iff.mp (Polynomial.mem_support_iff.not.mp hk), mul_zero, Int.cast_zero]
  have huℤ_ne0 : uℤ ≠ 0 := fun h0 ↦ by
    have hmul : Polynomial.C (D : ℚ) * uℚ = 0 := by rw [← hmap, h0, Polynomial.map_zero]
    rcases mul_eq_zero.mp hmul with hc | hu
    · exact Nat.cast_ne_zero (R := ℚ) |>.mpr hD_pos.ne' (Polynomial.C_eq_zero.mp hc)
    · exact hu0 hu
  exact ⟨D, uℤ, hD_pos, huℤ_ne0, hmap⟩

/-- Construct a `NormalizedFrac p q` for any nonzero integer polynomials `p, q`. -/
noncomputable def normalizedRatFrac (p q : Polynomial ℤ) (hp : p ≠ 0) (hq : q ≠ 0) :
    NormalizedFrac p q := by
  let pℚ : Polynomial ℚ := p.map (Int.castRingHom ℚ)
  let qℚ : Polynomial ℚ := q.map (Int.castRingHom ℚ)
  have hpℚ : pℚ ≠ 0 := (Polynomial.map_ne_zero_iff Int.cast_injective).mpr hp
  have hqℚ : qℚ ≠ 0 := (Polynomial.map_ne_zero_iff Int.cast_injective).mpr hq
  let gℚ : Polynomial ℚ := EuclideanDomain.gcd pℚ qℚ
  have hgℚ : gℚ ≠ 0 := fun h0 ↦ hqℚ (zero_dvd_iff.mp (h0 ▸ EuclideanDomain.gcd_dvd_right pℚ qℚ))
  let uℚ : Polynomial ℚ := pℚ / gℚ
  let vℚ : Polynomial ℚ := qℚ / gℚ
  have hp_eq : pℚ = uℚ * gℚ :=
    (EuclideanDomain.mul_div_cancel' hgℚ (EuclideanDomain.gcd_dvd_left pℚ qℚ)).symm.trans (mul_comm _ _)
  have hq_eq : qℚ = vℚ * gℚ :=
    (EuclideanDomain.mul_div_cancel' hgℚ (EuclideanDomain.gcd_dvd_right pℚ qℚ)).symm.trans (mul_comm _ _)
  have huℚ : uℚ ≠ 0 := fun h0 ↦ hpℚ (by rw [hp_eq, h0, zero_mul])
  have hvℚ : vℚ ≠ 0 := fun h0 ↦ hqℚ (by rw [hq_eq, h0, zero_mul])
  have hcop_uv : IsCoprime uℚ vℚ := by
    refine ⟨EuclideanDomain.gcdA pℚ qℚ, EuclideanDomain.gcdB pℚ qℚ, mul_right_cancel₀ hgℚ ?_⟩
    calc (EuclideanDomain.gcdA pℚ qℚ * uℚ + EuclideanDomain.gcdB pℚ qℚ * vℚ) * gℚ
        = pℚ * EuclideanDomain.gcdA pℚ qℚ + qℚ * EuclideanDomain.gcdB pℚ qℚ := by
          rw [hp_eq, hq_eq]; ring
      _ = 1 * gℚ := (EuclideanDomain.gcd_eq_gcd_ab pℚ qℚ).symm.trans (one_mul gℚ).symm
  choose Du uℤ hDu_pos huℤ_ne0 huℤ_map using clear_rat_poly_denom uℚ huℚ
  choose Dv vℤ hDv_pos hvℤ_ne0 hvℤ_map using clear_rat_poly_denom vℚ hvℚ
  have hscale : ∀ (wℚ : Polynomial ℚ) (D : ℕ) (wℤ : Polynomial ℤ), 0 < D →
      wℤ.map (Int.castRingHom ℚ) = Polynomial.C (D : ℚ) * wℚ →
      wℚ = Polynomial.C ((wℤ.content : ℚ) / (D : ℚ)) * wℤ.primPart.map (Int.castRingHom ℚ) := by
    intro wℚ D wℤ hD hw
    have hw_c : Polynomial.C (D : ℚ) * wℚ =
        Polynomial.C (wℤ.content : ℚ) * wℤ.primPart.map (Int.castRingHom ℚ) := by
      have h := congrArg (Polynomial.map (Int.castRingHom ℚ)) (Polynomial.eq_C_content_mul_primPart wℤ)
      simpa only [Polynomial.map_mul, Polynomial.map_C, Int.coe_castRingHom, hw] using h
    have hDℚ : (D : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hD.ne'
    apply mul_left_cancel₀ (Polynomial.C_ne_zero.mpr hDℚ)
    rw [hw_c, ← mul_assoc, ← Polynomial.C_mul, mul_div_cancel₀ _ hDℚ]
  let a₀ : Polynomial ℤ := uℤ.primPart
  let b₀ : Polynomial ℤ := vℤ.primPart
  let cu : ℚ := (uℤ.content : ℚ) / (Du : ℚ)
  let cv : ℚ := (vℤ.content : ℚ) / (Dv : ℚ)
  have hcu_ne : cu ≠ 0 := div_ne_zero
    (Int.cast_ne_zero.mpr (Polynomial.content_eq_zero_iff.not.mpr huℤ_ne0))
    (Nat.cast_ne_zero.mpr hDu_pos.ne')
  have hcv_ne : cv ≠ 0 := div_ne_zero
    (Int.cast_ne_zero.mpr (Polynomial.content_eq_zero_iff.not.mpr hvℤ_ne0))
    (Nat.cast_ne_zero.mpr hDv_pos.ne')
  have hu_scale := hscale uℚ Du uℤ hDu_pos huℤ_map
  have hv_scale := hscale vℚ Dv vℤ hDv_pos hvℤ_map
  have hcop_ab : IsCoprime (a₀.map (Int.castRingHom ℚ)) (b₀.map (Int.castRingHom ℚ)) := by
    rcases hcop_uv with ⟨r, s, hrs⟩
    refine ⟨r * Polynomial.C cu, s * Polynomial.C cv, ?_⟩
    rw [hu_scale, hv_scale] at hrs; linear_combination hrs
  let c : ℚ := cu / cv
  have heq : (Polynomial.C c.num * a₀) * q = p * (Polynomial.C (c.den : ℤ) * b₀) := by
    apply Polynomial.map_injective (Int.castRingHom ℚ) Int.cast_injective
    simp only [Polynomial.map_mul, Polynomial.map_C, Int.coe_castRingHom, Int.cast_natCast]
    change Polynomial.C (c.num : ℚ) * a₀.map (Int.castRingHom ℚ) * qℚ =
      pℚ * (Polynomial.C (c.den : ℚ) * b₀.map (Int.castRingHom ℚ))
    rw [hp_eq, hq_eq, hu_scale, hv_scale]
    have hcmn : (c.num : ℚ) * cv = (c.den : ℚ) * cu := by
      have hc_eq : (c.num : ℚ) / (c.den : ℚ) = cu / cv := Rat.num_div_den c
      rw [div_eq_div_iff (Nat.cast_ne_zero.mpr c.pos.ne') hcv_ne] at hc_eq
      exact hc_eq.trans (mul_comm cu _)
    calc Polynomial.C (c.num : ℚ) * a₀.map (Int.castRingHom ℚ) *
          (Polynomial.C cv * b₀.map (Int.castRingHom ℚ) * gℚ)
        = Polynomial.C ((c.num : ℚ) * cv) * (a₀.map (Int.castRingHom ℚ) *
            b₀.map (Int.castRingHom ℚ) * gℚ) := by rw [Polynomial.C_mul]; ring
      _ = Polynomial.C ((c.den : ℚ) * cu) * (a₀.map (Int.castRingHom ℚ) *
            b₀.map (Int.castRingHom ℚ) * gℚ) := by rw [hcmn]
      _ = Polynomial.C cu * a₀.map (Int.castRingHom ℚ) * gℚ *
            (Polynomial.C (c.den : ℚ) * b₀.map (Int.castRingHom ℚ)) := by rw [Polynomial.C_mul]; ring
  exact ⟨c.num, c.den, a₀, b₀, c.pos, c.reduced, uℤ.isPrimitive_primPart, vℤ.isPrimitive_primPart,
    uℤ.primPart_ne_zero, vℤ.primPart_ne_zero, hcop_ab, heq⟩

/-- In `ℚ[X]` (or any UFD), divisibility holds iff prime multiplicities satisfy `≤`. -/
private lemma poly_dvd_iff_forall_irreducible_multiplicity_le {K : Type*} [Field K]
    {a b : Polynomial K} (ha : a ≠ 0) (hb : b ≠ 0) :
    a ∣ b ↔ ∀ q : Polynomial K, Irreducible q → multiplicity q a ≤ multiplicity q b := by
  refine ⟨fun h q hq ↦
    multiplicity_le_of_dvd_right (.of_not_isUnit hq.not_isUnit hb) h, fun h ↦ ?_⟩
  induction a using WfDvdMonoid.induction_on_irreducible generalizing b with
  | zero => exact absurd rfl ha
  | unit _ hu => exact hu.dvd
  | mul a' q hq hirr ih =>
    have hqa'0 : q * a' ≠ 0 := mul_ne_zero hirr.ne_zero hq
    have h1 : 1 ≤ multiplicity q b :=
      ((FiniteMultiplicity.of_not_isUnit hirr.not_isUnit hqa'0).pow_dvd_iff_le_multiplicity.mp
        (by simp)).trans (h q hirr)
    have hqb : q ∣ b := by
      simpa using (FiniteMultiplicity.of_not_isUnit hirr.not_isUnit hb).pow_dvd_iff_le_multiplicity.mpr h1
    rcases hqb with ⟨b', rfl⟩
    refine mul_dvd_mul_left q (ih hq (right_ne_zero_of_mul hb) fun r hr ↦ ?_)
    have hspec := h r hr
    rw [multiplicity_mul hr.prime (.of_not_isUnit hr.not_isUnit hqa'0),
      multiplicity_mul hr.prime (.of_not_isUnit hr.not_isUnit hb)] at hspec
    omega

private lemma cubic_ratFunc_absurd {K : Type*} [Field K] (a b : K) {x : RatFunc K}
    (hnc : ∀ c : K, x ≠ RatFunc.C c) (heq : x ^ 3 + RatFunc.C a * x + RatFunc.C b = 0) :
    False := by
  have htr : @Transcendental K (RatFunc K) _ _ (RatFunc.instAlgebraOfPolynomial K K) x :=
    RatFunc.transcendental_of_ne_C x fun ⟨c, hc⟩ ↦ hnc c hc
  refine htr ⟨Polynomial.X ^ 3 + Polynomial.C a * Polynomial.X + Polynomial.C b, ?_, ?_⟩
  · intro hp0; have hc := congrArg (fun p : Polynomial K ↦ p.coeff 3) hp0; simp at hc
  · rw [@Polynomial.aeval_def K (RatFunc K) _ _ (RatFunc.instAlgebraOfPolynomial K K),
      Polynomial.eval₂_add, Polynomial.eval₂_add, Polynomial.eval₂_X_pow,
      Polynomial.eval₂_mul, Polynomial.eval₂_C, Polynomial.eval₂_X, Polynomial.eval₂_C]
    exact heq

section OddMorphismNormFracBase

variable {E : EllipticModelℤ} {g : Polynomial ℤ} (ϕ : OddMorphismData E g)

lemma xNum_ne_zero : ϕ.xNum ≠ 0 := fun h0 ↦
  ϕ.x_nonconst 0 (by simp [h0, Polynomial.map_zero, map_zero, zero_div])

lemma rNum_ne_zero : ϕ.rNum ≠ 0 := fun h0 ↦ by
  have hmor := ϕ.mor_eq
  dsimp only at hmor
  rw [show algebraMap ℚ[X] (RatFunc ℚ) (ϕ.rNum.map (Int.castRingHom ℚ)) /
      algebraMap ℚ[X] (RatFunc ℚ) (ϕ.rDen.map (Int.castRingHom ℚ)) = 0 by simp [h0],
    zero_pow two_ne_zero, mul_zero] at hmor
  exact cubic_ratFunc_absurd (E.a : ℚ) (E.b : ℚ) ϕ.x_nonconst hmor

/-- Normalized primitive integer representation of `r(t) = rNum / rDen`. -/
noncomputable def rNormFrac : NormalizedFrac ϕ.rNum ϕ.rDen :=
  normalizedRatFrac ϕ.rNum ϕ.rDen (rNum_ne_zero ϕ) ϕ.rDen_ne_zero

lemma rNormFrac_m_ne_zero : (rNormFrac ϕ).m ≠ 0 := fun hm0 ↦ by
  have heq := (rNormFrac ϕ).heq
  rw [hm0, map_zero, zero_mul, zero_mul] at heq
  exact (mul_eq_zero.mp heq.symm).elim (rNum_ne_zero ϕ) (rNormFrac ϕ).den_ne_zero

lemma rNormFrac_poly_eq_int :
    (ϕ.xNum ^ 3 + Polynomial.C E.a * ϕ.xNum * ϕ.xDen ^ 2 + Polynomial.C E.b * ϕ.xDen ^ 3) *
        (rNormFrac ϕ).den ^ 2 =
      g * (rNormFrac ϕ).num ^ 2 * ϕ.xDen ^ 3 := by
  let R := rNormFrac ϕ
  have hmul : (ϕ.xNum ^ 3 + Polynomial.C E.a * ϕ.xNum * ϕ.xDen ^ 2 +
        Polynomial.C E.b * ϕ.xDen ^ 3) * ϕ.rDen ^ 2 = g * ϕ.rNum ^ 2 * ϕ.xDen ^ 3 := by
    linear_combination ϕ.poly_eq_int
  apply mul_right_cancel₀ (pow_ne_zero 2 ϕ.rDen_ne_zero)
  calc (ϕ.xNum ^ 3 + Polynomial.C E.a * ϕ.xNum * ϕ.xDen ^ 2 +
          Polynomial.C E.b * ϕ.xDen ^ 3) * R.den ^ 2 * ϕ.rDen ^ 2
      = ((ϕ.xNum ^ 3 + Polynomial.C E.a * ϕ.xNum * ϕ.xDen ^ 2 +
          Polynomial.C E.b * ϕ.xDen ^ 3) * ϕ.rDen ^ 2) * R.den ^ 2 := by ring
    _ = g * (ϕ.rNum * R.den) ^ 2 * ϕ.xDen ^ 3 := by rw [hmul]; ring
    _ = g * R.num ^ 2 * ϕ.xDen ^ 3 * ϕ.rDen ^ 2 := by rw [← R.heq']; ring

private lemma rNormFrac_poly_eq_ring (K : Type*) [CommRing K] :
    (ϕ.xNumK K ^ 3 + Polynomial.C (E.a : K) * ϕ.xNumK K * ϕ.xDenK K ^ 2 +
        Polynomial.C (E.b : K) * ϕ.xDenK K ^ 3) * ((rNormFrac ϕ).den.map (Int.castRingHom K)) ^ 2 =
      g.map (Int.castRingHom K) * ((rNormFrac ϕ).num.map (Int.castRingHom K)) ^ 2 *
        ϕ.xDenK K ^ 3 := by
  simpa only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_C,
    OddMorphismData.xNumK, OddMorphismData.xDenK, Int.coe_castRingHom] using
    congrArg (Polynomial.map (Int.castRingHom K)) (rNormFrac_poly_eq_int ϕ)

lemma rNormFrac_b0_sq_dvd : (rNormFrac ϕ).b₀ ^ 2 ∣ g * ϕ.xDen ^ 3 := by
  let R := rNormFrac ϕ
  rw [Polynomial.IsPrimitive.Int.dvd_iff_map_cast_dvd_map_cast _ _ (by rw [sq]; exact R.hb₀_prim.mul R.hb₀_prim)]
  have hid := rNormFrac_poly_eq_ring ϕ ℚ
  simp only [NormalizedFrac.num, NormalizedFrac.den, Polynomial.map_mul, Polynomial.map_C,
    Int.coe_castRingHom, Int.cast_natCast, OddMorphismData.xNumK, OddMorphismData.xDenK] at hid
  have hm0 : (R.m : ℚ) ≠ 0 := Int.cast_ne_zero.mpr (rNormFrac_m_ne_zero ϕ)
  have hcop2 : IsCoprime (R.b₀.map (Int.castRingHom ℚ) ^ 2)
      (Polynomial.C (R.m : ℚ) ^ 2 * R.a₀.map (Int.castRingHom ℚ) ^ 2) :=
    IsCoprime.mul_right
      (isCoprime_of_isUnit_left (b := R.b₀.map (Int.castRingHom ℚ) ^ 2)
        ((Polynomial.isUnit_C.mpr hm0.isUnit).pow 2)).symm
      (R.hcop_ab.symm.pow_left).pow_right
  have hdvd : R.b₀.map (Int.castRingHom ℚ) ^ 2 ∣
      (g.map (Int.castRingHom ℚ) * ϕ.xDen.map (Int.castRingHom ℚ) ^ 3) *
        (Polynomial.C (R.m : ℚ) ^ 2 * R.a₀.map (Int.castRingHom ℚ) ^ 2) :=
    ⟨(ϕ.xNum.map (Int.castRingHom ℚ) ^ 3 +
        Polynomial.C (E.a : ℚ) * ϕ.xNum.map (Int.castRingHom ℚ) *
          ϕ.xDen.map (Int.castRingHom ℚ) ^ 2 +
        Polynomial.C (E.b : ℚ) * ϕ.xDen.map (Int.castRingHom ℚ) ^ 3) *
      Polynomial.C (R.n : ℚ) ^ 2, by dsimp only [R] at hid ⊢; linear_combination -hid⟩
  simpa only [Polynomial.map_mul, Polynomial.map_pow] using hcop2.dvd_of_dvd_mul_right hdvd

end OddMorphismNormFracBase

section NormFracDivisibility

variable {E : EllipticModelℤ} (Crv : HyperellipticCurveData) (ϕ : OddMorphismData E Crv.g)

lemma rNormFrac_b0_dvd_xDen_sq (_hcop : IsCoprime (ϕ.xNumK ℚ) (ϕ.xDenK ℚ)) :
    (rNormFrac ϕ).b₀ ∣ ϕ.xDen ^ 2 := by
  let R := rNormFrac ϕ
  rw [Polynomial.IsPrimitive.Int.dvd_iff_map_cast_dvd_map_cast _ _ R.hb₀_prim]
  have hb0ℚ : R.b₀.map (Int.castRingHom ℚ) ≠ 0 :=
    (Polynomial.map_ne_zero_iff Int.cast_injective).mpr R.hb₀_ne
  have hxℚ : (ϕ.xDenK ℚ) ^ 2 ≠ 0 := pow_ne_zero 2
    ((Polynomial.map_ne_zero_iff Int.cast_injective).mpr ϕ.xDen_ne_zero)
  rw [Polynomial.map_pow]
  change R.b₀.map (Int.castRingHom ℚ) ∣ ϕ.xDenK ℚ ^ 2
  rw [poly_dvd_iff_forall_irreducible_multiplicity_le hb0ℚ hxℚ]
  intro q hq
  have hsqf := Crv.sqfree_rat
  have hdvd_rat : R.b₀.map (Int.castRingHom ℚ) ^ 2 ∣
      Crv.g.map (Int.castRingHom ℚ) * ϕ.xDenK ℚ ^ 3 := by
    rcases rNormFrac_b0_sq_dvd ϕ with ⟨H, hH⟩
    have hH' := congrArg (Polynomial.map (Int.castRingHom ℚ)) hH
    exact ⟨H.map (Int.castRingHom ℚ), by simpa [OddMorphismData.xDenK] using hH'⟩
  have hfm_g : FiniteMultiplicity q (Crv.g.map (Int.castRingHom ℚ)) :=
    .of_not_isUnit hq.not_isUnit hsqf.ne_zero
  have hfm_x3 : FiniteMultiplicity q (ϕ.xDenK ℚ ^ 3) :=
    .of_not_isUnit hq.not_isUnit
      (pow_ne_zero 3 ((Polynomial.map_ne_zero_iff Int.cast_injective).mpr ϕ.xDen_ne_zero))
  have hfm_gx := hq.prime.finiteMultiplicity_mul hfm_g hfm_x3
  have hmult_b := multiplicity_le_of_dvd_right hfm_gx hdvd_rat
  rw [multiplicity_pow hq.prime, multiplicity_mul hq.prime hfm_gx, multiplicity_pow hq.prime] at hmult_b
  have hmg : multiplicity q (Crv.g.map (Int.castRingHom ℚ)) ≤ 1 := by
    by_contra hgt
    exact hq.not_isUnit (hsqf q (sq q ▸ hfm_g.pow_dvd_iff_le_multiplicity.mpr (by omega)))
  rw [multiplicity_pow hq.prime]; omega

lemma rNormFrac_xDen_dvd_b0_rat (hcop : IsCoprime (ϕ.xNumK ℚ) (ϕ.xDenK ℚ)) :
    ϕ.xDenK ℚ ∣ (rNormFrac ϕ).b₀.map (Int.castRingHom ℚ) := by
  let R := rNormFrac ϕ
  have hx0 : ϕ.xDenK ℚ ≠ 0 := (Polynomial.map_ne_zero_iff Int.cast_injective).mpr ϕ.xDen_ne_zero
  have hb0 : R.b₀.map (Int.castRingHom ℚ) ≠ 0 :=
    (Polynomial.map_ne_zero_iff Int.cast_injective).mpr R.hb₀_ne
  rw [poly_dvd_iff_forall_irreducible_multiplicity_le hx0 hb0]
  intro q hq
  by_cases hqx : q ∣ ϕ.xDenK ℚ
  · have hid := rNormFrac_poly_eq_ring ϕ ℚ
    simp only [NormalizedFrac.num, NormalizedFrac.den, Polynomial.map_mul, Polynomial.map_C,
      Int.coe_castRingHom, Int.cast_natCast] at hid
    have hq_not_xn : ¬ q ∣ ϕ.xNumK ℚ := fun hqn ↦ by
      rcases hcop with ⟨u, v, huv⟩
      exact hq.not_isUnit (isUnit_of_dvd_one (huv ▸ dvd_add (hqn.mul_left u) (hqx.mul_left v)))
    have hq_not_P : ¬ q ∣ ϕ.xNumK ℚ ^ 3 + Polynomial.C (E.a : ℚ) * ϕ.xNumK ℚ * ϕ.xDenK ℚ ^ 2 +
        Polynomial.C (E.b : ℚ) * ϕ.xDenK ℚ ^ 3 := fun hqP ↦ by
      have hq_xn3 : q ∣ ϕ.xNumK ℚ ^ 3 := by
        have hsub := dvd_sub hqP
          (dvd_add ((hqx.pow two_ne_zero).mul_left (Polynomial.C (E.a : ℚ) * ϕ.xNumK ℚ))
            ((hqx.pow three_ne_zero).mul_left (Polynomial.C (E.b : ℚ))))
        convert hsub using 1; ring
      exact hq_not_xn (hq.prime.dvd_of_dvd_pow hq_xn3)
    have hfm_x : FiniteMultiplicity q (ϕ.xDenK ℚ) := .of_not_isUnit hq.not_isUnit hx0
    have hfm_g : FiniteMultiplicity q (Crv.g.map (Int.castRingHom ℚ)) :=
      .of_not_isUnit hq.not_isUnit Crv.sqfree_rat.ne_zero
    have ha0_poly : Polynomial.C (R.m : ℚ) ^ 2 * R.a₀.map (Int.castRingHom ℚ) ^ 2 ≠ 0 :=
      mul_ne_zero (pow_ne_zero 2 (Polynomial.C_ne_zero.mpr (Int.cast_ne_zero.mpr (rNormFrac_m_ne_zero ϕ))))
        (pow_ne_zero 2 ((Polynomial.map_ne_zero_iff Int.cast_injective).mpr R.ha₀_ne))
    have hfm_rhs : FiniteMultiplicity q (Crv.g.map (Int.castRingHom ℚ) *
        (Polynomial.C (R.m : ℚ) ^ 2 * R.a₀.map (Int.castRingHom ℚ) ^ 2) * ϕ.xDenK ℚ ^ 3) :=
      hq.prime.finiteMultiplicity_mul
        (hq.prime.finiteMultiplicity_mul hfm_g (.of_not_isUnit hq.not_isUnit ha0_poly))
        (hfm_x.pow hq.prime)
    have hle_rhs : 3 * multiplicity q (ϕ.xDenK ℚ) ≤
        multiplicity q (Crv.g.map (Int.castRingHom ℚ) *
          (Polynomial.C (R.m : ℚ) ^ 2 * R.a₀.map (Int.castRingHom ℚ) ^ 2) * ϕ.xDenK ℚ ^ 3) := by
      have h := multiplicity_le_of_dvd_right hfm_rhs (dvd_mul_left (ϕ.xDenK ℚ ^ 3) _)
      rwa [multiplicity_pow hq.prime] at h
    have hmn0 : multiplicity q (Polynomial.C (R.n : ℚ) ^ 2) = 0 :=
      multiplicity_eq_zero_of_not_dvd fun hqn ↦ hq.not_isUnit (isUnit_of_dvd_unit hqn
        ((Polynomial.isUnit_C.mpr (Nat.cast_ne_zero.mpr R.hn_pos.ne').isUnit).pow 2))
    have he_hid : (ϕ.xNumK ℚ ^ 3 + Polynomial.C (E.a : ℚ) * ϕ.xNumK ℚ * ϕ.xDenK ℚ ^ 2 +
          Polynomial.C (E.b : ℚ) * ϕ.xDenK ℚ ^ 3) *
          (Polynomial.C (R.n : ℚ) ^ 2 * R.b₀.map (Int.castRingHom ℚ) ^ 2) =
        Crv.g.map (Int.castRingHom ℚ) *
          (Polynomial.C (R.m : ℚ) ^ 2 * R.a₀.map (Int.castRingHom ℚ) ^ 2) * ϕ.xDenK ℚ ^ 3 := by
      dsimp only [R] at hid ⊢; linear_combination hid
    have hfm_lhs : FiniteMultiplicity q ((ϕ.xNumK ℚ ^ 3 + Polynomial.C (E.a : ℚ) * ϕ.xNumK ℚ *
        ϕ.xDenK ℚ ^ 2 + Polynomial.C (E.b : ℚ) * ϕ.xDenK ℚ ^ 3) *
        (Polynomial.C (R.n : ℚ) ^ 2 * R.b₀.map (Int.castRingHom ℚ) ^ 2)) := by
      rw [he_hid]; exact hfm_rhs
    have heq_mult := congrArg (multiplicity q) he_hid
    rw [multiplicity_mul hq.prime hfm_lhs, multiplicity_mul hq.prime hfm_lhs.mul_right,
      multiplicity_eq_zero_of_not_dvd hq_not_P, hmn0, multiplicity_pow hq.prime, zero_add, zero_add]
      at heq_mult
    omega
  · rw [multiplicity_eq_zero_of_not_dvd hqx]; exact Nat.zero_le _

end NormFracDivisibility

private lemma isPrimitive_map_zmod_ne_zero {p : ℕ} [Fact p.Prime] {q : Polynomial ℤ}
    (hq : q.IsPrimitive) : q.map (Int.castRingHom (ZMod p)) ≠ 0 := fun h0 ↦ by
  have hdvd : Polynomial.C (p : ℤ) ∣ q := by
    rw [Polynomial.C_dvd_iff_dvd_coeff]; intro i
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    simpa using congrArg (fun r : Polynomial (ZMod p) ↦ r.coeff i) h0
  exact (Fact.out : p.Prime).ne_one (Nat.isUnit_iff.mp (Int.ofNat_isUnit.mp
    (Polynomial.isPrimitive_iff_isUnit_of_C_dvd.mp hq (p : ℤ) hdvd)))

private lemma algebraMap_intCast_ne_zero {p : ℕ} [Fact p.Prime] (k : Type*) [Field k]
    [Algebra (ZMod p) k] {m : ℤ} (hm : ¬ (p : ℤ) ∣ m) : (m : k) ≠ 0 := by
  have hm_zp : (m : ZMod p) ≠ 0 := fun h0 ↦ hm ((ZMod.intCast_zmod_eq_zero_iff_dvd m p).mp h0)
  simpa [IsScalarTower.algebraMap_apply ℤ (ZMod p) k] using
    (map_ne_zero (algebraMap (ZMod p) k)).mpr hm_zp

private lemma eval_ne_zero_of_isCoprime {K : Type*} [Field K] {a b : Polynomial K}
    (hcop : IsCoprime a b) {t : K} (hb : b.eval t = 0) : a.eval t ≠ 0 := fun ha ↦ by
  rcases hcop with ⟨u, v, huv⟩
  have hev := congrArg (Polynomial.eval t) huv
  simp [ha, hb] at hev

private lemma coprime_x_of_algebra {E : EllipticModelℤ} {Crv : HyperellipticCurveData}
    (ϕ : OddMorphismData E Crv.g) {p : ℕ} [Fact p.Prime] (hp : ϕ.HasGoodReductionAt p)
    (k : Type*) [Field k] [Algebra (ZMod p) k] : IsCoprime (ϕ.xNumK k) (ϕ.xDenK k) := by
  rw [← ϕ.xNumK_map (algebraMap (ZMod p) k), ← ϕ.xDenK_map (algebraMap (ZMod p) k)]
  exact hp.coprime_zmod.map (Polynomial.mapRingHom (algebraMap (ZMod p) k))

section GoodReductionRNormFrac

variable {E : EllipticModelℤ} {Crv : HyperellipticCurveData} (ϕ : OddMorphismData E Crv.g)
  {p : ℕ} [Fact p.Prime] (hp : ϕ.HasGoodReductionAt p)

include hp

lemma rNormFrac_not_dvd_n : ¬ ((p : ℤ) ∣ ((rNormFrac ϕ).n : ℤ)) := fun hdvd ↦ by
  let R := rNormFrac ϕ
  have hmod := rNormFrac_poly_eq_ring ϕ (ZMod p)
  have hn0 : ((R.n : ℤ) : ZMod p) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr hdvd
  rw [show R.den.map (Int.castRingHom (ZMod p)) = 0 by
    simp [NormalizedFrac.den]; left
    rw [← Polynomial.C_eq_natCast, show (R.n : ZMod p) = 0 from by simpa using hn0, map_zero],
    zero_pow two_ne_zero, mul_zero] at hmod
  have hm0 : (R.m : ZMod p) ≠ 0 := fun hm ↦
    (Fact.out : p.Prime).not_dvd_one (R.hcop_mn.gcd_eq_one ▸ Nat.dvd_gcd
      (Int.natCast_dvd.mp ((ZMod.intCast_zmod_eq_zero_iff_dvd R.m p).mp hm))
      (Int.natCast_dvd_natCast.mp hdvd))
  have hrnum0 : R.num.map (Int.castRingHom (ZMod p)) ≠ 0 := by
    simp only [NormalizedFrac.num, Polynomial.map_mul, Polynomial.map_C]
    exact mul_ne_zero (Polynomial.C_ne_zero.mpr (by simpa using hm0))
      (isPrimitive_map_zmod_ne_zero R.ha₀_prim)
  exact mul_ne_zero (mul_ne_zero hp.curve_good.2.2.2.ne_zero (pow_ne_zero 2 hrnum0))
    (pow_ne_zero 3 hp.xDenK_ne_zero_zmod) hmod.symm

lemma rNormFrac_not_dvd_m : ¬ ((p : ℤ) ∣ (rNormFrac ϕ).m) := fun hdvd ↦ by
  let R := rNormFrac ϕ
  have hmod := rNormFrac_poly_eq_ring ϕ (ZMod p)
  have hm0 : (R.m : ZMod p) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd R.m p).mpr hdvd
  have hn0 : ((R.n : ℤ) : ZMod p) ≠ 0 := fun h0 ↦
    rNormFrac_not_dvd_n ϕ hp ((ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp h0)
  rw [show R.num.map (Int.castRingHom (ZMod p)) = 0 by
    simp [NormalizedFrac.num]; left; rw [← Polynomial.C_eq_intCast, hm0, map_zero],
    zero_pow two_ne_zero, mul_zero, zero_mul] at hmod
  have hrden0 : R.den.map (Int.castRingHom (ZMod p)) ≠ 0 := by
    simp only [NormalizedFrac.den, Polynomial.map_mul, Polynomial.map_C]
    exact mul_ne_zero (Polynomial.C_ne_zero.mpr (by simpa using hn0))
      (isPrimitive_map_zmod_ne_zero R.hb₀_prim)
  have hP0 : ϕ.xNumK (ZMod p) ^ 3 + Polynomial.C (E.a : ZMod p) * ϕ.xNumK (ZMod p) *
      ϕ.xDenK (ZMod p) ^ 2 + Polynomial.C (E.b : ZMod p) * ϕ.xDenK (ZMod p) ^ 3 = 0 :=
    (mul_eq_zero.mp hmod).resolve_right (pow_ne_zero 2 hrden0)
  have hrat_eq : ϕ.xRat (ZMod p) ^ 3 + RatFunc.C (E.a : ZMod p) * ϕ.xRat (ZMod p) +
      RatFunc.C (E.b : ZMod p) = 0 := by
    rw [OddMorphismData.xRat]
    field_simp [RatFunc.algebraMap_ne_zero hp.xDenK_ne_zero_zmod]
    have hmap := congrArg (algebraMap (ZMod p)[X] (RatFunc (ZMod p))) hP0
    simp only [map_add, map_mul, map_pow, map_zero, RatFunc.algebraMap_C] at hmap
    linear_combination hmap
  exact cubic_ratFunc_absurd (E.a : ZMod p) (E.b : ZMod p) hp.xRat_ne_C_zmod hrat_eq

section RNFEvalAlg

variable (k : Type*) [Field k] [Algebra (ZMod p) k]

lemma rNormFrac_eval_of_xDen_eq_zero {t₀ : k} (hxd : (ϕ.xDenK k).eval t₀ = 0) :
    ((rNormFrac ϕ).num.map (Int.castRingHom k)).eval t₀ ≠ 0 ∧
      ((rNormFrac ϕ).den.map (Int.castRingHom k)).eval t₀ = 0 := by
  let R := rNormFrac ϕ
  have hm_ne := algebraMap_intCast_ne_zero k (rNormFrac_not_dvd_m ϕ hp)
  have hn_ne := algebraMap_intCast_ne_zero k (rNormFrac_not_dvd_n ϕ hp)
  have hxn_ne := eval_ne_zero_of_isCoprime (coprime_x_of_algebra ϕ hp k) hxd
  constructor
  · obtain ⟨H, hH⟩ := rNormFrac_b0_sq_dvd ϕ
    have hid_Z : (ϕ.xNum ^ 3 + Polynomial.C E.a * ϕ.xNum * ϕ.xDen ^ 2 + Polynomial.C E.b * ϕ.xDen ^ 3) *
        Polynomial.C (R.n : ℤ) ^ 2 = H * Polynomial.C R.m ^ 2 * R.a₀ ^ 2 := by
      have hpoly := rNormFrac_poly_eq_int ϕ
      simp only [NormalizedFrac.num, NormalizedFrac.den, mul_pow] at hpoly
      apply mul_right_cancel₀ (pow_ne_zero 2 R.hb₀_ne)
      calc _ = (ϕ.xNum ^ 3 + Polynomial.C E.a * ϕ.xNum * ϕ.xDen ^ 2 + Polynomial.C E.b * ϕ.xDen ^ 3) *
              (Polynomial.C (R.n : ℤ) ^ 2 * R.b₀ ^ 2) := by ring
        _ = (R.b₀ ^ 2 * H) * (Polynomial.C R.m ^ 2 * R.a₀ ^ 2) := by rw [← hH, hpoly]; ring
        _ = _ := by ring
    have hev := congrArg (fun u ↦ (u.map (Int.castRingHom k)).eval t₀) hid_Z
    simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_C,
      Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_C] at hev
    change ((ϕ.xNumK k).eval t₀ ^ 3 + (E.a : k) * (ϕ.xNumK k).eval t₀ * (ϕ.xDenK k).eval t₀ ^ 2 +
        (E.b : k) * (ϕ.xDenK k).eval t₀ ^ 3) * ((R.n : ℤ) : k) ^ 2 =
      (H.map (Int.castRingHom k)).eval t₀ * (R.m : k) ^ 2 * (R.a₀.map (Int.castRingHom k)).eval t₀ ^ 2
      at hev
    simp only [hxd, zero_pow two_ne_zero, zero_pow three_ne_zero, mul_zero, add_zero] at hev
    intro hr0
    have ha0 : (R.a₀.map (Int.castRingHom k)).eval t₀ = 0 := by
      simp only [NormalizedFrac.num, Polynomial.map_mul, Polynomial.map_C, Polynomial.eval_mul,
        Polynomial.eval_C] at hr0
      exact (mul_eq_zero.mp hr0).resolve_left hm_ne
    rw [ha0, zero_pow two_ne_zero, mul_zero] at hev
    exact mul_ne_zero (pow_ne_zero 3 hxn_ne) (pow_ne_zero 2 hn_ne) (by simpa [R] using hev)
  · have hpoly_k := congrArg (Polynomial.eval t₀) (rNormFrac_poly_eq_ring ϕ k)
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_C,
      hxd, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, add_zero] at hpoly_k
    exact eq_zero_of_pow_eq_zero ((mul_eq_zero.mp hpoly_k).resolve_left (pow_ne_zero 3 hxn_ne))

lemma rNormFrac_den_eval_eq_zero_iff (t₀ : k) :
    ((rNormFrac ϕ).den.map (Int.castRingHom k)).eval t₀ = 0 ↔ (ϕ.xDenK k).eval t₀ = 0 := by
  refine ⟨fun hden ↦ ?_, fun hxd ↦ (rNormFrac_eval_of_xDen_eq_zero ϕ hp k hxd).2⟩
  let R := rNormFrac ϕ
  have hn_ne := algebraMap_intCast_ne_zero k (rNormFrac_not_dvd_n ϕ hp)
  have hb0 : (R.b₀.map (Int.castRingHom k)).eval t₀ = 0 := by
    simp only [NormalizedFrac.den, Polynomial.map_mul, Polynomial.map_C, Polynomial.eval_mul,
      Polynomial.eval_C] at hden
    exact (mul_eq_zero.mp hden).resolve_left hn_ne
  obtain ⟨Q, hQ⟩ := rNormFrac_b0_dvd_xDen_sq Crv ϕ hp.coprime_rat
  have hQk := congrArg (fun u ↦ (u.map (Int.castRingHom k)).eval t₀) hQ
  simp only [Polynomial.map_mul, Polynomial.map_pow, Polynomial.eval_mul, Polynomial.eval_pow] at hQk
  change (ϕ.xDenK k).eval t₀ ^ 2 =
    (R.b₀.map (Int.castRingHom k)).eval t₀ * (Q.map (Int.castRingHom k)).eval t₀ at hQk
  rw [hb0, zero_mul] at hQk
  exact eq_zero_of_pow_eq_zero hQk

end RNFEvalAlg

end GoodReductionRNormFrac

section ZNormFracBase

variable {E : EllipticModelℤ} {g : Polynomial ℤ} (ϕ : OddMorphismData E g)

/-- Normalized primitive integer representation of `z(t) := -x(t) / r(t)`. -/
noncomputable def zNormFrac :
    NormalizedFrac (-ϕ.xNum * (rNormFrac ϕ).den) (ϕ.xDen * (rNormFrac ϕ).num) :=
  normalizedRatFrac (-ϕ.xNum * (rNormFrac ϕ).den) (ϕ.xDen * (rNormFrac ϕ).num)
    (mul_ne_zero (neg_ne_zero.mpr (xNum_ne_zero ϕ)) (rNormFrac ϕ).den_ne_zero)
    (mul_ne_zero ϕ.xDen_ne_zero ((rNormFrac ϕ).num_ne_zero (rNormFrac_m_ne_zero ϕ)))

lemma zNormFrac_m_ne_zero : (zNormFrac ϕ).m ≠ 0 := fun hm0 ↦ by
  have heq := (zNormFrac ϕ).heq
  rw [hm0, map_zero, zero_mul, zero_mul] at heq
  rcases mul_eq_zero.mp heq.symm with h | h
  · exact (mul_eq_zero.mp h).elim (fun hx ↦ xNum_ne_zero ϕ (neg_eq_zero.mp hx))
      (rNormFrac ϕ).den_ne_zero
  · exact (zNormFrac ϕ).den_ne_zero h

end ZNormFracBase

lemma zNormFrac_b0_dvd_a0 {E : EllipticModelℤ} (Crv : HyperellipticCurveData)
    (ϕ : OddMorphismData E Crv.g) (hcop : IsCoprime (ϕ.xNumK ℚ) (ϕ.xDenK ℚ)) :
    (zNormFrac ϕ).b₀ ∣ (rNormFrac ϕ).a₀ := by
  let R := rNormFrac ϕ
  let Z := zNormFrac ϕ
  rw [Polynomial.IsPrimitive.Int.dvd_iff_map_cast_dvd_map_cast _ _ Z.hb₀_prim]
  obtain ⟨Q, hQ⟩ := rNormFrac_xDen_dvd_b0_rat Crv ϕ hcop
  have heqℚ := congrArg (Polynomial.map (Int.castRingHom ℚ)) Z.heq
  simp only [Polynomial.map_mul, Polynomial.map_neg, Polynomial.map_C, NormalizedFrac.num,
    NormalizedFrac.den, Int.coe_castRingHom] at heqℚ
  have hx0 : ϕ.xDenK ℚ ≠ 0 := (Polynomial.map_ne_zero_iff Int.cast_injective).mpr ϕ.xDen_ne_zero
  have hm0 : (R.m : ℚ) ≠ 0 := Int.cast_ne_zero.mpr (rNormFrac_m_ne_zero ϕ)
  have hzm0 : (Z.m : ℚ) ≠ 0 := Int.cast_ne_zero.mpr (zNormFrac_m_ne_zero ϕ)
  have hsimp : Z.a₀.map (Int.castRingHom ℚ) * R.a₀.map (Int.castRingHom ℚ) *
        Polynomial.C ((Z.m : ℚ) * (R.m : ℚ)) =
      (-ϕ.xNumK ℚ * Q) * Polynomial.C ((R.n : ℚ) * (Z.n : ℚ)) * Z.b₀.map (Int.castRingHom ℚ) := by
    apply mul_right_cancel₀ hx0
    have heqℚ' : Polynomial.C (Z.m : ℚ) * Z.a₀.map (Int.castRingHom ℚ) *
          (ϕ.xDenK ℚ * (Polynomial.C (R.m : ℚ) * R.a₀.map (Int.castRingHom ℚ))) =
        -ϕ.xNumK ℚ * (Polynomial.C (R.n : ℚ) * (ϕ.xDenK ℚ * Q)) *
          (Polynomial.C (Z.n : ℚ) * Z.b₀.map (Int.castRingHom ℚ)) := by
      rw [hQ.symm]; simpa [OddMorphismData.xNumK, OddMorphismData.xDenK] using heqℚ
    simp only [Polynomial.C_mul] at heqℚ' ⊢; linear_combination heqℚ'
  have hdvd : Z.b₀.map (Int.castRingHom ℚ) ∣
      R.a₀.map (Int.castRingHom ℚ) *
        (Z.a₀.map (Int.castRingHom ℚ) * Polynomial.C ((Z.m : ℚ) * (R.m : ℚ))) :=
    ⟨(-ϕ.xNumK ℚ * Q) * Polynomial.C ((R.n : ℚ) * (Z.n : ℚ)), by
      dsimp only [Z, R] at hsimp ⊢; linear_combination hsimp⟩
  have hcop_Z : IsCoprime (Z.b₀.map (Int.castRingHom ℚ))
      (Z.a₀.map (Int.castRingHom ℚ) * Polynomial.C ((Z.m : ℚ) * (R.m : ℚ))) :=
    Z.hcop_ab.symm.mul_right
      (isCoprime_of_isUnit_left (Polynomial.isUnit_C.mpr (mul_ne_zero hzm0 hm0).isUnit)).symm
  exact hcop_Z.dvd_of_dvd_mul_right hdvd

section GoodReductionZNormFrac

variable {E : EllipticModelℤ} {Crv : HyperellipticCurveData} (ϕ : OddMorphismData E Crv.g)
  {p : ℕ} [Fact p.Prime] (hp : ϕ.HasGoodReductionAt p)

include hp

lemma zNormFrac_not_dvd_n : ¬ ((p : ℤ) ∣ ((zNormFrac ϕ).n : ℤ)) := fun hdvd ↦ by
  let R := rNormFrac ϕ
  let Z := zNormFrac ϕ
  have hmod := Z.map_field_eq (ZMod p)
  have hzn0 : ((Z.n : ℤ) : ZMod p) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr hdvd
  rw [show Z.den.map (Int.castRingHom (ZMod p)) = 0 by
    simp [NormalizedFrac.den]; left
    rw [← Polynomial.C_eq_natCast, show (Z.n : ZMod p) = 0 from by simpa using hzn0, map_zero],
    mul_zero] at hmod
  have hzm_zp : (Z.m : ZMod p) ≠ 0 := fun h0 ↦
    (Fact.out : p.Prime).not_dvd_one (Z.hcop_mn.gcd_eq_one ▸ Nat.dvd_gcd
      (Int.natCast_dvd.mp ((ZMod.intCast_zmod_eq_zero_iff_dvd Z.m p).mp h0))
      (Int.natCast_dvd_natCast.mp hdvd))
  have hm_zp := algebraMap_intCast_ne_zero (ZMod p) (rNormFrac_not_dvd_m ϕ hp)
  have hznum0 : Z.num.map (Int.castRingHom (ZMod p)) ≠ 0 := by
    simp only [NormalizedFrac.num, Polynomial.map_mul, Polynomial.map_C]
    exact mul_ne_zero (Polynomial.C_ne_zero.mpr (by simpa using hzm_zp))
      (isPrimitive_map_zmod_ne_zero Z.ha₀_prim)
  have hrnum0 : R.num.map (Int.castRingHom (ZMod p)) ≠ 0 := by
    simp only [NormalizedFrac.num, Polynomial.map_mul, Polynomial.map_C]
    exact mul_ne_zero (Polynomial.C_ne_zero.mpr (by simpa using hm_zp))
      (isPrimitive_map_zmod_ne_zero R.ha₀_prim)
  simp only [Polynomial.map_mul] at hmod
  change Z.num.map (Int.castRingHom (ZMod p)) * (ϕ.xDenK (ZMod p) *
    R.num.map (Int.castRingHom (ZMod p))) = 0 at hmod
  exact mul_ne_zero hznum0 (mul_ne_zero hp.xDenK_ne_zero_zmod hrnum0) hmod

lemma zNormFrac_not_dvd_m : ¬ ((p : ℤ) ∣ (zNormFrac ϕ).m) := fun hdvd ↦ by
  let R := rNormFrac ϕ
  let Z := zNormFrac ϕ
  have hmod := Z.map_field_eq (ZMod p)
  have hzm0 : (Z.m : ZMod p) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd Z.m p).mpr hdvd
  rw [show Z.num.map (Int.castRingHom (ZMod p)) = 0 by
    simp [NormalizedFrac.num]; left; rw [← Polynomial.C_eq_intCast, hzm0, map_zero],
    zero_mul] at hmod
  have hzn_zp := algebraMap_intCast_ne_zero (ZMod p) (zNormFrac_not_dvd_n ϕ hp)
  have hn_zp := algebraMap_intCast_ne_zero (ZMod p) (rNormFrac_not_dvd_n ϕ hp)
  have hxn_zp : ϕ.xNumK (ZMod p) ≠ 0 := fun h0 ↦ hp.xRat_ne_C_zmod 0 (by simp [OddMorphismData.xRat, h0])
  have hrden0 : R.den.map (Int.castRingHom (ZMod p)) ≠ 0 := by
    simp only [NormalizedFrac.den, Polynomial.map_mul, Polynomial.map_C]
    exact mul_ne_zero (Polynomial.C_ne_zero.mpr (by simpa using hn_zp))
      (isPrimitive_map_zmod_ne_zero R.hb₀_prim)
  have hzden0 : Z.den.map (Int.castRingHom (ZMod p)) ≠ 0 := by
    simp only [NormalizedFrac.den, Polynomial.map_mul, Polynomial.map_C]
    exact mul_ne_zero (Polynomial.C_ne_zero.mpr (by simpa using hzn_zp))
      (isPrimitive_map_zmod_ne_zero Z.hb₀_prim)
  simp only [Polynomial.map_mul, Polynomial.map_neg] at hmod
  change 0 = (-ϕ.xNumK (ZMod p) * R.den.map (Int.castRingHom (ZMod p))) *
    Z.den.map (Int.castRingHom (ZMod p)) at hmod
  exact mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr hxn_zp) hrden0) hzden0 hmod.symm

lemma zNormFrac_eval_of_xDen_eq_zero (k : Type*) [Field k] [Algebra (ZMod p) k]
    {t₀ : k} (hxd : (ϕ.xDenK k).eval t₀ = 0) :
    ((zNormFrac ϕ).num.map (Int.castRingHom k)).eval t₀ = 0 ∧
      ((zNormFrac ϕ).den.map (Int.castRingHom k)).eval t₀ ≠ 0 := by
  let R := rNormFrac ϕ
  let Z := zNormFrac ϕ
  have hR := rNormFrac_eval_of_xDen_eq_zero ϕ hp k hxd
  have hzn_ne := algebraMap_intCast_ne_zero k (zNormFrac_not_dvd_n ϕ hp)
  have hm_ne := algebraMap_intCast_ne_zero k (rNormFrac_not_dvd_m ϕ hp)
  have hzm_ne := algebraMap_intCast_ne_zero k (zNormFrac_not_dvd_m ϕ hp)
  have hzd_ne : (Z.den.map (Int.castRingHom k)).eval t₀ ≠ 0 := by
    obtain ⟨Q, hQ⟩ := zNormFrac_b0_dvd_a0 Crv ϕ hp.coprime_rat
    have ha_ne : (R.a₀.map (Int.castRingHom k)).eval t₀ ≠ 0 := fun h0 ↦ hR.1 (by
      simp only [NormalizedFrac.num, Polynomial.map_mul, Polynomial.map_C, Polynomial.eval_mul,
        Polynomial.eval_C]
      change (R.m : k) * (R.a₀.map (Int.castRingHom k)).eval t₀ = 0
      rw [h0, mul_zero])
    have hQk := congrArg (fun u ↦ (u.map (Int.castRingHom k)).eval t₀) hQ
    simp only [Polynomial.map_mul, Polynomial.eval_mul] at hQk
    have hzb_ne : (Z.b₀.map (Int.castRingHom k)).eval t₀ ≠ 0 := fun h0 ↦
      ha_ne (by rw [hQk, h0, zero_mul])
    simpa [NormalizedFrac.den, Polynomial.map_mul, Polynomial.map_C, Polynomial.eval_mul,
      Polynomial.eval_C] using mul_ne_zero hzn_ne hzb_ne
  refine ⟨?_, hzd_ne⟩
  let L := Polynomial.X - Polynomial.C t₀
  have hL_irr : Irreducible L := Polynomial.irreducible_X_sub_C t₀
  have hfm_L : ∀ u : Polynomial k, u ≠ 0 → FiniteMultiplicity L u :=
    fun _ hu ↦ .of_not_isUnit hL_irr.not_isUnit hu
  have hznum_ne0 : Z.num.map (Int.castRingHom k) ≠ 0 := by
    have hza_k : Z.a₀.map (Int.castRingHom k) ≠ 0 := by
      rw [show Z.a₀.map (Int.castRingHom k) = (Z.a₀.map (Int.castRingHom (ZMod p))).map
          (algebraMap (ZMod p) k) by rw [Polynomial.map_map]; congr 1; ext x; simp,
        Polynomial.map_ne_zero_iff (algebraMap (ZMod p) k).injective]
      exact isPrimitive_map_zmod_ne_zero Z.ha₀_prim
    simpa [NormalizedFrac.num, Polynomial.map_mul, Polynomial.map_C] using
      mul_ne_zero (Polynomial.C_ne_zero.mpr hzm_ne) hza_k
  have hrnum_k : R.num.map (Int.castRingHom k) ≠ 0 := fun h0 ↦ hR.1 (by rw [show (rNormFrac ϕ).num.map (Int.castRingHom k) = 0 from h0, Polynomial.eval_zero])
  have hxden_k : ϕ.xDenK k ≠ 0 := hp.xDenK_ne_zero_of_algebra k
  have hpoly_k := rNormFrac_poly_eq_ring ϕ k
  have hg_k : Crv.g.map (Int.castRingHom k) ≠ 0 := (hp.curve_good.squarefree_of_algebra k).ne_zero
  have hrden_k : R.den.map (Int.castRingHom k) ≠ 0 := fun h0 ↦ by
    rw [h0, zero_pow two_ne_zero, mul_zero] at hpoly_k
    exact mul_ne_zero (mul_ne_zero hg_k (pow_ne_zero 2 hrnum_k)) (pow_ne_zero 3 hxden_k)
      hpoly_k.symm
  have hxn_ne := eval_ne_zero_of_isCoprime (coprime_x_of_algebra ϕ hp k) hxd
  have hP_eval_ne : (ϕ.xNumK k ^ 3 + Polynomial.C (E.a : k) * ϕ.xNumK k * ϕ.xDenK k ^ 2 +
      Polynomial.C (E.b : k) * ϕ.xDenK k ^ 3).eval t₀ ≠ 0 := by
    simpa [hxd] using pow_ne_zero 3 hxn_ne
  have hP_ne0 : ϕ.xNumK k ^ 3 + Polynomial.C (E.a : k) * ϕ.xNumK k * ϕ.xDenK k ^ 2 +
      Polynomial.C (E.b : k) * ϕ.xDenK k ^ 3 ≠ 0 := fun h0 ↦
    hP_eval_ne (by rw [h0, Polynomial.eval_zero])
  have hmP : multiplicity L (ϕ.xNumK k ^ 3 + Polynomial.C (E.a : k) * ϕ.xNumK k * ϕ.xDenK k ^ 2 +
      Polynomial.C (E.b : k) * ϕ.xDenK k ^ 3) = 0 :=
    multiplicity_eq_zero_of_not_dvd fun hdvd ↦ hP_eval_ne (Polynomial.dvd_iff_isRoot.mp hdvd)
  have hm_R : multiplicity L (R.num.map (Int.castRingHom k)) = 0 :=
    multiplicity_eq_zero_of_not_dvd fun hdvd ↦ hR.1 (Polynomial.dvd_iff_isRoot.mp hdvd)
  have hm_rden : 2 * multiplicity L (R.den.map (Int.castRingHom k)) =
      multiplicity L (Crv.g.map (Int.castRingHom k)) + 3 * multiplicity L (ϕ.xDenK k) := by
    have hmult := congrArg (multiplicity L) hpoly_k
    rw [multiplicity_mul hL_irr.prime (hL_irr.prime.finiteMultiplicity_mul (hfm_L _ hP_ne0)
          ((hfm_L _ hrden_k).pow hL_irr.prime)),
      multiplicity_pow hL_irr.prime, hmP, zero_add,
      multiplicity_mul hL_irr.prime (hL_irr.prime.finiteMultiplicity_mul
        (hL_irr.prime.finiteMultiplicity_mul (hfm_L _ hg_k) ((hfm_L _ hrnum_k).pow hL_irr.prime))
        ((hfm_L _ hxden_k).pow hL_irr.prime)),
      multiplicity_mul hL_irr.prime (hL_irr.prime.finiteMultiplicity_mul (hfm_L _ hg_k)
        ((hfm_L _ hrnum_k).pow hL_irr.prime)),
      multiplicity_pow hL_irr.prime, hm_R, mul_zero, add_zero, multiplicity_pow hL_irr.prime] at hmult
    exact hmult
  have hxden_pos : 1 ≤ multiplicity L (ϕ.xDenK k) :=
    (hfm_L _ hxden_k).pow_dvd_iff_le_multiplicity.mp (by simpa [L] using Polynomial.dvd_iff_isRoot.mpr hxd)
  have hrden_gt_xden : multiplicity L (ϕ.xDenK k) < multiplicity L (R.den.map (Int.castRingHom k)) := by
    omega
  have hxnum_k : ϕ.xNumK k ≠ 0 := fun h0 ↦ hxn_ne (by simp [h0])
  have hm_xnum : multiplicity L (ϕ.xNumK k) = 0 :=
    multiplicity_eq_zero_of_not_dvd fun hdvd ↦ hxn_ne (Polynomial.dvd_iff_isRoot.mp hdvd)
  have hzden_k : Z.den.map (Int.castRingHom k) ≠ 0 := fun h0 ↦ hzd_ne (by simp [h0])
  have hm_zden : multiplicity L (Z.den.map (Int.castRingHom k)) = 0 :=
    multiplicity_eq_zero_of_not_dvd fun hdvd ↦ hzd_ne (Polynomial.dvd_iff_isRoot.mp hdvd)
  have heq_k : Z.num.map (Int.castRingHom k) * (ϕ.xDenK k * R.num.map (Int.castRingHom k)) =
      (-ϕ.xNumK k * R.den.map (Int.castRingHom k)) * Z.den.map (Int.castRingHom k) := by
    simpa only [Z, R, Polynomial.map_mul, Polynomial.map_neg, OddMorphismData.xNumK,
      OddMorphismData.xDenK] using Z.map_field_eq k
  have hmult_z := congrArg (multiplicity L) heq_k
  rw [multiplicity_mul hL_irr.prime (hL_irr.prime.finiteMultiplicity_mul (hfm_L _ hznum_ne0)
        (hL_irr.prime.finiteMultiplicity_mul (hfm_L _ hxden_k) (hfm_L _ hrnum_k))),
    multiplicity_mul hL_irr.prime (hL_irr.prime.finiteMultiplicity_mul (hfm_L _ hxden_k)
      (hfm_L _ hrnum_k)),
    hm_R, add_zero,
    multiplicity_mul hL_irr.prime (hL_irr.prime.finiteMultiplicity_mul
      (hL_irr.prime.finiteMultiplicity_mul (hfm_L _ (neg_ne_zero.mpr hxnum_k)) (hfm_L _ hrden_k))
      (hfm_L _ hzden_k)),
    multiplicity_mul hL_irr.prime (hL_irr.prime.finiteMultiplicity_mul
      (hfm_L _ (neg_ne_zero.mpr hxnum_k)) (hfm_L _ hrden_k)),
    hm_zden, add_zero, multiplicity_neg, hm_xnum, zero_add] at hmult_z
  exact Polynomial.dvd_iff_isRoot.mp (by
    simpa using (hfm_L _ hznum_ne0).pow_dvd_iff_le_multiplicity.mpr (by omega : 1 ≤ _))

end GoodReductionZNormFrac

section EvaluationAndLemma31

variable {E : EllipticModelℤ} {Crv : HyperellipticCurveData} (ϕ : OddMorphismData E Crv.g)

section EvalFracHelpers

variable (K : Type*) [Field K]

private lemma evalPoint_eq_some_of_frac_equation_aux
    (d : K) {r₁ r₂ : Polynomial ℤ} (pt : HyperellipticAffinePoint (Crv.g.map (Int.castRingHom K)) d)
    (hxpt : (ϕ.xDenK K).eval pt.t ≠ 0) (hr₂pt : (r₂.map (Int.castRingHom K)).eval pt.t ≠ 0)
    (hev2 : ((ϕ.xNumK K).eval pt.t ^ 3 +
          (E.a : K) * (ϕ.xNumK K).eval pt.t * (ϕ.xDenK K).eval pt.t ^ 2 +
          (E.b : K) * (ϕ.xDenK K).eval pt.t ^ 3) * (r₂.map (Int.castRingHom K)).eval pt.t ^ 2 =
        d * pt.w ^ 2 * (r₁.map (Int.castRingHom K)).eval pt.t ^ 2 * (ϕ.xDenK K).eval pt.t ^ 3) :
    (E.twistCurve d).toAffine.Equation
      (d * ((ϕ.xNumK K).eval pt.t / (ϕ.xDenK K).eval pt.t))
      (d ^ 2 * ((r₁.map (Int.castRingHom K)).eval pt.t / (r₂.map (Int.castRingHom K)).eval pt.t) *
        pt.w) := by
  rw [WeierstrassCurve.Affine.equation_iff]
  simp only [EllipticModelℤ.twistCurve, zero_mul, add_zero]
  field_simp [hxpt, hr₂pt]
  linear_combination -d ^ 3 * hev2

private lemma evalPoint_eq_some_of_frac_equation
    (d : K) (hx : ϕ.xDenK K ≠ 0) (hr : ϕ.rDenK K ≠ 0)
    {r₁ r₂ : Polynomial ℤ} (hfrac : r₁ * ϕ.rDen = ϕ.rNum * r₂) (hr₂ : r₂.map (Int.castRingHom K) ≠ 0)
    (pt : HyperellipticAffinePoint (Crv.g.map (Int.castRingHom K)) d)
    (hxpt : (ϕ.xDenK K).eval pt.t ≠ 0) (hr₂pt : (r₂.map (Int.castRingHom K)).eval pt.t ≠ 0) :
    (E.twistCurve d).toAffine.Equation
      (d * ((ϕ.xNumK K).eval pt.t / (ϕ.xDenK K).eval pt.t))
      (d ^ 2 * ((r₁.map (Int.castRingHom K)).eval pt.t / (r₂.map (Int.castRingHom K)).eval pt.t) *
        pt.w) := by
  let r₁K := r₁.map (Int.castRingHom K)
  let r₂K := r₂.map (Int.castRingHom K)
  have heq_frac_K : r₁K * ϕ.rDenK K = ϕ.rNumK K * r₂K := by
    simpa only [r₁K, r₂K, Polynomial.map_mul, OddMorphismData.rDenK, OddMorphismData.rNumK] using
      congrArg (Polynomial.map (Int.castRingHom K)) hfrac
  have hpoly_ev := congrArg (Polynomial.eval pt.t) (ϕ.poly_eq_ring K)
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_C] at hpoly_ev
  have hfrac_ev := congrArg (Polynomial.eval pt.t) heq_frac_K
  simp only [Polynomial.eval_mul] at hfrac_ev
  have hg_pt : (Crv.g.map (Int.castRingHom K)).eval pt.t = d * pt.w ^ 2 := pt.eq.symm
  refine evalPoint_eq_some_of_frac_equation_aux ϕ K d pt hxpt hr₂pt ?_
  by_cases hrd0 : (ϕ.rDenK K).eval pt.t = 0
  · have hr_rat : ϕ.rRat K = algebraMap K[X] (RatFunc K) r₁K /
        algebraMap K[X] (RatFunc K) r₂K := by
      rw [OddMorphismData.rRat, div_eq_div_iff (RatFunc.algebraMap_ne_zero hr)
        (RatFunc.algebraMap_ne_zero hr₂), ← map_mul, ← map_mul]
      exact congrArg (algebraMap K[X] (RatFunc K)) heq_frac_K.symm
    have hrat_id := ϕ.rat_eq_of_ne_zero K hx hr
    rw [hr_rat, OddMorphismData.xRat] at hrat_id
    have hpoly_frac : (ϕ.xNumK K ^ 3 + Polynomial.C (E.a : K) * ϕ.xNumK K * ϕ.xDenK K ^ 2 +
          Polynomial.C (E.b : K) * ϕ.xDenK K ^ 3) * r₂K ^ 2 =
        Crv.g.map (Int.castRingHom K) * r₁K ^ 2 * ϕ.xDenK K ^ 3 := by
      apply IsFractionRing.injective K[X] (RatFunc K)
      have h1 := RatFunc.algebraMap_ne_zero hx
      have h2' : algebraMap K[X] (RatFunc K) r₂K ≠ 0 := RatFunc.algebraMap_ne_zero hr₂
      rw [div_pow, div_pow, RatFunc.algebraMap_eq_C] at hrat_id
      simp only [map_add, map_mul, map_pow, RatFunc.algebraMap_C] at hrat_id ⊢
      field_simp [h1, h2'] at hrat_id ⊢
      linear_combination hrat_id
    have hev2 := congrArg (Polynomial.eval pt.t) hpoly_frac
    simpa only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow,
      Polynomial.eval_C, hg_pt] using hev2
  · apply mul_right_cancel₀ (pow_ne_zero 2 hrd0)
    calc ((ϕ.xNumK K).eval pt.t ^ 3 + (E.a : K) * (ϕ.xNumK K).eval pt.t *
            (ϕ.xDenK K).eval pt.t ^ 2 + (E.b : K) * (ϕ.xDenK K).eval pt.t ^ 3) *
            r₂K.eval pt.t ^ 2 * (ϕ.rDenK K).eval pt.t ^ 2
        = ((ϕ.xNumK K).eval pt.t ^ 3 * (ϕ.rDenK K).eval pt.t ^ 2 +
            (E.a : K) * (ϕ.xNumK K).eval pt.t * (ϕ.xDenK K).eval pt.t ^ 2 *
              (ϕ.rDenK K).eval pt.t ^ 2 +
            (E.b : K) * (ϕ.xDenK K).eval pt.t ^ 3 * (ϕ.rDenK K).eval pt.t ^ 2) *
            r₂K.eval pt.t ^ 2 := by ring
      _ = d * pt.w ^ 2 * ((ϕ.rNumK K).eval pt.t * r₂K.eval pt.t) ^ 2 *
            (ϕ.xDenK K).eval pt.t ^ 3 := by rw [hpoly_ev, hg_pt]; ring
      _ = _ := by rw [← hfrac_ev]; ring

lemma evalPoint_eq_some_of_frac
    (h2 : (2 : K) ≠ 0) (hg : Squarefree (Crv.g.map (Int.castRingHom K)))
    (hdeg : 0 < (Crv.g.map (Int.castRingHom K)).natDegree)
    {d : K} (hd : d ≠ 0) [Fact (Irreducible (twistCurvePoly K (Crv.g.map (Int.castRingHom K)) d))]
    [(E.twistCurve d).IsElliptic]
    (hx : ϕ.xDenK K ≠ 0) (hr : ϕ.rDenK K ≠ 0)
    (hnc : ∀ c : K, ϕ.xRat K ≠ RatFunc.C c)
    {r₁ r₂ : Polynomial ℤ} (hfrac : r₁ * ϕ.rDen = ϕ.rNum * r₂) (hr₂ : r₂.map (Int.castRingHom K) ≠ 0)
    (pt : HyperellipticAffinePoint (Crv.g.map (Int.castRingHom K)) d)
    (hxpt : (ϕ.xDenK K).eval pt.t ≠ 0)
    (hr₂pt : (r₂.map (Int.castRingHom K)).eval pt.t ≠ 0) :
    ∃ hns : (E.twistCurve d).toAffine.Nonsingular
        (d * ((ϕ.xNumK K).eval pt.t / (ϕ.xDenK K).eval pt.t))
        (d ^ 2 * ((r₁.map (Int.castRingHom K)).eval pt.t / (r₂.map (Int.castRingHom K)).eval pt.t) *
          pt.w),
      evalPoint ϕ K h2 hg hdeg hd hx hr hnc pt =
        WeierstrassCurve.Affine.Point.some _ _ hns :=
  ⟨WeierstrassCurve.Affine.equation_iff_nonsingular.mp
      (evalPoint_eq_some_of_frac_equation ϕ K d hx hr hfrac hr₂ pt hxpt hr₂pt),
    evalPlace_eq_some_of_valuation_lt_one ϕ K d hx hr
      (ϕ.twistXRat_ne_C_of_xRat_ne_C hd hnc) (placeOfAffinePoint h2 Crv hg hdeg hd pt) _
      (evalPlace_valX_lt_one_of_xDen_eval_ne_zero ϕ K h2 hg hdeg hd hx pt hxpt)
      (evalPlace_valY_lt_one_of_frac ϕ K h2 hg hdeg hd hr hfrac hr₂ pt hr₂pt)⟩

end EvalFracHelpers

private lemma rNormFrac_den_eval_ne_zero_of_charZero (K : Type*) [Field K] [CharZero K]
    (hcopℚ : IsCoprime (ϕ.xNumK ℚ) (ϕ.xDenK ℚ)) {t : K} (hxd : (ϕ.xDenK K).eval t ≠ 0) :
    ((rNormFrac ϕ).den.map (Int.castRingHom K)).eval t ≠ 0 := by
  let R := rNormFrac ϕ
  obtain ⟨P₀, hP₀⟩ := rNormFrac_b0_dvd_xDen_sq Crv ϕ hcopℚ
  have hP₀K := congrArg (fun u ↦ (u.map (Int.castRingHom K)).eval t) hP₀
  simp only [Polynomial.map_mul, Polynomial.map_pow, Polynomial.eval_mul, Polynomial.eval_pow] at hP₀K
  change (ϕ.xDenK K).eval t ^ 2 =
    (R.b₀.map (Int.castRingHom K)).eval t * (P₀.map (Int.castRingHom K)).eval t at hP₀K
  have hb0_ne : (R.b₀.map (Int.castRingHom K)).eval t ≠ 0 := fun h0 ↦ by
    rw [h0, zero_mul] at hP₀K; exact pow_ne_zero 2 hxd hP₀K
  have hn_ne : ((R.n : ℤ) : K) ≠ 0 :=
    Int.cast_ne_zero.mpr (Int.natCast_ne_zero.mpr R.hn_pos.ne')
  simpa [R, NormalizedFrac.den, Polynomial.map_mul, Polynomial.map_C, Polynomial.eval_mul,
    Polynomial.eval_C] using mul_ne_zero hn_ne hb0_ne

private lemma map_intCast_comp {K L : Type*} [Field K] [Field L] (f : K →+* L) (q : Polynomial ℤ) :
    q.map (Int.castRingHom L) = (q.map (Int.castRingHom K)).map f := by
  rw [Polynomial.map_map]; congr 1; ext x; simp

/-- Compatibility of `evalPoint` with a field homomorphism `f : K →+* L` (when `CharZero K`). -/
lemma evalPoint_mapAlong {K L : Type*} [Field K] [CharZero K] [Field L]
    (f : K →+* L)
    (hcopK : IsCoprime (ϕ.xNumK K) (ϕ.xDenK K))
    (hcopℚ : IsCoprime (ϕ.xNumK ℚ) (ϕ.xDenK ℚ))
    [(E.toWeierstrassCurve K).IsElliptic] [(E.toWeierstrassCurve L).IsElliptic]
    {d : K} (hd : d ≠ 0)
    [Fact (Irreducible (twistCurvePoly K (Crv.g.map (Int.castRingHom K)) d))]
    [Fact (Irreducible (twistCurvePoly L (Crv.g.map (Int.castRingHom L)) (f d)))]
    (pt : HyperellipticAffinePoint (Crv.g.map (Int.castRingHom K)) d) :
    have : (2 : K) ≠ 0 := by norm_num
    have : (2 : L) ≠ 0 := fun h0 ↦
      (by norm_num : (2 : K) ≠ 0) (f.injective (by rw [map_ofNat, h0, map_zero]))
    have : Squarefree (Crv.g.map (Int.castRingHom K)) := curve_sqfree_of_charZero Crv K
    have : Squarefree (Crv.g.map (Int.castRingHom L)) :=
      @curve_sqfree_of_charZero Crv L _ (_root_.charZero_of_injective_ringHom f.injective)
    have : 0 < (Crv.g.map (Int.castRingHom K)).natDegree := by
      rw [Polynomial.natDegree_map_eq_of_injective Int.cast_injective]
      exact Crv.deg_pos
    have : 0 < (Crv.g.map (Int.castRingHom L)).natDegree := by
      have := _root_.charZero_of_injective_ringHom f.injective
      rw [Polynomial.natDegree_map_eq_of_injective Int.cast_injective]
      exact Crv.deg_pos
    have hEllK : (E.twistCurve d).IsElliptic := isElliptic_twist_of_isElliptic E hd
    have hEllL : (E.twistCurve (f d)).IsElliptic :=
      isElliptic_twist_of_isElliptic E ((map_ne_zero f).mpr hd)
    have hxK : ϕ.xDenK K ≠ 0 := by
      rw [OddMorphismData.xDenK, Polynomial.map_ne_zero_iff Int.cast_injective]; exact ϕ.xDen_ne_zero
    have hrK : ϕ.rDenK K ≠ 0 := by
      rw [OddMorphismData.rDenK, Polynomial.map_ne_zero_iff Int.cast_injective]; exact ϕ.rDen_ne_zero
    have hncK : ∀ c : K, ϕ.xRat K ≠ RatFunc.C c := by
      intro c hc
      have htr : Transcendental K (ϕ.xRat K) := by
        -- since `ϕ.xNumK K, ϕ.xDenK K` coprime and max natDegree > 0
        have hpos : 0 < max (ϕ.xNumK K).natDegree (ϕ.xDenK K).natDegree := by
          rw [← ϕ.xNumK_map (algebraMap ℚ K), ← ϕ.xDenK_map (algebraMap ℚ K),
            Polynomial.natDegree_map_eq_of_injective (algebraMap ℚ K).injective,
            Polynomial.natDegree_map_eq_of_injective (algebraMap ℚ K).injective]
          by_contra hle
          have h0 : max (ϕ.xNumK ℚ).natDegree (ϕ.xDenK ℚ).natDegree = 0 := by omega
          have hnum0 : (ϕ.xNumK ℚ).natDegree = 0 := by omega
          have hden0 : (ϕ.xDenK ℚ).natDegree = 0 := by omega
          apply ϕ.x_nonconst ((ϕ.xNumK ℚ).coeff 0 / (ϕ.xDenK ℚ).coeff 0)
          conv_lhs => rw [← OddMorphismData.xNumK, ← OddMorphismData.xDenK,
            Polynomial.eq_C_of_natDegree_eq_zero hnum0,
            Polynomial.eq_C_of_natDegree_eq_zero hden0,
            RatFunc.algebraMap_C, RatFunc.algebraMap_C, ← map_div₀ RatFunc.C]
        exact RatFunc.transcendental_of_ne_C _ (fun ⟨c', hc'⟩ ↦
          finrank_ratFunc_div_ne_C_of_max_pos hxK hcopK hpos c' hc')
      exact htr ⟨Polynomial.X - Polynomial.C c, Polynomial.X_sub_C_ne_zero c, by simp [hc]⟩
    have hxL : ϕ.xDenK L ≠ 0 := by
      rw [← ϕ.xDenK_map f, Polynomial.map_ne_zero_iff f.injective]; exact hxK
    have hrL : ϕ.rDenK L ≠ 0 := by
      rw [← ϕ.rDenK_map f, Polynomial.map_ne_zero_iff f.injective]; exact hrK
    have hncL : ∀ c : L, ϕ.xRat L ≠ RatFunc.C c := by
      have hcopL : IsCoprime (ϕ.xNumK L) (ϕ.xDenK L) := by
        rw [← ϕ.xNumK_map f, ← ϕ.xDenK_map f]; exact hcopK.map (Polynomial.mapRingHom f)
      intro c hc
      have hpos : 0 < max (ϕ.xNumK L).natDegree (ϕ.xDenK L).natDegree := by
        rw [← ϕ.xNumK_map f, ← ϕ.xDenK_map f,
          Polynomial.natDegree_map_eq_of_injective f.injective,
          Polynomial.natDegree_map_eq_of_injective f.injective]
        by_contra hle
        have h0 : max (ϕ.xNumK K).natDegree (ϕ.xDenK K).natDegree = 0 := by omega
        have hnum0 : (ϕ.xNumK K).natDegree = 0 := by omega
        have hden0 : (ϕ.xDenK K).natDegree = 0 := by omega
        apply hncK ((ϕ.xNumK K).coeff 0 / (ϕ.xDenK K).coeff 0)
        rw [OddMorphismData.xRat]
        conv_lhs => rw [Polynomial.eq_C_of_natDegree_eq_zero hnum0,
          Polynomial.eq_C_of_natDegree_eq_zero hden0,
          RatFunc.algebraMap_C, RatFunc.algebraMap_C, ← map_div₀ RatFunc.C]
      exact finrank_ratFunc_div_ne_C_of_max_pos hxL hcopL hpos c hc
    have hmap_W : (E.twistCurve d).toAffine.map f = (E.twistCurve (f d)).toAffine := by
      ext <;> simp [EllipticModelℤ.twistCurve]
    AddEquiv.cast (M := fun V : WeierstrassCurve.Affine L ↦ V.Point) hmap_W
        (WeierstrassCurve.Affine.Point.mapAlong f f.injective
          (evalPoint ϕ K ‹_› ‹_› ‹_› hd hxK hrK hncK pt)) =
      evalPoint ϕ L ‹_› ‹_› ‹_› ((map_ne_zero f).mpr hd) hxL hrL hncL
        (⟨f pt.t, f pt.w, by
            have hpt := congrArg f pt.eq
            rw [map_mul, map_pow] at hpt
            have hmp : (Crv.g.map (Int.castRingHom L)).eval (f pt.t) =
                f ((Crv.g.map (Int.castRingHom K)).eval pt.t) := by
              rw [Polynomial.eval_map, Polynomial.eval_map, Polynomial.hom_eval₂]
              congr 1; ext n; simp
            rw [hmp, hpt]⟩ : HyperellipticAffinePoint (Crv.g.map (Int.castRingHom L)) (f d)) := by
  intro h2K h2L hgK hgL hdK hdL hEllK hEllL hxK hrK hncK hxL hrL hncL hmap_W
  let ptL : HyperellipticAffinePoint (Crv.g.map (Int.castRingHom L)) (f d) :=
    ⟨f pt.t, f pt.w, by
      rw [map_intCast_comp f Crv.g, Polynomial.eval_map_apply, ← pt.eq, map_mul, map_pow]⟩
  by_cases hxd : (ϕ.xDenK K).eval pt.t = 0
  · have hx0K := evalPoint_eq_zero_of_xDen_eq_zero ϕ K h2K hgK hdK hd hxK hrK hncK hcopK pt hxd
    have hcopL : IsCoprime (ϕ.xNumK L) (ϕ.xDenK L) := by
      rw [← ϕ.xNumK_map f, ← ϕ.xDenK_map f]; exact hcopK.map (Polynomial.mapRingHom f)
    have hxdL : (ϕ.xDenK L).eval ptL.t = 0 := by
      dsimp only [ptL]; rw [← ϕ.xDenK_map f, Polynomial.eval_map_apply, hxd, map_zero]
    have hx0L := evalPoint_eq_zero_of_xDen_eq_zero ϕ L h2L hgL hdL ((map_ne_zero f).mpr hd)
      hxL hrL hncL hcopL ptL hxdL
    rw [hx0K, hx0L, WeierstrassCurve.Affine.Point.mapAlong_zero, map_zero]
  · let R := rNormFrac ϕ
    have hden_neK := rNormFrac_den_eval_ne_zero_of_charZero ϕ K hcopℚ hxd
    have hr₂K_ne : R.den.map (Int.castRingHom K) ≠ 0 := fun h0 ↦
      hden_neK (by rw [h0, Polynomial.eval_zero])
    have hr₂L_ne : R.den.map (Int.castRingHom L) ≠ 0 := by
      rw [map_intCast_comp f R.den]; exact (Polynomial.map_ne_zero_iff f.injective).mpr hr₂K_ne
    have hxdL : (ϕ.xDenK L).eval ptL.t ≠ 0 := by
      dsimp only [ptL]; rw [← ϕ.xDenK_map f, Polynomial.eval_map_apply]; exact (map_ne_zero f).mpr hxd
    have hden_neL : (R.den.map (Int.castRingHom L)).eval ptL.t ≠ 0 := by
      dsimp only [ptL]; rw [map_intCast_comp f R.den, Polynomial.eval_map_apply]
      exact (map_ne_zero f).mpr hden_neK
    obtain ⟨_, hK⟩ := evalPoint_eq_some_of_frac ϕ K h2K hgK hdK hd hxK hrK hncK R.heq' hr₂K_ne pt hxd hden_neK
    obtain ⟨_, hL⟩ := evalPoint_eq_some_of_frac ϕ L h2L hgL hdL ((map_ne_zero f).mpr hd)
      hxL hrL hncL R.heq' hr₂L_ne ptL hxdL hden_neL
    rw [hK, hL, WeierstrassCurve.Affine.Point.mapAlong_some, affine_cast_some]
    congr 1
    · rw [map_mul, map_div₀, ← ϕ.xNumK_map f, ← ϕ.xDenK_map f,
        Polynomial.eval_map_apply, Polynomial.eval_map_apply]
    · dsimp only [ptL]
      rw [map_mul, map_mul, map_pow, map_div₀, map_intCast_comp f R.num,
        map_intCast_comp f R.den, Polynomial.eval_map_apply, Polynomial.eval_map_apply]

section PadicAndLemma31

variable {p : ℕ} [Fact p.Prime] (hp : ϕ.HasGoodReductionAt p)

include hp

/-- **Lemma 3.1(iii) (`padicReductionHom_evalPoint`)**:
For any integral point `ptℤ ∈ C_d(ℤ_p)` with `d ∈ ℤ_p^×` (`d mod p ≠ 0`) and good reduction at `p`,
evaluating `ϕ` in `ℚ_p` and reducing mod `p` via `padicReductionHom` equals evaluating `ϕ` over `𝔽_p`
at the reduced point `pt₀ ∈ C_{d₀}(𝔽_p)` (including at poles of `x(t)` or `r(t)` mod `p`). -/
theorem padicReductionHom_evalPoint (d : ℤ_[p]) (hd₀ : d.toZMod ≠ 0)
    [Fact (Irreducible (twistCurvePoly ℚ_[p] (Crv.g.map (Int.castRingHom ℚ_[p])) (d : ℚ_[p])))]
    [Fact (Irreducible (twistCurvePoly (ZMod p) (Crv.g.map (Int.castRingHom (ZMod p))) d.toZMod))]
    (ptℤ : HyperellipticAffinePoint (Crv.g.map (Int.castRingHom ℤ_[p])) d) :
    have : (2 : ℚ_[p]) ≠ 0 := by norm_num
    have : (2 : ZMod p) ≠ 0 := hp.curve_good.two_ne_zero
    have : Squarefree (Crv.g.map (Int.castRingHom ℚ_[p])) := curve_sqfree_of_charZero Crv ℚ_[p]
    have : Squarefree (Crv.g.map (Int.castRingHom (ZMod p))) := hp.curve_good.2.2.2
    have : 0 < (Crv.g.map (Int.castRingHom ℚ_[p])).natDegree := by
      rw [Polynomial.natDegree_map_eq_of_injective Int.cast_injective]
      exact Crv.deg_pos
    have : 0 < (Crv.g.map (Int.castRingHom (ZMod p))).natDegree := by
      change 0 < (Crv.polyK (ZMod p)).natDegree
      rw [hp.curve_good.natDegree_polyK_zmod]; exact Crv.deg_pos
    have hd : (d : ℚ_[p]) ≠ 0 := fun h0 ↦ hd₀ (by
      have hd_int : d = 0 := PadicInt.coe_inj.mp (by simpa using h0)
      rw [hd_int, map_zero])
    have : (E.toWeierstrassCurve ℚ_[p]).IsElliptic := E.isElliptic_of_charZero
    have : (E.toWeierstrassCurve (ZMod p)).IsElliptic := E.isElliptic_zmod hp.elliptic_good
    have : (E.twistCurve (d : ℚ_[p])).IsElliptic := isElliptic_twist_of_isElliptic E hd
    have : (E.twistCurve d.toZMod).IsElliptic := isElliptic_twist_of_isElliptic E hd₀
    have hxQ : ϕ.xDenK ℚ_[p] ≠ 0 := by
      rw [OddMorphismData.xDenK, Polynomial.map_ne_zero_iff Int.cast_injective]; exact ϕ.xDen_ne_zero
    have hrQ : ϕ.rDenK ℚ_[p] ≠ 0 := by
      rw [OddMorphismData.rDenK, Polynomial.map_ne_zero_iff Int.cast_injective]; exact ϕ.rDen_ne_zero
    have hxZ : ϕ.xDenK (ZMod p) ≠ 0 := hp.xDenK_ne_zero_zmod
    have hrZ : ϕ.rDenK (ZMod p) ≠ 0 := hp.rDenK_ne_zero_zmod
    have hncQ : ∀ c : ℚ_[p], ϕ.xRat ℚ_[p] ≠ RatFunc.C c := by
      have hcopQ : IsCoprime (ϕ.xNumK ℚ_[p]) (ϕ.xDenK ℚ_[p]) := by
        rw [← ϕ.xNumK_map (algebraMap ℚ ℚ_[p]), ← ϕ.xDenK_map (algebraMap ℚ ℚ_[p])]
        exact hp.coprime_rat.map (Polynomial.mapRingHom (algebraMap ℚ ℚ_[p]))
      have hpos : 0 < max (ϕ.xNumK ℚ_[p]).natDegree (ϕ.xDenK ℚ_[p]).natDegree := by
        rw [← ϕ.xNumK_map (algebraMap ℚ ℚ_[p]), ← ϕ.xDenK_map (algebraMap ℚ ℚ_[p]),
          Polynomial.natDegree_map_eq_of_injective (algebraMap ℚ ℚ_[p]).injective,
          Polynomial.natDegree_map_eq_of_injective (algebraMap ℚ ℚ_[p]).injective]
        exact hp.max_natDegree_rat_pos
      exact finrank_ratFunc_div_ne_C_of_max_pos hxQ hcopQ hpos
    have hncZ : ∀ c : ZMod p, ϕ.xRat (ZMod p) ≠ RatFunc.C c := hp.xRat_ne_C_zmod
    have hEll_red : ((E.twistCurve d).map PadicInt.toZMod).IsElliptic := by
      rw [twistCurve_map_toZMod_eq E d]; infer_instance
    let ptQ : HyperellipticAffinePoint (Crv.g.map (Int.castRingHom ℚ_[p])) (d : ℚ_[p]) :=
      ⟨(ptℤ.t : ℚ_[p]), (ptℤ.w : ℚ_[p]), by
        have h := congrArg (algebraMap ℤ_[p] ℚ_[p]) ptℤ.eq
        simp only [map_mul, map_pow] at h
        rw [← padicInt_eval_coe Crv.g ptℤ.t]
        exact h⟩
    let ptZ : HyperellipticAffinePoint (Crv.g.map (Int.castRingHom (ZMod p))) d.toZMod :=
      ⟨ptℤ.t.toZMod, ptℤ.w.toZMod, by
        have h := congrArg PadicInt.toZMod ptℤ.eq
        simp only [map_mul, map_pow] at h
        rw [← padicInt_eval_toZMod Crv.g ptℤ.t]
        exact h⟩
    AddEquiv.cast (M := fun V : WeierstrassCurve (ZMod p) ↦ V.toAffine.Point)
        (twistCurve_map_toZMod_eq E d)
        (padicReductionHom (E.twistCurve d)
          (AddEquiv.cast (M := fun V : WeierstrassCurve ℚ_[p] ↦ V.toAffine.Point)
            (twistCurve_baseChange_padicInt_eq E d).symm
            (evalPoint ϕ ℚ_[p] ‹_› ‹_› ‹_› hd hxQ hrQ hncQ ptQ))) =
      evalPoint ϕ (ZMod p) ‹_› ‹_› ‹_› hd₀ hxZ hrZ hncZ ptZ := by
  intro h2Q h2Z hgQ hgZ hdQ hdZ hd hEQ hEZ hTdQ hTdZ hxQ hrQ hxZ hrZ hncQ hncZ hEll_red ptQ ptZ
  let R := rNormFrac ϕ
  by_cases hxdZ : (ϕ.xDenK (ZMod p)).eval ptZ.t = 0
  · have hQ_zero_Z := evalPoint_eq_zero_of_xDen_eq_zero ϕ (ZMod p) h2Z hgZ hdZ hd₀ hxZ hrZ hncZ
      hp.coprime_zmod ptZ hxdZ
    have hred_eq0 : padicReductionHom (E.twistCurve d)
        (AddEquiv.cast (M := fun V : WeierstrassCurve ℚ_[p] ↦ V.toAffine.Point)
          (twistCurve_baseChange_padicInt_eq E d).symm
          (evalPoint ϕ ℚ_[p] h2Q hgQ hdQ hd hxQ hrQ hncQ ptQ)) = 0 := by
      rw [padicReductionHom_eq_zero_iff]
      by_cases hxdQ : (ϕ.xDenK ℚ_[p]).eval ptQ.t = 0
      · left
        have hcopQ : IsCoprime (ϕ.xNumK ℚ_[p]) (ϕ.xDenK ℚ_[p]) := by
          rw [← ϕ.xNumK_map (algebraMap ℚ ℚ_[p]), ← ϕ.xDenK_map (algebraMap ℚ ℚ_[p])]
          exact hp.coprime_rat.map (Polynomial.mapRingHom (algebraMap ℚ ℚ_[p]))
        rw [evalPoint_eq_zero_of_xDen_eq_zero ϕ ℚ_[p] h2Q hgQ hdQ hd hxQ hrQ hncQ hcopQ ptQ hxdQ]
        exact map_zero _
      · right
        have hr2_ne := rNormFrac_den_eval_ne_zero_of_charZero ϕ ℚ_[p] hp.coprime_rat hxdQ
        have hr2_poly : R.den.map (Int.castRingHom ℚ_[p]) ≠ 0 := fun h0 ↦
          hr2_ne (by rw [h0, Polynomial.eval_zero])
        obtain ⟨hnsQ, hQ⟩ := evalPoint_eq_some_of_frac ϕ ℚ_[p] h2Q hgQ hdQ hd hxQ hrQ hncQ
          R.heq' hr2_poly ptQ hxdQ hr2_ne
        rw [hQ, weierstrass_cast_some, WeierstrassCurve.Affine.Point.xCoord_some]
        have hd_norm : ‖(d : ℚ_[p])‖ = 1 :=
          (padicInt_isUnit_iff_norm_eq_one d).mp
            (by_contra fun hnu ↦ hd₀ ((padicInt_toZMod_eq_zero_iff d).mpr hnu))
        have hxd_lt : ‖(ϕ.xDenK ℚ_[p]).eval ptQ.t‖ < 1 := by
          dsimp only [ptQ, OddMorphismData.xDenK]
          rw [← padicInt_eval_coe ϕ.xDen ptℤ.t]
          refine lt_of_le_of_ne (PadicInt.norm_le_one _) ?_
          exact mt (padicInt_isUnit_iff_norm_eq_one _).mpr
            (by rw [← padicInt_toZMod_eq_zero_iff, padicInt_eval_toZMod]; exact hxdZ)
        have hxn_norm : ‖(ϕ.xNumK ℚ_[p]).eval ptQ.t‖ = 1 := by
          dsimp only [ptQ, OddMorphismData.xNumK]
          rw [← padicInt_eval_coe ϕ.xNum ptℤ.t]
          refine (padicInt_isUnit_iff_norm_eq_one _).mp ?_
          rw [← not_not (a := IsUnit _), ← padicInt_toZMod_eq_zero_iff, padicInt_eval_toZMod]
          exact eval_ne_zero_of_isCoprime hp.coprime_zmod hxdZ
        rw [norm_mul, norm_div, hd_norm, hxn_norm, one_mul, one_div]
        exact (one_lt_inv₀ (norm_pos_iff.mpr hxdQ)).mpr hxd_lt
    rw [hred_eq0, map_zero, hQ_zero_Z]
  · obtain ⟨hxdQ, u_xd, hux_coe, hux_zm⟩ := padicInt_eval_div_lift ϕ.xDen ptℤ.t hxdZ
    have hden_neZ : (R.den.map (Int.castRingHom (ZMod p))).eval ptZ.t ≠ 0 := by
      rwa [ne_eq, rNormFrac_den_eval_eq_zero_iff ϕ hp (ZMod p) ptZ.t]
    obtain ⟨hden_neQ, u_r2, hur_coe, hur_zm⟩ := padicInt_eval_div_lift R.den ptℤ.t hden_neZ
    have hr2_neZ : R.den.map (Int.castRingHom (ZMod p)) ≠ 0 := fun h0 ↦ hden_neZ (by simp [h0])
    have hr2_neQ : R.den.map (Int.castRingHom ℚ_[p]) ≠ 0 := fun h0 ↦ hden_neQ (by simp [h0])
    obtain ⟨hnsQ, hQ⟩ := evalPoint_eq_some_of_frac ϕ ℚ_[p] h2Q hgQ hdQ hd hxQ hrQ hncQ
      R.heq' hr2_neQ ptQ hxdQ hden_neQ
    obtain ⟨_, hZ⟩ := evalPoint_eq_some_of_frac ϕ (ZMod p) h2Z hgZ hdZ hd₀ hxZ hrZ hncZ
      R.heq' hr2_neZ ptZ hxdZ hden_neZ
    let xℤ : ℤ_[p] := d * (ϕ.xNumK ℤ_[p]).eval ptℤ.t * u_xd
    let yℤ : ℤ_[p] := d ^ 2 * (R.num.map (Int.castRingHom ℤ_[p])).eval ptℤ.t * u_r2 * ptℤ.w
    have hx_coe : (xℤ : ℚ_[p]) =
        (d : ℚ_[p]) * ((ϕ.xNumK ℚ_[p]).eval ptQ.t / (ϕ.xDenK ℚ_[p]).eval ptQ.t) := by
      dsimp only [xℤ, ptQ, OddMorphismData.xNumK, OddMorphismData.xDenK]; push_cast
      rw [padicInt_eval_coe ϕ.xNum ptℤ.t, hux_coe, div_eq_mul_inv]; ring
    have hy_coe : (yℤ : ℚ_[p]) =
        (d : ℚ_[p]) ^ 2 *
          ((R.num.map (Int.castRingHom ℚ_[p])).eval ptQ.t /
            (R.den.map (Int.castRingHom ℚ_[p])).eval ptQ.t) * ptQ.w := by
      dsimp only [yℤ]; push_cast
      rw [padicInt_eval_coe R.num ptℤ.t, hur_coe, div_eq_mul_inv]; ring
    have hns_int : ((E.twistCurve d) ⁄ ℚ_[p]).toAffine.Nonsingular (xℤ : ℚ_[p]) (yℤ : ℚ_[p]) := by
      rw [twistCurve_baseChange_padicInt_eq E d, hx_coe, hy_coe]; exact hnsQ
    have hpt_cast : AddEquiv.cast (M := fun V : WeierstrassCurve ℚ_[p] ↦ V.toAffine.Point)
          (twistCurve_baseChange_padicInt_eq E d).symm
          (evalPoint ϕ ℚ_[p] h2Q hgQ hdQ hd hxQ hrQ hncQ ptQ) =
        .some (xℤ : ℚ_[p]) (yℤ : ℚ_[p]) hns_int := by
      rw [hQ, weierstrass_cast_some]; congr 1 <;> [exact hx_coe.symm; exact hy_coe.symm]
    rw [hpt_cast]
    change (AddEquiv.cast (M := fun V : WeierstrassCurve (ZMod p) ↦ V.toAffine.Point)
        (twistCurve_map_toZMod_eq E d))
      (padicReductionFun (E.twistCurve d) (.some (xℤ : ℚ_[p]) (yℤ : ℚ_[p]) hns_int)) = _
    rw [padicReductionFun_some_integral]
    refine (weierstrass_cast_some (twistCurve_map_toZMod_eq E d) _).trans ?_
    rw [hZ]
    congr 1
    · dsimp only [xℤ, ptZ, OddMorphismData.xNumK, OddMorphismData.xDenK]
      simp only [map_mul, padicInt_eval_toZMod ϕ.xNum ptℤ.t, hux_zm, div_eq_mul_inv]; ring
    · dsimp only [yℤ, ptZ]
      simp only [map_mul, map_pow, padicInt_eval_toZMod R.num ptℤ.t, hur_zm, div_eq_mul_inv]; ring

/-- **Lemma 3.1**: Summary bundle of the three core properties of `ϕ` on twists:
(i) oddness under hyperelliptic involution & constant degree `[K(C_d) : im K(E_d)] = oddMorphismDeg ϕ`;
(ii) twist compatibility under `d₁ = d₀ * λ²`;
(iii) compatibility with `padicReductionHom` at good primes `p` + fibre cardinality bound. -/
theorem lemma_3_1 :
    (∀ (d : ZMod p) (hd : d ≠ 0)
        [Fact (Irreducible (twistCurvePoly (ZMod p) (Crv.g.map (Int.castRingHom (ZMod p))) d))]
        (pt : HyperellipticAffinePoint (Crv.g.map (Int.castRingHom (ZMod p))) d),
        have : (E.toWeierstrassCurve (ZMod p)).IsElliptic := E.isElliptic_zmod hp.elliptic_good
        have : (E.twistCurve d).IsElliptic := isElliptic_twist_of_isElliptic E hd
        evalPoint ϕ (ZMod p) hp.curve_good.two_ne_zero hp.curve_good.2.2.2
            (by change 0 < (Crv.polyK (ZMod p)).natDegree
                rw [hp.curve_good.natDegree_polyK_zmod]; exact Crv.deg_pos)
            hd hp.xDenK_ne_zero_zmod hp.rDenK_ne_zero_zmod hp.xRat_ne_C_zmod pt.inv =
          -evalPoint ϕ (ZMod p) hp.curve_good.two_ne_zero hp.curve_good.2.2.2
            (by change 0 < (Crv.polyK (ZMod p)).natDegree
                rw [hp.curve_good.natDegree_polyK_zmod]; exact Crv.deg_pos)
            hd hp.xDenK_ne_zero_zmod hp.rDenK_ne_zero_zmod hp.xRat_ne_C_zmod pt) ∧
    (∀ (K : Type*) [Field K] [CharZero K] [(E.toWeierstrassCurve K).IsElliptic]
        {d₀ : K} (hd₀ : d₀ ≠ 0) (lam : Kˣ)
        [Fact (Irreducible (twistCurvePoly K (Crv.g.map (Int.castRingHom K)) d₀))]
        [Fact (Irreducible (twistCurvePoly K (Crv.g.map (Int.castRingHom K)) (d₀ * (lam : K) ^ 2)))]
        (pt : HyperellipticAffinePoint (Crv.g.map (Int.castRingHom K)) (d₀ * (lam : K) ^ 2)),
        have : (2 : K) ≠ 0 := by norm_num
        have : Squarefree (Crv.g.map (Int.castRingHom K)) := curve_sqfree_of_charZero Crv K
        have : 0 < (Crv.g.map (Int.castRingHom K)).natDegree := by
          rw [Polynomial.natDegree_map_eq_of_injective Int.cast_injective]; exact Crv.deg_pos
        have : (E.twistCurve d₀).IsElliptic := isElliptic_twist_of_isElliptic E hd₀
        have : (E.twistCurve (d₀ * (lam : K) ^ 2)).IsElliptic :=
          isElliptic_twist_of_isElliptic E (mul_ne_zero hd₀ (pow_ne_zero 2 lam.ne_zero))
        have hx : ϕ.xDenK K ≠ 0 := by
          rw [OddMorphismData.xDenK, Polynomial.map_ne_zero_iff Int.cast_injective]; exact ϕ.xDen_ne_zero
        have hr : ϕ.rDenK K ≠ 0 := by
          rw [OddMorphismData.rDenK, Polynomial.map_ne_zero_iff Int.cast_injective]; exact ϕ.rDen_ne_zero
        have hnc : ∀ c : K, ϕ.xRat K ≠ RatFunc.C c := by
          have hcopK : IsCoprime (ϕ.xNumK K) (ϕ.xDenK K) := by
            rw [← ϕ.xNumK_map (algebraMap ℚ K), ← ϕ.xDenK_map (algebraMap ℚ K)]
            exact hp.coprime_rat.map (Polynomial.mapRingHom (algebraMap ℚ K))
          have hpos : 0 < max (ϕ.xNumK K).natDegree (ϕ.xDenK K).natDegree := by
            rw [← ϕ.xNumK_map (algebraMap ℚ K), ← ϕ.xDenK_map (algebraMap ℚ K),
              Polynomial.natDegree_map_eq_of_injective (algebraMap ℚ K).injective,
              Polynomial.natDegree_map_eq_of_injective (algebraMap ℚ K).injective]
            exact hp.max_natDegree_rat_pos
          exact finrank_ratFunc_div_ne_C_of_max_pos hx hcopK hpos
        twistScaleEllipticPoint E d₀ lam
            (evalPoint ϕ K ‹_› ‹_› ‹_› (mul_ne_zero hd₀ (pow_ne_zero 2 lam.ne_zero)) hx hr hnc pt) =
          evalPoint ϕ K ‹_› ‹_› ‹_› hd₀ hx hr hnc (pt.twistScale _ d₀ lam)) ∧
    (∀ (d : ZMod p) (hd : d ≠ 0)
        [Fact (Irreducible (twistCurvePoly (ZMod p) (Crv.g.map (Int.castRingHom (ZMod p))) d))]
        (Q : (E.twistCurve d).toAffine.Point),
        have : (E.toWeierstrassCurve (ZMod p)).IsElliptic := E.isElliptic_zmod hp.elliptic_good
        have : (E.twistCurve d).IsElliptic := isElliptic_twist_of_isElliptic E hd
        {pt : HyperellipticAffinePoint (Crv.g.map (Int.castRingHom (ZMod p))) d |
          evalPoint ϕ (ZMod p) hp.curve_good.two_ne_zero hp.curve_good.2.2.2
            (by change 0 < (Crv.polyK (ZMod p)).natDegree
                rw [hp.curve_good.natDegree_polyK_zmod]; exact Crv.deg_pos)
            hd hp.xDenK_ne_zero_zmod hp.rDenK_ne_zero_zmod hp.xRat_ne_C_zmod pt = Q}.ncard ≤
          oddMorphismDeg ϕ) := by
  refine ⟨?_, ?_, ?_⟩
  · intro d hd _ pt _ hEll
    exact @evalPoint_inv _ _ ϕ (ZMod p) _ _ _ _ _ hd _ hEll _ _ _ pt
  · intro K _ _ _ d₀ hd₀ lam _ _ pt h2 hg hdeg _ _ hx hr hnc
    exact evalPoint_twistScale ϕ K h2 hg hdeg hd₀ lam hx hr hnc pt
  · intro d hd _ Q _ hEll
    exact (@ncard_fibre_evalPoint_le _ _ ϕ (ZMod p) _ _ _ _ _ hd _ hEll _ _ _ Q).trans_eq
      (finrank_pullbackAlgHom_eq_oddMorphismDeg_zmod ϕ hp hd)

end PadicAndLemma31

end EvaluationAndLemma31

end NormalizedFractionsAndLemma31

end Kummer
