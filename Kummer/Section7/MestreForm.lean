/-
Copyright (c) 2026 Kummer Formalisation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Kummer.External
public import Kummer.Preliminaries.CurvesAndCovers
public import Kummer.Preliminaries.PadicElliptic
public import Kummer.Preliminaries.TwoDescentAndCM
public import Kummer.Section2.Twists
public import Kummer.Section3
public import Kummer.Section8.RubinSilverberg
public import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.RingTheory.Polynomial.GaussLemma
import Mathlib.FieldTheory.Separable
import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.FunctionField.Divisor.Class
import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.FunctionField.Finrank
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Neg
import TauCeti.FieldTheory.FunctionField.ConstantField
import TauCeti.FieldTheory.FunctionField.Divisor.Automorphism
import TauCeti.FieldTheory.RatFunc.Automorphism

/-!
# Section 7 (part 1): Mestre's construction (`Lemmas 7.2–7.4`, hypotheses `(H0)–(H3)`)

This file formalizes the explicit algebraic and geometric setup of Mestre's construction (§7.1,
Lemmas 7.2, 7.3, and 7.4 of `p_adic_Kummer_density_v2-2.pdf`) for any short Weierstrass elliptic
curve `E : y² = x³ + a x + b` with `a ≠ 0` and `b ≠ 0`:

1. **Lemma 7.2 (`(H0)`)**: `mestreG E` has degree `14`, leading coefficient `-E.a * E.b ^ 3 ≠ 0`,
   and is squarefree over any field `K` in which `mestreBadConst E := 2 * a * b * (4a³ + 27b²)`
   is nonzero (proved via an explicit `ℤ[X]` Bézout identity). This defines
   `mestreCurve E ha hb : HyperellipticCurveData` of genus `6`, with good reduction at all primes
   `p ∤ 2 a b (4a³ + 27b²)`. We also include the binary octic/degree-14 form `mestreBinaryForm`
   identities and derivative identities at roots of `h(t) = t² + 1`.
2. **Lemma 7.3 (`(H1)`)**: Explicit odd morphisms `mestreMorphism₁` and `mestreMorphism₂` from `C_g`
   to `E` of degree `4`, good reduction for `p ∤ 2 a b (4a³ + 27b²)`, the involutions
   `mestreSigmaPos : (t, w) ↦ (-t, w)`, `mestreSigmaNeg : (t, w) ↦ (-t, -w)`, and
   `mestreTau : (t, w) ↦ (t⁻¹, t⁻⁷ w)` (`ϕ₂ = ϕ₁ ∘ τ`), and the exact unramifiedness criterion
   `ϕ₁.IsUnramifiedAt pt ↔ 2 * pt.t ^ 2 + 1 ≠ 0` for `pt.w ≠ 0`.
3. **Lemma 7.4 (`(H2)` and `(H3)`)**: Over `k = AlgebraicClosure (ZMod p)` for `p ∤ 2ab(4a³+27b²)`,
   the map `v` is surjective (via `[2]`-surjectivity on `E(k)` and `mestreSigmaPos`/`mestreSigmaNeg`),
   and `ker u = ⊥` (via `σ`-splitting, reduction to `E[2]`, and the `nᵢ, mⱼ` squarefreeness and
   coprimality analysis), yielding `mestreHypothesesH0ToH2` with `c_ker = 1` (`HypothesisH3`).
-/

@[expose] public section

open Polynomial WeierstrassCurve WeierstrassCurve.Affine
open scoped Classical IntermediateField RatFunc

namespace Kummer

/-! ## Section 7.1 (Part 1): Mestre's polynomials and Lemma 7.2 `(H0)` -/

section MestrePolynomials

/-- The integer bad-prime modulus `2 a b (4 a³ + 27 b²)` for Mestre's construction on `E`.
For primes `p` not dividing `mestreBadConst E`, `p ≠ 2`, `p ∤ a`, `p ∤ b`, and `E` has good
reduction at `p`. -/
def mestreBadConst (E : EllipticModelℤ) : ℤ :=
  2 * E.a * E.b * (4 * E.a ^ 3 + 27 * E.b ^ 2)

lemma mestreBadConst_ne_zero (E : EllipticModelℤ) (ha : E.a ≠ 0) (hb : E.b ≠ 0) :
    mestreBadConst E ≠ 0 :=
  mul_ne_zero (mul_ne_zero (mul_ne_zero (by decide) ha) hb) E.discr_ne_zero

lemma mestreBadConst_rat_ne_zero (E : EllipticModelℤ) (ha : E.a ≠ 0) (hb : E.b ≠ 0) :
    (mestreBadConst E : ℚ) ≠ 0 :=
  Int.cast_ne_zero.mpr (mestreBadConst_ne_zero E ha hb)

section MestreBadConstField

variable {K : Type*} [Field K] (E : EllipticModelℤ)

lemma mestreBadConst_map_ne_zero_iff :
    (mestreBadConst E : K) ≠ 0 ↔
      (2 : K) ≠ 0 ∧ (E.a : K) ≠ 0 ∧ (E.b : K) ≠ 0 ∧
        (4 * (E.a : K) ^ 3 + 27 * (E.b : K) ^ 2) ≠ 0 := by
  dsimp only [mestreBadConst]
  push_cast
  simp [mul_eq_zero, or_assoc]

lemma mestre_isElliptic (hbad : (mestreBadConst E : K) ≠ 0) :
    (E.toWeierstrassCurve K).IsElliptic := by
  refine ⟨?_⟩
  obtain ⟨h2, _, _, hΔ⟩ := (mestreBadConst_map_ne_zero_iff E).mp hbad
  have h16 : (-16 : K) ≠ 0 := by
    rw [show (-16 : K) = -(2 * 2 * 2 * 2) by norm_num]
    simp [h2]
  have hdiscr : (E.toWeierstrassCurve K).Δ = -16 * (4 * (E.a : K) ^ 3 + 27 * (E.b : K) ^ 2) := by
    simp only [EllipticModelℤ.toWeierstrassCurve, WeierstrassCurve.Δ, WeierstrassCurve.b₂,
      WeierstrassCurve.b₄, WeierstrassCurve.b₆, WeierstrassCurve.b₈]
    ring
  rw [hdiscr]
  exact (mul_ne_zero h16 hΔ).isUnit

lemma mestre_twist_isElliptic (hbad : (mestreBadConst E : K) ≠ 0) {d : K} (hd : d ≠ 0) :
    (E.twistCurve d).IsElliptic :=
  @isElliptic_twist_of_isElliptic E K _ (mestre_isElliptic E hbad) d hd

end MestreBadConstField

private lemma zmod_int_ne_zero_of_not_dvd {p : ℕ} {a : ℤ} (hpa : ¬ ((p : ℤ) ∣ a)) :
    (a : ZMod p) ≠ 0 :=
  fun h => hpa ((ZMod.intCast_zmod_eq_zero_iff_dvd a p).mp h)

section MestreBadConstImplicitE

variable {E : EllipticModelℤ}

lemma elliptic_hasGoodReductionAt_of_not_dvd_mestreBadConst {p : ℕ}
    (hp : p.Prime) (hnd : ¬ ((p : ℤ) ∣ mestreBadConst E)) :
    2 < p ∧ E.HasGoodReductionAt p ∧ ¬ ((p : ℤ) ∣ E.a) ∧ ¬ ((p : ℤ) ∣ E.b) := by
  have hp_int : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  have hp2 : ¬ ((p : ℤ) ∣ 2) := fun h => hnd <| dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left h _) _) _
  have hpa : ¬ ((p : ℤ) ∣ E.a) := fun h => hnd <| dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right h _) _) _
  have hpb : ¬ ((p : ℤ) ∣ E.b) := fun h => hnd <| dvd_mul_of_dvd_left (dvd_mul_of_dvd_right h _) _
  have hpΔ : ¬ ((p : ℤ) ∣ 4 * E.a ^ 3 + 27 * E.b ^ 2) := fun h => hnd <| dvd_mul_of_dvd_right h _
  have hp_gt2 : 2 < p := by have h2 : p ≠ 2 := fun h => hp2 (by subst h; exact dvd_rfl); have := hp.two_le; omega
  have hp16 : ¬ ((p : ℤ) ∣ -16) := fun h => by
    rw [show (-16 : ℤ) = (-1) * 2 ^ 4 by norm_num] at h
    exact (hp_int.dvd_or_dvd h).elim (fun h1 => hp_int.not_dvd_one (by simpa using dvd_neg.mpr h1))
      (fun h2 => hp2 (hp_int.dvd_of_dvd_pow h2))
  exact ⟨hp_gt2, ⟨hp, fun h => (hp_int.dvd_or_dvd (by rwa [EllipticModelℤ.discr] at h)).elim hp16 hpΔ⟩, hpa, hpb⟩

lemma not_dvd_mestreBadConst_of_good {p : ℕ}
    (hp2 : 2 < p) (hE : E.HasGoodReductionAt p) (ha : ¬ ((p : ℤ) ∣ E.a))
    (hb : ¬ ((p : ℤ) ∣ E.b)) : ¬ ((p : ℤ) ∣ mestreBadConst E) := by
  have hp_int : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hE.1
  have hp2d : ¬ ((p : ℤ) ∣ 2) := fun h => by have := Int.le_of_dvd (by decide) h; omega
  have hpΔ : ¬ ((p : ℤ) ∣ 4 * E.a ^ 3 + 27 * E.b ^ 2) := fun h =>
    hE.2 (by rw [EllipticModelℤ.discr]; exact dvd_mul_of_dvd_right h (-16))
  intro h; dsimp only [mestreBadConst] at h
  rcases hp_int.dvd_or_dvd h with h1 | hΔ
  · rcases hp_int.dvd_or_dvd h1 with h2 | hb'
    · exact (hp_int.dvd_or_dvd h2).elim hp2d ha
    · exact hb hb'
  · exact hpΔ hΔ

lemma not_dvd_mestreBadConst_iff {p : ℕ} (hp : p.Prime) :
    ¬ ((p : ℤ) ∣ mestreBadConst E) ↔
      2 < p ∧ E.HasGoodReductionAt p ∧ ¬ ((p : ℤ) ∣ E.a) ∧ ¬ ((p : ℤ) ∣ E.b) :=
  ⟨elliptic_hasGoodReductionAt_of_not_dvd_mestreBadConst hp,
    fun ⟨hp2, hE, ha, hb⟩ => not_dvd_mestreBadConst_of_good hp2 hE ha hb⟩

lemma not_dvd_mestreBadConst_of_le (ha : E.a ≠ 0) (hb : E.b ≠ 0)
    {p : ℕ} (hp : (mestreBadConst E).natAbs + 1 ≤ p) :
    ¬ ((p : ℤ) ∣ mestreBadConst E) := fun hd => by
  have h1 := Int.natCast_dvd.mp hd
  have hle : (p : ℤ) ≤ (mestreBadConst E).natAbs := by
    exact_mod_cast Nat.le_of_dvd (Int.natAbs_pos.mpr (mestreBadConst_ne_zero E ha hb)) h1
  omega

lemma mestreBadConst_zmod_ne_zero_of_not_dvd {p : ℕ} [Fact p.Prime]
    (hnd : ¬ ((p : ℤ) ∣ mestreBadConst E)) : (mestreBadConst E : ZMod p) ≠ 0 :=
  zmod_int_ne_zero_of_not_dvd hnd

end MestreBadConstImplicitE

private lemma map_C_intCast (R : Type*) [Ring R] (n : ℤ) :
    (C n).map (Int.castRingHom R) = C (n : R) := by
  rw [Polynomial.map_C]; rfl

private lemma intCast_map_eq_self (p : Polynomial ℤ) : p.map (Int.castRingHom ℤ) = p := by
  rw [show Int.castRingHom ℤ = RingHom.id ℤ from RingHom.ext (fun _ => rfl), Polynomial.map_id]

/-- The inner degree-12 factor `Q(t) = b² N(t)³ + a³ t⁴ h(t)²` of Mestre's polynomial `g(t)`. -/
noncomputable def mestreQ (E : EllipticModelℤ) : Polynomial ℤ :=
  C (E.b ^ 2) * mestreN ^ 3 + C (E.a ^ 3) * X ^ 4 * mestreH ^ 2

/-- The degree-6 polynomial in `u = t²` whose composition with `X^2` equals `mestreQ E`. -/
noncomputable def mestreQu (E : EllipticModelℤ) : Polynomial ℤ :=
  C (E.b ^ 2) * (X ^ 2 + X + 1) ^ 3 + C (E.a ^ 3) * X ^ 2 * (X + 1) ^ 2

lemma mestreG_eq (E : EllipticModelℤ) :
    mestreG E = C (-E.a * E.b) * mestreH * mestreQ E := rfl

lemma mestreN_sub_X_sq_mul_mestreH : mestreN - X ^ 2 * mestreH = 1 := by
  dsimp only [mestreN, mestreH]; ring

lemma mestreN_eq_mestreH_sub : mestreN = mestreH ^ 2 - mestreH + 1 := by
  dsimp only [mestreN, mestreH]; ring

lemma mestreQu_comp_X_sq (E : EllipticModelℤ) :
    (mestreQu E).comp (X ^ 2) = mestreQ E := by
  dsimp only [mestreQu, mestreQ, mestreN, mestreH]
  simp only [Polynomial.add_comp, Polynomial.mul_comp, Polynomial.pow_comp,
    Polynomial.C_comp, Polynomial.X_comp, Polynomial.one_comp]
  ring

lemma mestreH_monic : mestreH.Monic := by
  dsimp only [mestreH]; exact monic_X_pow_add_C 1 (by decide : 2 ≠ 0)

lemma mestreH_natDegree : mestreH.natDegree = 2 := by
  dsimp only [mestreH]; compute_degree!

lemma mestreN_natDegree : mestreN.natDegree = 4 := by
  refine natDegree_eq_of_le_of_coeff_ne_zero (by dsimp only [mestreN]; compute_degree!) ?_
  dsimp only [mestreN]; rw [coeff_add, coeff_add, coeff_X_pow, coeff_X_pow, coeff_one]; norm_num

lemma mestreN_monic : mestreN.Monic := by
  rw [Monic, leadingCoeff, mestreN_natDegree]; dsimp only [mestreN]
  rw [coeff_add, coeff_add, coeff_X_pow, coeff_X_pow, coeff_one]; norm_num

section MestreHNMap

variable (R : Type*) [CommRing R] [Nontrivial R]

lemma mestreH_map_natDegree : (mestreH.map (Int.castRingHom R)).natDegree = 2 := by
  rw [mestreH_monic.natDegree_map (Int.castRingHom R), mestreH_natDegree]

lemma mestreH_map_ne_zero : mestreH.map (Int.castRingHom R) ≠ 0 := fun h0 => by
  have h := mestreH_map_natDegree R; rw [h0, natDegree_zero] at h; omega

lemma mestreN_map_natDegree : (mestreN.map (Int.castRingHom R)).natDegree = 4 := by
  rw [mestreN_monic.natDegree_map (Int.castRingHom R), mestreN_natDegree]

end MestreHNMap

section MestreQGMap

variable {R : Type*} [CommRing R] [IsDomain R] (E : EllipticModelℤ)

lemma mestreQ_map_natDegree_and_lc (hb : (E.b : R) ≠ 0) :
    (mestreQ E |>.map (Int.castRingHom R)).natDegree = 12 ∧
    (mestreQ E |>.map (Int.castRingHom R)).leadingCoeff = (E.b : R) ^ 2 := by
  have hb2 : (E.b : R) ^ 2 ≠ 0 := pow_ne_zero 2 hb
  have hmN3 : ((mestreN.map (Int.castRingHom R)) ^ 3).Monic := (mestreN_monic.map _).pow 3
  have hdeg1 : (C ((E.b : R) ^ 2) * (mestreN.map (Int.castRingHom R)) ^ 3).natDegree = 12 := by
    rw [natDegree_C_mul hb2, (mestreN_monic.map _).natDegree_pow, mestreN_map_natDegree R]
  have hdeg2 : (C ((E.a : R) ^ 3) * (X : Polynomial R) ^ 4 *
      (mestreH.map (Int.castRingHom R)) ^ 2).natDegree < 12 := by
    have hA : (C ((E.a : R) ^ 3) * (X : Polynomial R) ^ 4).natDegree ≤ 4 :=
      (natDegree_C_mul_le _ _).trans (by compute_degree!)
    have hB : ((mestreH.map (Int.castRingHom R)) ^ 2).natDegree ≤ 4 :=
      natDegree_pow_le.trans (by rw [mestreH_map_natDegree R])
    exact (natDegree_mul_le.trans (Nat.add_le_add hA hB)).trans_lt (by decide)
  have hmap : (mestreQ E).map (Int.castRingHom R) =
      C ((E.b : R) ^ 2) * (mestreN.map (Int.castRingHom R)) ^ 3 +
        C ((E.a : R) ^ 3) * (X : Polynomial R) ^ 4 * (mestreH.map (Int.castRingHom R)) ^ 2 := by
    dsimp only [mestreQ]
    simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, map_C_intCast,
      Polynomial.map_X, Int.cast_pow]
  rw [hmap, natDegree_add_eq_left_of_natDegree_lt (hdeg1 ▸ hdeg2), hdeg1,
    leadingCoeff_add_of_degree_lt' (Polynomial.degree_lt_degree (hdeg1 ▸ hdeg2))]
  exact ⟨rfl, by rw [leadingCoeff_mul, leadingCoeff_C, hmN3.leadingCoeff, mul_one]⟩

lemma mestreG_map_natDegree_and_lc (ha : (E.a : R) ≠ 0) (hb : (E.b : R) ≠ 0) :
    (mestreG E |>.map (Int.castRingHom R)).natDegree = 14 ∧
    (mestreG E |>.map (Int.castRingHom R)).leadingCoeff = -(E.a : R) * (E.b : R) ^ 3 := by
  have hab : (-(E.a : R) * (E.b : R)) ≠ 0 := mul_ne_zero (neg_ne_zero.mpr ha) hb
  obtain ⟨hdQ, hlcQ⟩ := mestreQ_map_natDegree_and_lc (R := R) E hb
  have hmH : (mestreH.map (Int.castRingHom R)).Monic := mestreH_monic.map _
  have hQ_ne : (mestreQ E).map (Int.castRingHom R) ≠ 0 := fun h0 => by
    rw [h0, leadingCoeff_zero] at hlcQ; exact pow_ne_zero 2 hb hlcQ.symm
  have hdegHQ : (mestreH.map (Int.castRingHom R) * (mestreQ E).map (Int.castRingHom R)).natDegree = 14 := by
    rw [natDegree_mul (mestreH_map_ne_zero R) hQ_ne, mestreH_map_natDegree R, hdQ]
  have hlcHQ : (mestreH.map (Int.castRingHom R) * (mestreQ E).map (Int.castRingHom R)).leadingCoeff =
      (E.b : R) ^ 2 := by rw [leadingCoeff_mul, hmH.leadingCoeff, one_mul, hlcQ]
  have hmap : (mestreG E).map (Int.castRingHom R) = C (-(E.a : R) * (E.b : R)) *
      (mestreH.map (Int.castRingHom R) * (mestreQ E).map (Int.castRingHom R)) := by
    rw [mestreG_eq]; simp only [Polynomial.map_mul, map_C_intCast, Int.cast_neg, Int.cast_mul, mul_assoc]
  rw [hmap, natDegree_C_mul hab, hdegHQ, leadingCoeff_mul, leadingCoeff_C, hlcHQ]
  exact ⟨rfl, by ring⟩

end MestreQGMap

lemma mestreG_natDegree (E : EllipticModelℤ) (ha : E.a ≠ 0) (hb : E.b ≠ 0) :
    (mestreG E).natDegree = 14 := by
  simpa [intCast_map_eq_self] using (mestreG_map_natDegree_and_lc (R := ℤ) E ha hb).1

lemma mestreG_leadingCoeff (E : EllipticModelℤ) (ha : E.a ≠ 0) (hb : E.b ≠ 0) :
    (mestreG E).leadingCoeff = -E.a * E.b ^ 3 := by
  simpa [intCast_map_eq_self] using (mestreG_map_natDegree_and_lc (R := ℤ) E ha hb).2

lemma mestreQ_eq_C_b_sq_add_mestreH_mul (E : EllipticModelℤ) :
    ∃ S : Polynomial ℤ, mestreQ E = C (E.b ^ 2) + mestreH * S := by
  refine ⟨C (E.b ^ 2) * (X ^ 6 * mestreH ^ 2 + 3 * X ^ 4 * mestreH + 3 * X ^ 2) +
    C (E.a ^ 3) * X ^ 4 * mestreH, ?_⟩
  have hN : mestreN = X ^ 2 * mestreH + 1 := by
    linear_combination mestreN_sub_X_sq_mul_mestreH
  dsimp only [mestreQ]
  rw [hN]
  ring

section MestreHEvalZero

variable {R : Type*} [CommRing R]

lemma mestreQ_map_eval_of_mestreH_eval_eq_zero (E : EllipticModelℤ)
    {r : R} (hr : (mestreH.map (Int.castRingHom R)).eval r = 0) :
    ((mestreQ E).map (Int.castRingHom R)).eval r = (E.b : R) ^ 2 := by
  obtain ⟨S, hS⟩ := mestreQ_eq_C_b_sq_add_mestreH_mul E
  simpa [hr] using congrArg (fun p : Polynomial ℤ => (p.map (Int.castRingHom R)).eval r) hS

lemma mestreN_map_eval_of_mestreH_eval_eq_zero {r : R}
    (hr : (mestreH.map (Int.castRingHom R)).eval r = 0) :
    (mestreN.map (Int.castRingHom R)).eval r = 1 := by
  have hN : mestreN = X ^ 2 * mestreH + 1 := by
    linear_combination mestreN_sub_X_sq_mul_mestreH
  simpa [hr] using congrArg (fun p : Polynomial ℤ => (p.map (Int.castRingHom R)).eval r) hN

lemma mestreG_map_eval_eq_zero_of_mestreH_eval_eq_zero (E : EllipticModelℤ)
    {r : R} (hr : (mestreH.map (Int.castRingHom R)).eval r = 0) :
    ((mestreG E).map (Int.castRingHom R)).eval r = 0 := by
  rw [mestreG_eq]
  simp [hr]

lemma mestreG_derivative_eval_of_mestreH_eval_eq_zero (E : EllipticModelℤ)
    {r : R} (hr : (mestreH.map (Int.castRingHom R)).eval r = 0) :
    ((mestreG E).derivative.map (Int.castRingHom R)).eval r = -2 * (E.a : R) * (E.b : R) ^ 3 * r := by
  have hderiv : (mestreG E).derivative =
      C (-E.a * E.b) * (mestreH.derivative * mestreQ E + mestreH * (mestreQ E).derivative) := by
    rw [mestreG_eq, derivative_mul, derivative_C_mul]; ring
  have hH' : mestreH.derivative = 2 * X := by dsimp only [mestreH]; simp
  have hm := congrArg (fun p : Polynomial ℤ => (p.map (Int.castRingHom R)).eval r) hderiv
  rw [hH'] at hm
  simp only [Polynomial.map_mul, Polynomial.map_add, map_C_intCast, Polynomial.map_X,
    Polynomial.map_ofNat, eval_mul, eval_add, eval_C, eval_X, eval_ofNat,
    Int.cast_neg, Int.cast_mul] at hm
  rw [hr, zero_mul, add_zero, mestreQ_map_eval_of_mestreH_eval_eq_zero E hr] at hm
  rw [hm]
  ring

end MestreHEvalZero

/-- Explicit `ℤ[X]` Bézout identity for `mestreQu E` and `(mestreQu E).derivative`. -/
lemma mestreQu_deriv_bezout (E : EllipticModelℤ) :
    ∃ Uu T : Polynomial ℤ,
      Uu * mestreQu E + (X * T) * (mestreQu E).derivative =
        C (E.a ^ 3 * E.b ^ 2 * (4 * E.a ^ 3 + 27 * E.b ^ 2)) := by
  refine ⟨C (27 * E.a ^ 3 * E.b ^ 2 + 4 * E.a ^ 6) +
      C (-24 * E.b ^ 4 - 120 * E.a ^ 3 * E.b ^ 2 - 6 * E.a ^ 6) * X +
      C (-21 * E.b ^ 4 - 151 * E.a ^ 3 * E.b ^ 2 - 50 * E.a ^ 6) * X ^ 2 +
      C (72 * E.b ^ 4 - 172 * E.a ^ 3 * E.b ^ 2 - 44 * E.a ^ 6) * X ^ 3 +
      C (69 * E.b ^ 4 - 141 * E.a ^ 3 * E.b ^ 2) * X ^ 4 +
      C (66 * E.b ^ 4 - 66 * E.a ^ 3 * E.b ^ 2) * X ^ 5,
    C (8 * E.b ^ 4 + 13 * E.a ^ 3 * E.b ^ 2 - 2 * E.a ^ 6) +
      C (-E.b ^ 4 + 59 * E.a ^ 3 * E.b ^ 2 + 5 * E.a ^ 6) * X +
      C (-7 * E.b ^ 4 + 51 * E.a ^ 3 * E.b ^ 2 + 18 * E.a ^ 6) * X ^ 2 +
      C (-26 * E.b ^ 4 + 45 * E.a ^ 3 * E.b ^ 2 + 11 * E.a ^ 6) * X ^ 3 +
      C (-17 * E.b ^ 4 + 29 * E.a ^ 3 * E.b ^ 2) * X ^ 4 +
      C (-11 * E.b ^ 4 + 11 * E.a ^ 3 * E.b ^ 2) * X ^ 5, ?_⟩
  have hd : (mestreQu E).derivative =
      C (E.b ^ 2) * (3 * (X ^ 2 + X + 1) ^ 2 * (2 * X + 1)) +
        C (E.a ^ 3) * (2 * X * (X + 1) ^ 2 + X ^ 2 * (2 * (X + 1))) := by
    dsimp only [mestreQu]
    rw [derivative_add, derivative_C_mul, derivative_pow, derivative_mul, derivative_C_mul,
      derivative_pow, derivative_pow]
    simp only [derivative_add, derivative_X_pow, derivative_X, derivative_one, Nat.cast_ofNat,
      mul_one, Polynomial.C_ofNat]; ring
  rw [hd]; dsimp only [mestreQu]
  simp only [Polynomial.C_add, Polynomial.C_sub, Polynomial.C_mul, Polynomial.C_neg,
    Polynomial.C_pow, Polynomial.C_ofNat]; ring

/-- Explicit `ℤ[X]` Bézout identity for `mestreQ E` and `(mestreQ E).derivative`. -/
lemma mestreQ_deriv_bezout (E : EllipticModelℤ) :
    ∃ U V : Polynomial ℤ,
      U * mestreQ E + V * (mestreQ E).derivative =
        C (2 * E.a ^ 3 * E.b ^ 2 * (4 * E.a ^ 3 + 27 * E.b ^ 2)) := by
  obtain ⟨Uu, T, hbez⟩ := mestreQu_deriv_bezout E
  refine ⟨2 * Uu.comp (X ^ 2), X * T.comp (X ^ 2), ?_⟩
  have hcomp := congrArg (fun p : Polynomial ℤ => p.comp (X ^ 2)) hbez
  simp only [Polynomial.add_comp, Polynomial.mul_comp, Polynomial.X_comp, Polynomial.C_comp] at hcomp
  rw [mestreQu_comp_X_sq] at hcomp
  have hd : (mestreQ E).derivative = (mestreQu E).derivative.comp (X ^ 2) * (2 * X) := by
    rw [← mestreQu_comp_X_sq E, derivative_comp, derivative_X_pow]
    simp only [Nat.cast_ofNat, Polynomial.C_ofNat]; ring
  rw [hd, show (2 * Uu.comp (X ^ 2)) * mestreQ E +
        (X * T.comp (X ^ 2)) * ((mestreQu E).derivative.comp (X ^ 2) * (2 * X)) =
      2 * (Uu.comp (X ^ 2) * mestreQ E +
        (X ^ 2 * T.comp (X ^ 2)) * (mestreQu E).derivative.comp (X ^ 2)) by ring, hcomp,
    show (2 : Polynomial ℤ) = C 2 by simp, ← Polynomial.C_mul]
  congr 1; ring

section MestreGField

variable {K : Type*} [Field K] (E : EllipticModelℤ) (hbad : (mestreBadConst E : K) ≠ 0)
include hbad

/-- Over any field `K` in which `mestreBadConst E = 2 a b (4 a³ + 27 b²)` is nonzero,
`mestreG E` is separable. -/
theorem separable_mestreG_map :
    ((mestreG E).map (Int.castRingHom K)).Separable := by
  obtain ⟨h2, ha, hb, hΔ⟩ := (mestreBadConst_map_ne_zero_iff E).mp hbad
  have hH_sep : (mestreH.map (Int.castRingHom K)).Separable := by
    rw [Polynomial.separable_def, show mestreH.map (Int.castRingHom K) = X ^ 2 + 1 by simp [mestreH]]
    refine ⟨1, C (-(2 : K)⁻¹) * X, ?_⟩
    simp only [derivative_add, derivative_X_pow, derivative_one, add_zero, Nat.cast_ofNat,
      one_mul, Nat.add_one_sub_one, pow_one]
    calc (X ^ 2 + 1 : K[X]) + C (-(2 : K)⁻¹) * X * (2 * X)
        = X ^ 2 + 1 - (C ((2 : K)⁻¹) * C (2 : K)) * X ^ 2 := by
          rw [← map_ofNat C 2, C_neg]; ring
      _ = 1 := by rw [← C_mul, inv_mul_cancel₀ h2, map_one, one_mul]; ring
  have hQ_sep : ((mestreQ E).map (Int.castRingHom K)).Separable := by
    rw [Polynomial.separable_def]
    obtain ⟨U, V, hbez⟩ := mestreQ_deriv_bezout E
    let c : K := (2 * E.a ^ 3 * E.b ^ 2 * (4 * E.a ^ 3 + 27 * E.b ^ 2) : ℤ)
    have hc : c ≠ 0 := by dsimp only [c]; push_cast; exact mul_ne_zero (mul_ne_zero (mul_ne_zero h2 (pow_ne_zero 3 ha)) (pow_ne_zero 2 hb)) hΔ
    have hm := congrArg (Polynomial.map (Int.castRingHom K)) hbez
    simp only [Polynomial.map_add, Polynomial.map_mul, map_C_intCast, ← Polynomial.derivative_map] at hm
    refine ⟨C c⁻¹ * U.map (Int.castRingHom K), C c⁻¹ * V.map (Int.castRingHom K), ?_⟩
    rw [mul_assoc, mul_assoc, ← mul_add, hm, ← C_mul, inv_mul_cancel₀ hc, map_one]
  have hcop_HQ : IsCoprime (mestreH.map (Int.castRingHom K)) ((mestreQ E).map (Int.castRingHom K)) := by
    obtain ⟨S, hS⟩ := mestreQ_eq_C_b_sq_add_mestreH_mul E
    have hm := congrArg (Polynomial.map (Int.castRingHom K)) hS
    simp only [Polynomial.map_add, Polynomial.map_mul, map_C_intCast, Int.cast_pow] at hm
    refine ⟨-C ((E.b : K) ^ 2)⁻¹ * S.map (Int.castRingHom K), C ((E.b : K) ^ 2)⁻¹, ?_⟩
    rw [hm, show (-C ((E.b : K) ^ 2)⁻¹ * S.map (Int.castRingHom K)) * mestreH.map (Int.castRingHom K) +
        C ((E.b : K) ^ 2)⁻¹ * (C ((E.b : K) ^ 2) + mestreH.map (Int.castRingHom K) *
          S.map (Int.castRingHom K)) = C ((E.b : K) ^ 2)⁻¹ * C ((E.b : K) ^ 2) by ring,
      ← C_mul, inv_mul_cancel₀ (pow_ne_zero 2 hb), map_one]
  have hG_map : (mestreG E).map (Int.castRingHom K) = C (-(E.a : K) * (E.b : K)) *
      (mestreH.map (Int.castRingHom K) * (mestreQ E).map (Int.castRingHom K)) := by
    rw [mestreG_eq]; simp only [Polynomial.map_mul, map_C_intCast, Int.cast_neg, Int.cast_mul, mul_assoc]
  rw [hG_map]
  exact (hH_sep.mul hQ_sep hcop_HQ).unit_mul
    (Polynomial.isUnit_C.mpr (mul_ne_zero (neg_ne_zero.mpr ha) hb).isUnit)

/-- **Lemma 7.2 (squarefreeness)**: Over any field `K` in which `mestreBadConst E` is nonzero,
`mestreG E` is squarefree. -/
theorem squarefree_mestreG_map :
    Squarefree ((mestreG E).map (Int.castRingHom K)) :=
  (separable_mestreG_map E hbad).squarefree

end MestreGField

section MestreCurveDefs

variable (E : EllipticModelℤ) (ha : E.a ≠ 0) (hb : E.b ≠ 0)

/-- **Lemma 7.2 (`(H0)`)**: Mestre's genus-6 hyperelliptic curve `C_g : w² = g(t)` associated to
`E : y² = x³ + a x + b` with `a ≠ 0` and `b ≠ 0`. -/
noncomputable def mestreCurve :
    HyperellipticCurveData where
  g := mestreG E
  genus := 6
  genus_ge_two := by decide
  sqfree_rat := squarefree_mestreG_map E (mestreBadConst_rat_ne_zero E ha hb)
  deg_range := Or.inr (by rw [mestreG_natDegree E ha hb])

@[simp]
lemma mestreCurve_g :
    (mestreCurve E ha hb).g = mestreG E := rfl

@[simp]
lemma mestreCurve_genus :
    (mestreCurve E ha hb).genus = 6 := rfl

/-- Mestre's curve has good reduction at every prime `p ∤ 2 a b (4 a³ + 27 b²)`. -/
theorem mestreCurve_hasGoodReductionAt
    {p : ℕ} (hp : p.Prime) (hnd : ¬ ((p : ℤ) ∣ mestreBadConst E)) :
    (mestreCurve E ha hb).HasGoodReductionAt p := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨hp2, _, hpa, hpb⟩ := elliptic_hasGoodReductionAt_of_not_dvd_mestreBadConst hp hnd
  refine ⟨hp, hp2, ?_, squarefree_mestreG_map E (mestreBadConst_zmod_ne_zero_of_not_dvd hnd)⟩
  rw [mestreCurve_g, mestreG_leadingCoeff E ha hb]
  have hp_int : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  intro hd
  exact (hp_int.dvd_or_dvd hd).elim (fun h => hpa (dvd_neg.mp h))
    (fun h => hpb (hp_int.dvd_of_dvd_pow h))

end MestreCurveDefs

lemma mestreBinaryForm_eq_eval_div (E : EllipticModelℤ) (u : ℤ) {v : ℤ} (hv : v ≠ 0) :
    (mestreBinaryForm E u v : ℚ) =
      (v : ℚ) ^ 14 * ((mestreG E).map (Int.castRingHom ℚ)).eval ((u : ℚ) / (v : ℚ)) := by
  have hvq : (v : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hv
  dsimp only [mestreBinaryForm, mestreG, mestreH, mestreN]
  simp only [Polynomial.map_mul, Polynomial.map_add, Polynomial.map_pow, map_C_intCast,
    Polynomial.map_X, Polynomial.map_one, eval_mul, eval_add, eval_pow, eval_C, eval_X, eval_one,
    Int.cast_mul, Int.cast_neg, Int.cast_add, Int.cast_pow]
  field_simp [hvq]

end MestrePolynomials

/-! ## Section 7.1 (Part 2): Mestre's two morphisms `ϕ₁, ϕ₂`, involutions, and Lemma 7.3 `(H1)` -/

section MestreMorphisms

/-- Numerator of `x₁(t) = -b N(t) / (a t² h(t))`. -/
noncomputable def mestreXNum₁ (E : EllipticModelℤ) : Polynomial ℤ := -C E.b * mestreN

/-- Denominator of `x₁(t) = -b N(t) / (a t² h(t))`. -/
noncomputable def mestreXDen₁ (E : EllipticModelℤ) : Polynomial ℤ := C E.a * X ^ 2 * mestreH

/-- Numerator of `r₁(t) = 1 / (a² t³ h(t)²)`. -/
noncomputable def mestreRNum₁ : Polynomial ℤ := 1

/-- Denominator of `r₁(t) = 1 / (a² t³ h(t)²)`. -/
noncomputable def mestreRDen₁ (E : EllipticModelℤ) : Polynomial ℤ := C (E.a ^ 2) * X ^ 3 * mestreH ^ 2

/-- Numerator of `x₂(t) = -b N(t) / (a h(t))`. -/
noncomputable def mestreXNum₂ (E : EllipticModelℤ) : Polynomial ℤ := -C E.b * mestreN

/-- Denominator of `x₂(t) = -b N(t) / (a h(t))`. -/
noncomputable def mestreXDen₂ (E : EllipticModelℤ) : Polynomial ℤ := C E.a * mestreH

/-- Numerator of `r₂(t) = 1 / (a² h(t)²)`. -/
noncomputable def mestreRNum₂ : Polynomial ℤ := 1

/-- Denominator of `r₂(t) = 1 / (a² h(t)²)`. -/
noncomputable def mestreRDen₂ (E : EllipticModelℤ) : Polynomial ℤ := C (E.a ^ 2) * mestreH ^ 2

section MestreRatDegLc

variable {R : Type*} [CommRing R] [IsDomain R] (E : EllipticModelℤ)

lemma mestreXNum_map_natDegree_and_lc (hb : (E.b : R) ≠ 0) :
    ((mestreXNum₁ E).map (Int.castRingHom R)).natDegree = 4 ∧
    ((mestreXNum₁ E).map (Int.castRingHom R)).leadingCoeff = -(E.b : R) := by
  have hmap : (mestreXNum₁ E).map (Int.castRingHom R) = C (-(E.b : R)) * mestreN.map (Int.castRingHom R) := by
    dsimp only [mestreXNum₁]; simp only [Polynomial.map_neg, Polynomial.map_mul, map_C_intCast, Polynomial.C_neg, neg_mul]
  rw [hmap, natDegree_C_mul (neg_ne_zero.mpr hb), mestreN_map_natDegree R,
    leadingCoeff_mul, leadingCoeff_C, (mestreN_monic.map (Int.castRingHom R)).leadingCoeff, mul_one]; exact ⟨rfl, rfl⟩

lemma mestreXDen₁_map_natDegree_and_lc (ha : (E.a : R) ≠ 0) :
    ((mestreXDen₁ E).map (Int.castRingHom R)).natDegree = 4 ∧
    ((mestreXDen₁ E).map (Int.castRingHom R)).leadingCoeff = (E.a : R) := by
  have hm : ((X : Polynomial R) ^ 2 * mestreH.map (Int.castRingHom R)).Monic := (monic_X_pow 2).mul (mestreH_monic.map _)
  have hdeg : ((X : Polynomial R) ^ 2 * mestreH.map (Int.castRingHom R)).natDegree = 4 := by
    rw [natDegree_mul (pow_ne_zero 2 X_ne_zero) (mestreH_map_ne_zero R), natDegree_X_pow, mestreH_map_natDegree R]
  have hmap : (mestreXDen₁ E).map (Int.castRingHom R) = C (E.a : R) * ((X : Polynomial R) ^ 2 * mestreH.map (Int.castRingHom R)) := by
    dsimp only [mestreXDen₁]; simp only [Polynomial.map_mul, map_C_intCast, Polynomial.map_pow, Polynomial.map_X, mul_assoc]
  rw [hmap, natDegree_C_mul ha, hdeg, leadingCoeff_mul, leadingCoeff_C, hm.leadingCoeff, mul_one]; exact ⟨rfl, rfl⟩

lemma mestreXDen₂_map_natDegree_and_lc (ha : (E.a : R) ≠ 0) :
    ((mestreXDen₂ E).map (Int.castRingHom R)).natDegree = 2 ∧
    ((mestreXDen₂ E).map (Int.castRingHom R)).leadingCoeff = (E.a : R) := by
  have hm : (mestreH.map (Int.castRingHom R)).Monic := mestreH_monic.map _
  have hmap : (mestreXDen₂ E).map (Int.castRingHom R) = C (E.a : R) * mestreH.map (Int.castRingHom R) := by
    dsimp only [mestreXDen₂]; simp only [Polynomial.map_mul, map_C_intCast]
  rw [hmap, natDegree_C_mul ha, mestreH_map_natDegree R, leadingCoeff_mul, leadingCoeff_C, hm.leadingCoeff, mul_one]; exact ⟨rfl, rfl⟩

lemma mestreRDen₁_map_lc (_ha : (E.a : R) ≠ 0) :
    ((mestreRDen₁ E).map (Int.castRingHom R)).leadingCoeff = (E.a : R) ^ 2 := by
  have hm : ((X : Polynomial R) ^ 3 * (mestreH.map (Int.castRingHom R)) ^ 2).Monic := (monic_X_pow 3).mul ((mestreH_monic.map _).pow 2)
  have hmap : (mestreRDen₁ E).map (Int.castRingHom R) = C ((E.a : R) ^ 2) * ((X : Polynomial R) ^ 3 * (mestreH.map (Int.castRingHom R)) ^ 2) := by
    dsimp only [mestreRDen₁]; simp only [Polynomial.map_mul, map_C_intCast, Polynomial.map_pow, Polynomial.map_X, Int.cast_pow, mul_assoc]
  rw [hmap, leadingCoeff_mul, leadingCoeff_C, hm.leadingCoeff, mul_one]

lemma mestreRDen₂_map_lc (_ha : (E.a : R) ≠ 0) :
    ((mestreRDen₂ E).map (Int.castRingHom R)).leadingCoeff = (E.a : R) ^ 2 := by
  have hm : ((mestreH.map (Int.castRingHom R)) ^ 2).Monic := (mestreH_monic.map _).pow 2
  have hmap : (mestreRDen₂ E).map (Int.castRingHom R) = C ((E.a : R) ^ 2) * (mestreH.map (Int.castRingHom R)) ^ 2 := by
    dsimp only [mestreRDen₂]; simp only [Polynomial.map_mul, map_C_intCast, Polynomial.map_pow, Int.cast_pow]
  rw [hmap, leadingCoeff_mul, leadingCoeff_C, hm.leadingCoeff, mul_one]

end MestreRatDegLc

section MestreCoprime

variable {K : Type*} [Field K] (E : EllipticModelℤ) (ha : (E.a : K) ≠ 0) (hb : (E.b : K) ≠ 0)
include ha hb

lemma mestre_isCoprime_one :
    IsCoprime ((mestreXNum₁ E).map (Int.castRingHom K)) ((mestreXDen₁ E).map (Int.castRingHom K)) := by
  refine ⟨C (-(E.b : K)⁻¹), C (-(E.a : K)⁻¹), ?_⟩
  have hid := congrArg (Polynomial.map (Int.castRingHom K)) mestreN_sub_X_sq_mul_mestreH
  simp only [Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_one] at hid
  dsimp only [mestreXNum₁, mestreXDen₁]
  simp only [Polynomial.map_mul, Polynomial.map_neg, map_C_intCast, Polynomial.map_pow, Polynomial.map_X]
  calc C (-(E.b : K)⁻¹) * (-(C (E.b : K)) * mestreN.map (Int.castRingHom K)) +
        C (-(E.a : K)⁻¹) * (C (E.a : K) * X ^ 2 * mestreH.map (Int.castRingHom K))
      = (C ((E.b : K)⁻¹) * C (E.b : K)) * mestreN.map (Int.castRingHom K) -
          (C ((E.a : K)⁻¹) * C (E.a : K)) * (X ^ 2 * mestreH.map (Int.castRingHom K)) := by simp only [map_neg]; ring
    _ = 1 := by rw [← C_mul, inv_mul_cancel₀ hb, ← C_mul, inv_mul_cancel₀ ha, map_one, one_mul, one_mul, hid]

lemma mestre_isCoprime_two :
    IsCoprime ((mestreXNum₂ E).map (Int.castRingHom K)) ((mestreXDen₂ E).map (Int.castRingHom K)) := by
  refine ⟨C (-(E.b : K)⁻¹), C (-(E.a : K)⁻¹) * (mestreH.map (Int.castRingHom K) - 1), ?_⟩
  have hid := congrArg (Polynomial.map (Int.castRingHom K)) mestreN_eq_mestreH_sub
  simp only [Polynomial.map_add, Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_one] at hid
  dsimp only [mestreXNum₂, mestreXDen₂]; simp only [Polynomial.map_mul, Polynomial.map_neg, map_C_intCast]
  calc C (-(E.b : K)⁻¹) * (-(C (E.b : K)) * mestreN.map (Int.castRingHom K)) +
        C (-(E.a : K)⁻¹) * (mestreH.map (Int.castRingHom K) - 1) * (C (E.a : K) * mestreH.map (Int.castRingHom K))
      = (C ((E.b : K)⁻¹) * C (E.b : K)) * mestreN.map (Int.castRingHom K) -
          (C ((E.a : K)⁻¹) * C (E.a : K)) * ((mestreH.map (Int.castRingHom K)) ^ 2 - mestreH.map (Int.castRingHom K)) := by simp only [map_neg]; ring
    _ = 1 := by rw [← C_mul, inv_mul_cancel₀ hb, ← C_mul, inv_mul_cancel₀ ha, map_one, one_mul, one_mul, hid]; ring

end MestreCoprime

private lemma mestre_x_nonconst_of_isCoprime {K : Type*} [Field K] {num den : K[X]}
    (hden_ne : den ≠ 0) (hcop : IsCoprime num den) (hdeg : 1 ≤ den.natDegree) :
    ∀ c : K, algebraMap K[X] (RatFunc K) num / algebraMap K[X] (RatFunc K) den ≠ RatFunc.C c := by
  intro c hc
  rw [← RatFunc.algebraMap_C c, div_eq_iff (RatFunc.algebraMap_ne_zero hden_ne)] at hc
  have hc' : num = C c * den := RatFunc.algebraMap_injective K (by simpa only [map_mul] using hc)
  have hunit : IsUnit den := by
    rcases hcop with ⟨u, v, huv⟩
    exact isUnit_iff_dvd_one.mpr ⟨u * C c + v, by rw [← huv, hc']; ring⟩
  have hdeg0 := natDegree_eq_zero_of_isUnit hunit
  omega

private lemma int_poly_ne_zero_of_map_lc {p : Polynomial ℤ} {c : ℤ} (hc : c ≠ 0)
    (hlc : (p.map (Int.castRingHom ℤ)).leadingCoeff = c) : p ≠ 0 := fun h0 => by
  rw [intCast_map_eq_self, h0, leadingCoeff_zero] at hlc
  exact hc hlc.symm

private lemma poly_map_ne_zero_of_map_lc {K : Type*} [Field K] {p : Polynomial ℤ} {c : K}
    (hc : c ≠ 0) (hlc : (p.map (Int.castRingHom K)).leadingCoeff = c) :
    p.map (Int.castRingHom K) ≠ 0 := fun h0 => by
  rw [h0, leadingCoeff_zero] at hlc
  exact hc hlc.symm

private lemma mestre_mor_eq_rat (E : EllipticModelℤ) {xNum xDen rNum rDen g : Polynomial ℤ}
    (hx0 : xDen ≠ 0) (hr0 : rDen ≠ 0)
    (hmor : (xNum ^ 3 + C E.a * xNum * xDen ^ 2 + C E.b * xDen ^ 3) * rDen ^ 2 =
      g * rNum ^ 2 * xDen ^ 3) :
    let q : Polynomial ℤ → RatFunc ℚ :=
      fun p => algebraMap ℚ[X] (RatFunc ℚ) (p.map (Int.castRingHom ℚ))
    (q xNum / q xDen) ^ 3 + RatFunc.C (E.a : ℚ) * (q xNum / q xDen) + RatFunc.C (E.b : ℚ) =
      q g * (q rNum / q rDen) ^ 2 := by
  intro q
  have hx_alg : q xDen ≠ 0 :=
    RatFunc.algebraMap_ne_zero ((Polynomial.map_ne_zero_iff Int.cast_injective).mpr hx0)
  have hr_alg : q rDen ≠ 0 :=
    RatFunc.algebraMap_ne_zero ((Polynomial.map_ne_zero_iff Int.cast_injective).mpr hr0)
  have hid := congrArg q hmor
  simp only [q, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, map_C_intCast,
    map_add, map_mul, map_pow, RatFunc.algebraMap_C] at hid
  field_simp [hx_alg, hr_alg]
  linear_combination hid

section MestreMorphismDefs

variable (E : EllipticModelℤ) (ha : E.a ≠ 0) (hb : E.b ≠ 0)

/-- **Lemma 7.3 (`ϕ₁`)**: The first explicit odd morphism `C_g → E` of degree `4`. -/
noncomputable def mestreMorphism₁ : OddMorphismData E (mestreCurve E ha hb).g where
  xNum := mestreXNum₁ E; xDen := mestreXDen₁ E; rNum := mestreRNum₁; rDen := mestreRDen₁ E
  xDen_ne_zero := (by apply int_poly_ne_zero_of_map_lc ha (mestreXDen₁_map_natDegree_and_lc (R := ℤ) E ha).2)
  rDen_ne_zero := (by apply int_poly_ne_zero_of_map_lc (pow_ne_zero 2 ha) (mestreRDen₁_map_lc (R := ℤ) E ha))
  x_nonconst := (by
    apply mestre_x_nonconst_of_isCoprime
      ((Polynomial.map_ne_zero_iff Int.cast_injective).mpr (int_poly_ne_zero_of_map_lc ha (mestreXDen₁_map_natDegree_and_lc (R := ℤ) E ha).2))
      (mestre_isCoprime_one E (Int.cast_ne_zero.mpr ha) (Int.cast_ne_zero.mpr hb))
      (by rw [(mestreXDen₁_map_natDegree_and_lc (R := ℚ) E (Int.cast_ne_zero.mpr ha)).1]; decide))
  mor_eq := (by
    rw [mestreCurve_g]; refine mestre_mor_eq_rat E (int_poly_ne_zero_of_map_lc ha (mestreXDen₁_map_natDegree_and_lc (R := ℤ) E ha).2)
      (int_poly_ne_zero_of_map_lc (pow_ne_zero 2 ha) (mestreRDen₁_map_lc (R := ℤ) E ha)) ?_
    dsimp only [mestreXNum₁, mestreXDen₁, mestreRNum₁, mestreRDen₁, mestreG, mestreH, mestreN]
    simp only [Polynomial.C_mul, Polynomial.C_neg, Polynomial.C_pow]; ring)

/-- **Lemma 7.3 (`ϕ₂`)**: The second explicit odd morphism `C_g → E` of degree `4`. -/
noncomputable def mestreMorphism₂ : OddMorphismData E (mestreCurve E ha hb).g where
  xNum := mestreXNum₂ E; xDen := mestreXDen₂ E; rNum := mestreRNum₂; rDen := mestreRDen₂ E
  xDen_ne_zero := (by apply int_poly_ne_zero_of_map_lc ha (mestreXDen₂_map_natDegree_and_lc (R := ℤ) E ha).2)
  rDen_ne_zero := (by apply int_poly_ne_zero_of_map_lc (pow_ne_zero 2 ha) (mestreRDen₂_map_lc (R := ℤ) E ha))
  x_nonconst := (by
    apply mestre_x_nonconst_of_isCoprime
      ((Polynomial.map_ne_zero_iff Int.cast_injective).mpr (int_poly_ne_zero_of_map_lc ha (mestreXDen₂_map_natDegree_and_lc (R := ℤ) E ha).2))
      (mestre_isCoprime_two E (Int.cast_ne_zero.mpr ha) (Int.cast_ne_zero.mpr hb))
      (by rw [(mestreXDen₂_map_natDegree_and_lc (R := ℚ) E (Int.cast_ne_zero.mpr ha)).1]; decide))
  mor_eq := (by
    rw [mestreCurve_g]; refine mestre_mor_eq_rat E (int_poly_ne_zero_of_map_lc ha (mestreXDen₂_map_natDegree_and_lc (R := ℤ) E ha).2)
      (int_poly_ne_zero_of_map_lc (pow_ne_zero 2 ha) (mestreRDen₂_map_lc (R := ℤ) E ha)) ?_
    dsimp only [mestreXNum₂, mestreXDen₂, mestreRNum₂, mestreRDen₂, mestreG, mestreH, mestreN]
    simp only [Polynomial.C_mul, Polynomial.C_neg, Polynomial.C_pow]; ring)

/-- Leading coeff of `P` is not divisible by `p` when its `ℤ`-map lc equals `a`. -/
private lemma mestre_xDen_lc_not_dvd {P : Polynomial ℤ} {p : ℕ} {a : ℤ}
    (hlc : (P.map (Int.castRingHom ℤ)).leadingCoeff = a) (hpa : ¬ ((p : ℤ) ∣ a)) :
    ¬ ((p : ℤ) ∣ P.leadingCoeff) := by
  rw [intCast_map_eq_self] at hlc
  rwa [hlc]

/-- Leading coeff of `P` is not divisible by `p` when its `ℤ`-map lc equals `a ^ 2`. -/
private lemma mestre_rDen_lc_not_dvd {P : Polynomial ℤ} {p : ℕ} {a : ℤ}
    (hp : p.Prime) (hlc : (P.map (Int.castRingHom ℤ)).leadingCoeff = a ^ 2)
    (hpa : ¬ ((p : ℤ) ∣ a)) :
    ¬ ((p : ℤ) ∣ P.leadingCoeff) := by
  rw [intCast_map_eq_self] at hlc
  rw [hlc]
  exact fun h => hpa ((Nat.prime_iff_prime_int.mp hp).dvd_of_dvd_pow h)

/-- `mestreMorphism₁` has good reduction at every prime `p ∤ 2 a b (4 a³ + 27 b²)`. -/
theorem mestreMorphism₁_hasGoodReductionAt
    {p : ℕ} (hp : p.Prime) (hnd : ¬ ((p : ℤ) ∣ mestreBadConst E)) :
    (mestreMorphism₁ E ha hb).HasGoodReductionAt (C := mestreCurve E ha hb) p := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨_, hE, hpa, hpb⟩ := elliptic_hasGoodReductionAt_of_not_dvd_mestreBadConst hp hnd
  have haq : (E.a : ℚ) ≠ 0 := Int.cast_ne_zero.mpr ha
  have hbq : (E.b : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hb
  have hap : (E.a : ZMod p) ≠ 0 := zmod_int_ne_zero_of_not_dvd hpa
  have hbp : (E.b : ZMod p) ≠ 0 := zmod_int_ne_zero_of_not_dvd hpb
  have hxDen_lc : ¬ ((p : ℤ) ∣ (mestreXDen₁ E).leadingCoeff) :=
    mestre_xDen_lc_not_dvd (mestreXDen₁_map_natDegree_and_lc (R := ℤ) E ha).2 hpa
  have hrDen_lc : ¬ ((p : ℤ) ∣ (mestreRDen₁ E).leadingCoeff) :=
    mestre_rDen_lc_not_dvd hp (mestreRDen₁_map_lc (R := ℤ) E ha) hpa
  have hmax_deg :
      max ((mestreXNum₁ E).map (Int.castRingHom (ZMod p))).natDegree
          ((mestreXDen₁ E).map (Int.castRingHom (ZMod p))).natDegree =
        max ((mestreXNum₁ E).map (Int.castRingHom ℚ)).natDegree
          ((mestreXDen₁ E).map (Int.castRingHom ℚ)).natDegree := by
    rw [(mestreXNum_map_natDegree_and_lc E hbp).1,
      (mestreXDen₁_map_natDegree_and_lc E hap).1,
      (mestreXNum_map_natDegree_and_lc E hbq).1,
      (mestreXDen₁_map_natDegree_and_lc E haq).1]
  exact
    { elliptic_good := hE
      curve_good := mestreCurve_hasGoodReductionAt E ha hb hp hnd
      xDen_lc_not_dvd := hxDen_lc
      rDen_lc_not_dvd := hrDen_lc
      coprime_rat := mestre_isCoprime_one E haq hbq
      coprime_zmod := mestre_isCoprime_one E hap hbp
      max_natDegree_eq := hmax_deg }

/-- `mestreMorphism₂` has good reduction at every prime `p ∤ 2 a b (4 a³ + 27 b²)`. -/
theorem mestreMorphism₂_hasGoodReductionAt
    {p : ℕ} (hp : p.Prime) (hnd : ¬ ((p : ℤ) ∣ mestreBadConst E)) :
    (mestreMorphism₂ E ha hb).HasGoodReductionAt (C := mestreCurve E ha hb) p := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨_, hE, hpa, hpb⟩ := elliptic_hasGoodReductionAt_of_not_dvd_mestreBadConst hp hnd
  have haq : (E.a : ℚ) ≠ 0 := Int.cast_ne_zero.mpr ha
  have hbq : (E.b : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hb
  have hap : (E.a : ZMod p) ≠ 0 := zmod_int_ne_zero_of_not_dvd hpa
  have hbp : (E.b : ZMod p) ≠ 0 := zmod_int_ne_zero_of_not_dvd hpb
  have hxDen_lc : ¬ ((p : ℤ) ∣ (mestreXDen₂ E).leadingCoeff) :=
    mestre_xDen_lc_not_dvd (mestreXDen₂_map_natDegree_and_lc (R := ℤ) E ha).2 hpa
  have hrDen_lc : ¬ ((p : ℤ) ∣ (mestreRDen₂ E).leadingCoeff) :=
    mestre_rDen_lc_not_dvd hp (mestreRDen₂_map_lc (R := ℤ) E ha) hpa
  have hmax_deg :
      max ((mestreXNum₁ E).map (Int.castRingHom (ZMod p))).natDegree
          ((mestreXDen₂ E).map (Int.castRingHom (ZMod p))).natDegree =
        max ((mestreXNum₁ E).map (Int.castRingHom ℚ)).natDegree
          ((mestreXDen₂ E).map (Int.castRingHom ℚ)).natDegree := by
    rw [(mestreXNum_map_natDegree_and_lc E hbp).1,
      (mestreXDen₂_map_natDegree_and_lc E hap).1,
      (mestreXNum_map_natDegree_and_lc E hbq).1,
      (mestreXDen₂_map_natDegree_and_lc E haq).1]
  exact
    { elliptic_good := hE
      curve_good := mestreCurve_hasGoodReductionAt E ha hb hp hnd
      xDen_lc_not_dvd := hxDen_lc
      rDen_lc_not_dvd := hrDen_lc
      coprime_rat := mestre_isCoprime_two E haq hbq
      coprime_zmod := mestre_isCoprime_two E hap hbp
      max_natDegree_eq := hmax_deg }

end MestreMorphismDefs

section MestreMorphismK

variable {K : Type*} [Field K] (E : EllipticModelℤ) (ha : E.a ≠ 0) (hb : E.b ≠ 0)
  (haK : (E.a : K) ≠ 0)
include haK

lemma mestreMorphism₁_xDenK_ne_zero :
    (mestreMorphism₁ E ha hb).xDenK K ≠ 0 :=
  poly_map_ne_zero_of_map_lc haK (mestreXDen₁_map_natDegree_and_lc (R := K) E haK).2

lemma mestreMorphism₂_xDenK_ne_zero :
    (mestreMorphism₂ E ha hb).xDenK K ≠ 0 :=
  poly_map_ne_zero_of_map_lc haK (mestreXDen₂_map_natDegree_and_lc (R := K) E haK).2

lemma mestreMorphism₁_rDenK_ne_zero :
    (mestreMorphism₁ E ha hb).rDenK K ≠ 0 :=
  poly_map_ne_zero_of_map_lc (pow_ne_zero 2 haK) (mestreRDen₁_map_lc (R := K) E haK)

lemma mestreMorphism₂_rDenK_ne_zero :
    (mestreMorphism₂ E ha hb).rDenK K ≠ 0 :=
  poly_map_ne_zero_of_map_lc (pow_ne_zero 2 haK) (mestreRDen₂_map_lc (R := K) E haK)

section MestreMorphismXRatNeC

variable (hbK : (E.b : K) ≠ 0)
include hbK

lemma mestreMorphism₁_xRat_ne_C :
    ∀ c : K, (mestreMorphism₁ E ha hb).xRat K ≠ RatFunc.C c :=
  mestre_x_nonconst_of_isCoprime (mestreMorphism₁_xDenK_ne_zero E ha hb haK)
    (mestre_isCoprime_one E haK hbK)
    (by
      change 1 ≤ ((mestreXDen₁ E).map (Int.castRingHom K)).natDegree
      rw [(mestreXDen₁_map_natDegree_and_lc (R := K) E haK).1]; decide)

lemma mestreMorphism₂_xRat_ne_C :
    ∀ c : K, (mestreMorphism₂ E ha hb).xRat K ≠ RatFunc.C c :=
  mestre_x_nonconst_of_isCoprime (mestreMorphism₂_xDenK_ne_zero E ha hb haK)
    (mestre_isCoprime_two E haK hbK)
    (by
      change 1 ≤ ((mestreXDen₂ E).map (Int.castRingHom K)).natDegree
      rw [(mestreXDen₂_map_natDegree_and_lc (R := K) E haK).1]; decide)

end MestreMorphismXRatNeC

end MestreMorphismK

private lemma mestrePullback_finrank_helper {K : Type*} [Field K] {E : EllipticModelℤ}
    {ha : E.a ≠ 0} {hb : E.b ≠ 0} {d : K} (hd : d ≠ 0)
    {ϕ : OddMorphismData E (mestreCurve E ha hb).g}
    (hxDen : ϕ.xDenK K ≠ 0) (hrDen : ϕ.rDenK K ≠ 0) (hxRat : ∀ c : K, ϕ.xRat K ≠ RatFunc.C c)
    (hcop : IsCoprime (ϕ.xNumK K) (ϕ.xDenK K))
    (hdegN : (ϕ.xNumK K).natDegree = 4) (hdegD : (ϕ.xDenK K).natDegree ≤ 4)
    [Fact (Irreducible (twistCurvePoly K ((mestreCurve E ha hb).g.map (Int.castRingHom K)) d))] :
    Module.finrank (ϕ.pullbackAlgHom K d hxDen hrDen
        (ϕ.twistXRat_ne_C_of_xRat_ne_C hd hxRat)).fieldRange
      (HyperellipticField K ((mestreCurve E ha hb).g.map (Int.castRingHom K)) d) = 4 :=
  (ϕ.finrank_pullbackAlgHom K hd hxDen hrDen hxRat).trans <|
    (finrank_ratFunc_div_eq_max_natDegree hxDen hcop (by rw [hdegN]; omega)).trans
      (by rw [hdegN]; omega)

section MestrePullbacks

variable (K : Type*) [Field K] (E : EllipticModelℤ) (ha : E.a ≠ 0) (hb : E.b ≠ 0)

/-- Pullback `AlgHom` for `mestreMorphism₁` over any field `K` with `mestreBadConst E ≠ 0`. -/
noncomputable def mestrePullback₁ (hbad : (mestreBadConst E : K) ≠ 0) (d : K) (hd : d ≠ 0)
    [Fact (Irreducible (twistCurvePoly K ((mestreCurve E ha hb).g.map (Int.castRingHom K)) d))] :
    (E.twistCurve d).toAffine.FunctionField →ₐ[K]
      HyperellipticField K ((mestreCurve E ha hb).g.map (Int.castRingHom K)) d :=
  have haK := (mestreBadConst_map_ne_zero_iff E).mp hbad |>.2.1
  have hbK := (mestreBadConst_map_ne_zero_iff E).mp hbad |>.2.2.1
  (mestreMorphism₁ E ha hb).pullbackAlgHom K d (mestreMorphism₁_xDenK_ne_zero E ha hb haK)
    (mestreMorphism₁_rDenK_ne_zero E ha hb haK)
    ((mestreMorphism₁ E ha hb).twistXRat_ne_C_of_xRat_ne_C hd (mestreMorphism₁_xRat_ne_C E ha hb haK hbK))

/-- Pullback `AlgHom` for `mestreMorphism₂` over any field `K` with `mestreBadConst E ≠ 0`. -/
noncomputable def mestrePullback₂ (hbad : (mestreBadConst E : K) ≠ 0) (d : K) (hd : d ≠ 0)
    [Fact (Irreducible (twistCurvePoly K ((mestreCurve E ha hb).g.map (Int.castRingHom K)) d))] :
    (E.twistCurve d).toAffine.FunctionField →ₐ[K]
      HyperellipticField K ((mestreCurve E ha hb).g.map (Int.castRingHom K)) d :=
  have haK := (mestreBadConst_map_ne_zero_iff E).mp hbad |>.2.1
  have hbK := (mestreBadConst_map_ne_zero_iff E).mp hbad |>.2.2.1
  (mestreMorphism₂ E ha hb).pullbackAlgHom K d (mestreMorphism₂_xDenK_ne_zero E ha hb haK)
    (mestreMorphism₂_rDenK_ne_zero E ha hb haK)
    ((mestreMorphism₂ E ha hb).twistXRat_ne_C_of_xRat_ne_C hd (mestreMorphism₂_xRat_ne_C E ha hb haK hbK))

theorem mestrePullback₁_finrank_eq_four (hbad : (mestreBadConst E : K) ≠ 0) (d : K) (hd : d ≠ 0)
    [Fact (Irreducible (twistCurvePoly K ((mestreCurve E ha hb).g.map (Int.castRingHom K)) d))] :
    Module.finrank (mestrePullback₁ K E ha hb hbad d hd).fieldRange
      (HyperellipticField K ((mestreCurve E ha hb).g.map (Int.castRingHom K)) d) = 4 := by
  have haK := (mestreBadConst_map_ne_zero_iff E).mp hbad |>.2.1
  have hbK := (mestreBadConst_map_ne_zero_iff E).mp hbad |>.2.2.1
  exact mestrePullback_finrank_helper hd (mestreMorphism₁_xDenK_ne_zero E ha hb haK)
    (mestreMorphism₁_rDenK_ne_zero E ha hb haK) (mestreMorphism₁_xRat_ne_C E ha hb haK hbK)
    (mestre_isCoprime_one E haK hbK) (mestreXNum_map_natDegree_and_lc E hbK).1
    (by change ((mestreXDen₁ E).map (Int.castRingHom K)).natDegree ≤ 4; rw [(mestreXDen₁_map_natDegree_and_lc E haK).1])

theorem mestrePullback₂_finrank_eq_four (hbad : (mestreBadConst E : K) ≠ 0) (d : K) (hd : d ≠ 0)
    [Fact (Irreducible (twistCurvePoly K ((mestreCurve E ha hb).g.map (Int.castRingHom K)) d))] :
    Module.finrank (mestrePullback₂ K E ha hb hbad d hd).fieldRange
      (HyperellipticField K ((mestreCurve E ha hb).g.map (Int.castRingHom K)) d) = 4 := by
  have haK := (mestreBadConst_map_ne_zero_iff E).mp hbad |>.2.1
  have hbK := (mestreBadConst_map_ne_zero_iff E).mp hbad |>.2.2.1
  exact mestrePullback_finrank_helper hd (mestreMorphism₂_xDenK_ne_zero E ha hb haK)
    (mestreMorphism₂_rDenK_ne_zero E ha hb haK) (mestreMorphism₂_xRat_ne_C E ha hb haK hbK)
    (mestre_isCoprime_two E haK hbK)
    (by change ((mestreXNum₂ E).map (Int.castRingHom K)).natDegree = 4; exact (mestreXNum_map_natDegree_and_lc E hbK).1)
    (by change ((mestreXDen₂ E).map (Int.castRingHom K)).natDegree ≤ 4; rw [(mestreXDen₂_map_natDegree_and_lc E haK).1]; decide)

end MestrePullbacks

section Involutions

variable (K : Type*) [Field K]

lemma tauRatFunc_mestreH :
    tauRatFunc K (algebraMap K[X] (RatFunc K) (mestreH.map (Int.castRingHom K))) =
      algebraMap K[X] (RatFunc K) (mestreH.map (Int.castRingHom K)) := by
  have hH : algebraMap K[X] (RatFunc K) (mestreH.map (Int.castRingHom K)) = (RatFunc.X : RatFunc K) ^ 2 + 1 := by
    dsimp only [mestreH]; simp [RatFunc.algebraMap_X]
  rw [hH, map_add, map_pow, map_one, tauRatFunc_X]; ring

lemma tauRatFunc_mestreN :
    tauRatFunc K (algebraMap K[X] (RatFunc K) (mestreN.map (Int.castRingHom K))) =
      algebraMap K[X] (RatFunc K) (mestreN.map (Int.castRingHom K)) := by
  have hN : algebraMap K[X] (RatFunc K) (mestreN.map (Int.castRingHom K)) = (RatFunc.X : RatFunc K) ^ 4 + (RatFunc.X : RatFunc K) ^ 2 + 1 := by
    dsimp only [mestreN]; simp [RatFunc.algebraMap_X]
  rw [hN, map_add, map_add, map_pow, map_pow, map_one, tauRatFunc_X]; ring

lemma tauRatFunc_mestreG (E : EllipticModelℤ) :
    tauRatFunc K (algebraMap K[X] (RatFunc K) ((mestreG E).map (Int.castRingHom K))) =
      algebraMap K[X] (RatFunc K) ((mestreG E).map (Int.castRingHom K)) := by
  have hG : (mestreG E).map (Int.castRingHom K) = C (-(E.a : K) * (E.b : K)) * mestreH.map (Int.castRingHom K) *
      (C ((E.b : K) ^ 2) * (mestreN.map (Int.castRingHom K)) ^ 3 +
        C ((E.a : K) ^ 3) * (X : Polynomial K) ^ 4 * (mestreH.map (Int.castRingHom K)) ^ 2) := by
    rw [mestreG_eq, mestreQ]; simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_X, map_C_intCast, Int.cast_neg, Int.cast_mul, Int.cast_pow]
  rw [hG]; simp only [map_mul, map_add, map_pow, RatFunc.algebraMap_C, tauRatFunc_mestreH, tauRatFunc_mestreN, RatFunc.algebraMap_X, tauRatFunc_X, ← RatFunc.algebraMap_eq_C, AlgEquiv.commutes]; ring

lemma sigmaRatFunc_mestreH :
    sigmaRatFunc K (algebraMap K[X] (RatFunc K) (mestreH.map (Int.castRingHom K))) =
      (RatFunc.X : RatFunc K)⁻¹ ^ 2 * algebraMap K[X] (RatFunc K) (mestreH.map (Int.castRingHom K)) := by
  have hH : algebraMap K[X] (RatFunc K) (mestreH.map (Int.castRingHom K)) = (RatFunc.X : RatFunc K) ^ 2 + 1 := by
    dsimp only [mestreH]; simp [RatFunc.algebraMap_X]
  rw [hH, map_add, map_pow, map_one, sigmaRatFunc_X]; field_simp [RatFunc.X_ne_zero]; ring

lemma sigmaRatFunc_mestreN :
    sigmaRatFunc K (algebraMap K[X] (RatFunc K) (mestreN.map (Int.castRingHom K))) =
      (RatFunc.X : RatFunc K)⁻¹ ^ 4 * algebraMap K[X] (RatFunc K) (mestreN.map (Int.castRingHom K)) := by
  have hN : algebraMap K[X] (RatFunc K) (mestreN.map (Int.castRingHom K)) = (RatFunc.X : RatFunc K) ^ 4 + (RatFunc.X : RatFunc K) ^ 2 + 1 := by
    dsimp only [mestreN]; simp [RatFunc.algebraMap_X]
  rw [hN, map_add, map_add, map_pow, map_pow, map_one, sigmaRatFunc_X]; field_simp [RatFunc.X_ne_zero]; ring

lemma sigmaRatFunc_mestreG (E : EllipticModelℤ) :
    sigmaRatFunc K (algebraMap K[X] (RatFunc K) ((mestreG E).map (Int.castRingHom K))) =
      ((RatFunc.X : RatFunc K)⁻¹ ^ 7) ^ 2 * algebraMap K[X] (RatFunc K) ((mestreG E).map (Int.castRingHom K)) := by
  have hG : (mestreG E).map (Int.castRingHom K) = C (-(E.a : K) * (E.b : K)) * mestreH.map (Int.castRingHom K) *
      (C ((E.b : K) ^ 2) * (mestreN.map (Int.castRingHom K)) ^ 3 +
        C ((E.a : K) ^ 3) * (X : Polynomial K) ^ 4 * (mestreH.map (Int.castRingHom K)) ^ 2) := by
    rw [mestreG_eq, mestreQ]; simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_X, map_C_intCast, Int.cast_neg, Int.cast_mul, Int.cast_pow]
  rw [hG]; simp only [map_mul, map_add, map_pow, RatFunc.algebraMap_C, sigmaRatFunc_mestreH, sigmaRatFunc_mestreN, RatFunc.algebraMap_X, sigmaRatFunc_X, ← RatFunc.algebraMap_eq_C, AlgEquiv.commutes]
  field_simp [RatFunc.X_ne_zero]

/-- The involution `σ₊ : (t, w) ↦ (-t, w)` on Mestre's function field `K(C_d)`. -/
noncomputable def mestreSigmaPos (E : EllipticModelℤ) (d : K) :
    HyperellipticField K ((mestreG E).map (Int.castRingHom K)) d ≃ₐ[K]
      HyperellipticField K ((mestreG E).map (Int.castRingHom K)) d :=
  liftInvolutionToHyperelliptic (tauRatFunc K) (tauRatFunc_involutive K)
    1 (by rw [one_pow, one_mul]; exact tauRatFunc_mestreG K E) (by simp)

/-- The involution `σ₋ = ι ∘ σ₊ : (t, w) ↦ (-t, -w)` on Mestre's function field `K(C_d)`. -/
noncomputable def mestreSigmaNeg (E : EllipticModelℤ) (d : K) :
    HyperellipticField K ((mestreG E).map (Int.castRingHom K)) d ≃ₐ[K]
      HyperellipticField K ((mestreG E).map (Int.castRingHom K)) d :=
  liftInvolutionToHyperelliptic (tauRatFunc K) (tauRatFunc_involutive K)
    (-1) (by rw [neg_one_sq, one_mul]; exact tauRatFunc_mestreG K E) (by simp)

/-- The involution `τ : (t, w) ↦ (t⁻¹, t⁻⁷ w)` on Mestre's function field `K(C_d)`. -/
noncomputable def mestreTau (E : EllipticModelℤ) (d : K) :
    HyperellipticField K ((mestreG E).map (Int.castRingHom K)) d ≃ₐ[K]
      HyperellipticField K ((mestreG E).map (Int.castRingHom K)) d :=
  liftInvolutionToHyperelliptic (sigmaRatFunc K) (sigmaRatFunc_involutive K)
    ((RatFunc.X : RatFunc K)⁻¹ ^ 7) (sigmaRatFunc_mestreG K E)
    (by
      simp only [map_pow, map_inv₀, sigmaRatFunc_X, inv_inv]
      field_simp [RatFunc.X_ne_zero])

lemma mestreTau_involutive (E : EllipticModelℤ) (d : K)
    (z : HyperellipticField K ((mestreG E).map (Int.castRingHom K)) d) :
    mestreTau K E d (mestreTau K E d z) = z := by
  unfold mestreTau liftInvolutionToHyperelliptic
  exact (AlgEquiv.ofAlgHom _ _ _ _).symm_apply_apply z

private lemma mestrePullback_eq_of_eval {F : Type*} [Field F] [Algebra K F]
    {E : EllipticModelℤ} {d : K}
    (ψ₁ ψ₂ : (E.twistCurve d).toAffine.FunctionField →ₐ[K] F)
    (hx_trans : Transcendental K (ψ₂ (E.twistCurve d).toAffine.genericX))
    (hgx : ψ₁ (E.twistCurve d).toAffine.genericX = ψ₂ (E.twistCurve d).toAffine.genericX)
    (hgy : ψ₁ (E.twistCurve d).toAffine.genericY = ψ₂ (E.twistCurve d).toAffine.genericY) :
    ψ₁ = ψ₂ := by
  let W := (E.twistCurve d).toAffine
  have heq : (W.baseChange F).Equation (ψ₂ W.genericX) (ψ₂ W.genericY) := by
    have heq0 := W.equation_genericX_genericY
    rw [WeierstrassCurve.Affine.equation_iff] at heq0
    have hmap := congrArg ψ₂ heq0
    have hc : ∀ c : K, ψ₂ (algebraMap K W.FunctionField c) = algebraMap K F c := ψ₂.commutes
    rw [WeierstrassCurve.Affine.equation_iff]
    simpa [WeierstrassCurve.Affine.baseChange_a₁, WeierstrassCurve.Affine.baseChange_a₂,
      WeierstrassCurve.Affine.baseChange_a₃, WeierstrassCurve.Affine.baseChange_a₄,
      WeierstrassCurve.Affine.baseChange_a₆, map_add, map_sub, map_mul, map_pow, hc] using hmap
  exact (WeierstrassCurve.Affine.eq_functionFieldLift heq hx_trans ψ₁ hgx hgy).trans
    (WeierstrassCurve.Affine.eq_functionFieldLift heq hx_trans ψ₂ rfl rfl).symm

private lemma negIsogeny_genericX_genericY (E : EllipticModelℤ) (d : K) :
    (TauCeti.Isogeny.negIsogeny (E.twistCurve d).toAffine).fieldPullback
        (E.twistCurve d).toAffine.genericX =
      (E.twistCurve d).toAffine.genericX ∧
    (TauCeti.Isogeny.negIsogeny (E.twistCurve d).toAffine).fieldPullback
        (E.twistCurve d).toAffine.genericY =
      -(E.twistCurve d).toAffine.genericY := by
  let W := (E.twistCurve d).toAffine
  have ha₁ : W.a₁ = 0 := by simp [W, EllipticModelℤ.twistCurve]
  have ha₃ : W.a₃ = 0 := by simp [W, EllipticModelℤ.twistCurve]
  refine ⟨TauCeti.Isogeny.fieldPullback_negIsogeny_genericX W, ?_⟩
  rw [TauCeti.Isogeny.fieldPullback_negIsogeny_genericY W, WeierstrassCurve.Affine.negY,
    WeierstrassCurve.Affine.baseChange_a₁, WeierstrassCurve.Affine.baseChange_a₃,
    ha₁, ha₃, map_zero, zero_mul, sub_zero, sub_zero]

private lemma twistXRat_one_eq_xRat (E : EllipticModelℤ)
    (ha : E.a ≠ 0) (hb : E.b ≠ 0) (d : K) :
    ((mestreMorphism₁ E ha hb).twistXRat K d =
      RatFunc.C d * (-RatFunc.C (E.b : K) * algebraMap K[X] (RatFunc K) (mestreN.map (Int.castRingHom K)) /
        (RatFunc.C (E.a : K) * RatFunc.X ^ 2 *
          algebraMap K[X] (RatFunc K) (mestreH.map (Int.castRingHom K))))) ∧
    ((mestreMorphism₂ E ha hb).twistXRat K d =
      RatFunc.C d * (-RatFunc.C (E.b : K) * algebraMap K[X] (RatFunc K) (mestreN.map (Int.castRingHom K)) /
        (RatFunc.C (E.a : K) *
          algebraMap K[X] (RatFunc K) (mestreH.map (Int.castRingHom K))))) := by
  refine ⟨?_, ?_⟩ <;>
  · dsimp only [OddMorphismData.twistXRat, OddMorphismData.xRat, OddMorphismData.xNumK,
      OddMorphismData.xDenK, mestreMorphism₁, mestreMorphism₂, mestreXNum₁, mestreXDen₁,
      mestreXNum₂, mestreXDen₂]
    simp only [Polynomial.map_neg, Polynomial.map_mul, map_C_intCast, Polynomial.map_pow,
      Polynomial.map_X, map_neg, map_mul, map_pow,
      RatFunc.algebraMap_C, RatFunc.algebraMap_X, ← RatFunc.algebraMap_eq_C]

private lemma rRat_formulas (E : EllipticModelℤ) (ha : E.a ≠ 0) (hb : E.b ≠ 0) :
    ((mestreMorphism₁ E ha hb).rRat K =
      1 / (RatFunc.C ((E.a : K) ^ 2) * RatFunc.X ^ 3 *
        (algebraMap K[X] (RatFunc K) (mestreH.map (Int.castRingHom K))) ^ 2)) ∧
    ((mestreMorphism₂ E ha hb).rRat K =
      1 / (RatFunc.C ((E.a : K) ^ 2) *
        (algebraMap K[X] (RatFunc K) (mestreH.map (Int.castRingHom K))) ^ 2)) := by
  refine ⟨?_, ?_⟩ <;>
  · dsimp only [OddMorphismData.rRat, OddMorphismData.rNumK, OddMorphismData.rDenK,
      mestreMorphism₁, mestreMorphism₂, mestreRNum₁, mestreRDen₁, mestreRNum₂, mestreRDen₂]
    simp only [Polynomial.map_one, Polynomial.map_mul, map_C_intCast, Polynomial.map_pow,
      Polynomial.map_X, map_one, map_mul, map_pow, RatFunc.algebraMap_C, RatFunc.algebraMap_X]

private lemma mestre_tau_x_r (E : EllipticModelℤ) (ha : E.a ≠ 0) (hb : E.b ≠ 0) (d : K) :
    tauRatFunc K ((mestreMorphism₁ E ha hb).twistXRat K d) = (mestreMorphism₁ E ha hb).twistXRat K d ∧
    tauRatFunc K ((mestreMorphism₂ E ha hb).twistXRat K d) = (mestreMorphism₂ E ha hb).twistXRat K d ∧
    tauRatFunc K ((mestreMorphism₁ E ha hb).rRat K) = -((mestreMorphism₁ E ha hb).rRat K) ∧
    tauRatFunc K ((mestreMorphism₂ E ha hb).rRat K) = (mestreMorphism₂ E ha hb).rRat K := by
  obtain ⟨hx1, hx2⟩ := twistXRat_one_eq_xRat K E ha hb d
  obtain ⟨hr1, hr2⟩ := rRat_formulas K E ha hb
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hx1]; simp only [map_mul, map_div₀, map_neg, ← RatFunc.algebraMap_eq_C, AlgEquiv.commutes, tauRatFunc_mestreH, tauRatFunc_mestreN, map_pow, tauRatFunc_X]; ring
  · rw [hx2]; simp only [map_mul, map_div₀, map_neg, ← RatFunc.algebraMap_eq_C, AlgEquiv.commutes, tauRatFunc_mestreH, tauRatFunc_mestreN]
  · rw [hr1]; simp only [map_div₀, map_one, map_mul, map_pow, ← RatFunc.algebraMap_eq_C, AlgEquiv.commutes, tauRatFunc_X, tauRatFunc_mestreH]; ring
  · rw [hr2]; simp only [map_div₀, map_one, map_mul, map_pow, ← RatFunc.algebraMap_eq_C, AlgEquiv.commutes, tauRatFunc_mestreH]

section InvolutionPullbacks

variable (E : EllipticModelℤ) (ha : E.a ≠ 0) (hb : E.b ≠ 0)
  (hbad : (mestreBadConst E : K) ≠ 0) (d : K) (hd : d ≠ 0)
  [Fact (Irreducible (twistCurvePoly K ((mestreCurve E ha hb).g.map (Int.castRingHom K)) d))]

/-- **Lemma 7.3 (involution `σ₊`)**: `σ₊(t, w) = (-t, w)` satisfies `ϕ₁ ∘ σ₊ = [-1] ∘ ϕ₁`
and `ϕ₂ ∘ σ₊ = ϕ₂`. -/
theorem mestreSigmaPos_comp_pullbacks :
    let σ : HyperellipticField K ((mestreCurve E ha hb).g.map (Int.castRingHom K)) d →ₐ[K]
        HyperellipticField K ((mestreCurve E ha hb).g.map (Int.castRingHom K)) d :=
      (mestreSigmaPos K E d).toAlgHom
    let W := (E.twistCurve d).toAffine
    let φ₁ := mestrePullback₁ K E ha hb hbad d hd
    let φ₂ := mestrePullback₂ K E ha hb hbad d hd
    haveI : (E.twistCurve d).IsElliptic := mestre_twist_isElliptic E hbad hd
    σ.comp φ₁ = φ₁.comp (TauCeti.Isogeny.negIsogeny W).fieldPullback ∧ σ.comp φ₂ = φ₂ := by
  intro σ W φ₁ φ₂
  have : (E.twistCurve d).IsElliptic := mestre_twist_isElliptic E hbad hd
  obtain ⟨hτ_x₁, hτ_x₂, hτ_r₁, hτ_r₂⟩ := mestre_tau_x_r K E ha hb d
  obtain ⟨hnX, hnY⟩ := negIsogeny_genericX_genericY K E d
  have hx_trans₁ : Transcendental K (φ₁ W.genericX) :=
    Transcendental.algHom _ φ₁.toRingHom.injective (WeierstrassCurve.Affine.transcendental_genericX W)
  have hx_trans₂ : Transcendental K (φ₂ W.genericX) :=
    Transcendental.algHom _ φ₂.toRingHom.injective (WeierstrassCurve.Affine.transcendental_genericX W)
  have hσ_alg : ∀ r : RatFunc K, σ (algebraMap (RatFunc K)
        (HyperellipticField K ((mestreCurve E ha hb).g.map (Int.castRingHom K)) d) r) =
      algebraMap (RatFunc K)
        (HyperellipticField K ((mestreCurve E ha hb).g.map (Int.castRingHom K)) d) (tauRatFunc K r) := fun r => by
    change (mestreSigmaPos K E d) (algebraMap (RatFunc K) (HyperellipticField K ((mestreG E).map (Int.castRingHom K)) d) r) = _
    dsimp only [mestreSigmaPos]; rw [liftInvolutionToHyperelliptic_algebraMap]; rfl
  have hσ_w : σ (HyperellipticField.genW K ((mestreCurve E ha hb).g.map (Int.castRingHom K)) d) =
      HyperellipticField.genW K ((mestreCurve E ha hb).g.map (Int.castRingHom K)) d := by
    change (mestreSigmaPos K E d) (HyperellipticField.genW K ((mestreG E).map (Int.castRingHom K)) d) =
      HyperellipticField.genW K ((mestreG E).map (Int.castRingHom K)) d
    dsimp only [mestreSigmaPos, HyperellipticField.genW]; rw [liftInvolutionToHyperelliptic_root, map_one, one_mul]
  refine ⟨mestrePullback_eq_of_eval K _ _ (by rw [AlgHom.comp_apply, hnX]; exact hx_trans₁) ?_ ?_,
    mestrePullback_eq_of_eval K _ _ hx_trans₂ ?_ ?_⟩
  · rw [AlgHom.comp_apply, AlgHom.comp_apply, hnX]; dsimp only [φ₁, mestrePullback₁]
    rw [OddMorphismData.pullbackAlgHom_genericX, hσ_alg, hτ_x₁]
  · rw [AlgHom.comp_apply, AlgHom.comp_apply, hnY, map_neg]; dsimp only [φ₁, mestrePullback₁]
    rw [OddMorphismData.pullbackAlgHom_genericY, map_mul, hσ_alg, hσ_w, map_mul (tauRatFunc K), AlgEquiv.commutes, hτ_r₁, mul_neg, map_neg, neg_mul]
  · rw [AlgHom.comp_apply]; dsimp only [φ₂, mestrePullback₂]
    rw [OddMorphismData.pullbackAlgHom_genericX, hσ_alg, hτ_x₂]
  · rw [AlgHom.comp_apply]; dsimp only [φ₂, mestrePullback₂]
    rw [OddMorphismData.pullbackAlgHom_genericY, map_mul, hσ_alg, hσ_w, map_mul (tauRatFunc K), AlgEquiv.commutes, hτ_r₂]

/-- **Lemma 7.3 (involution `σ₋ = ι ∘ σ₊`)**: `σ₋(t, w) = (-t, -w)` satisfies `ϕ₁ ∘ σ₋ = ϕ₁`
and `ϕ₂ ∘ σ₋ = [-1] ∘ ϕ₂`. -/
theorem mestreSigmaNeg_comp_pullbacks :
    let σ : HyperellipticField K ((mestreCurve E ha hb).g.map (Int.castRingHom K)) d →ₐ[K]
        HyperellipticField K ((mestreCurve E ha hb).g.map (Int.castRingHom K)) d :=
      (mestreSigmaNeg K E d).toAlgHom
    let W := (E.twistCurve d).toAffine
    let φ₁ := mestrePullback₁ K E ha hb hbad d hd
    let φ₂ := mestrePullback₂ K E ha hb hbad d hd
    haveI : (E.twistCurve d).IsElliptic := mestre_twist_isElliptic E hbad hd
    σ.comp φ₁ = φ₁ ∧ σ.comp φ₂ = φ₂.comp (TauCeti.Isogeny.negIsogeny W).fieldPullback := by
  intro σ W φ₁ φ₂
  have : (E.twistCurve d).IsElliptic := mestre_twist_isElliptic E hbad hd
  obtain ⟨hτ_x₁, hτ_x₂, hτ_r₁, hτ_r₂⟩ := mestre_tau_x_r K E ha hb d
  obtain ⟨hnX, hnY⟩ := negIsogeny_genericX_genericY K E d
  have hx_trans₁ : Transcendental K (φ₁ W.genericX) :=
    Transcendental.algHom _ φ₁.toRingHom.injective (WeierstrassCurve.Affine.transcendental_genericX W)
  have hx_trans₂ : Transcendental K (φ₂ W.genericX) :=
    Transcendental.algHom _ φ₂.toRingHom.injective (WeierstrassCurve.Affine.transcendental_genericX W)
  have hσ_alg : ∀ r : RatFunc K, σ (algebraMap (RatFunc K)
        (HyperellipticField K ((mestreCurve E ha hb).g.map (Int.castRingHom K)) d) r) =
      algebraMap (RatFunc K)
        (HyperellipticField K ((mestreCurve E ha hb).g.map (Int.castRingHom K)) d) (tauRatFunc K r) := fun r => by
    change (mestreSigmaNeg K E d) (algebraMap (RatFunc K) (HyperellipticField K ((mestreG E).map (Int.castRingHom K)) d) r) = _
    dsimp only [mestreSigmaNeg]; rw [liftInvolutionToHyperelliptic_algebraMap]; rfl
  have hσ_w : σ (HyperellipticField.genW K ((mestreCurve E ha hb).g.map (Int.castRingHom K)) d) =
      -(HyperellipticField.genW K ((mestreCurve E ha hb).g.map (Int.castRingHom K)) d) := by
    change (mestreSigmaNeg K E d) (HyperellipticField.genW K ((mestreG E).map (Int.castRingHom K)) d) =
      -(HyperellipticField.genW K ((mestreG E).map (Int.castRingHom K)) d)
    dsimp only [mestreSigmaNeg, HyperellipticField.genW]; rw [liftInvolutionToHyperelliptic_root, map_neg, map_one, neg_mul, one_mul]
  refine ⟨mestrePullback_eq_of_eval K _ _ hx_trans₁ ?_ ?_,
    mestrePullback_eq_of_eval K _ _ (by rw [AlgHom.comp_apply, hnX]; exact hx_trans₂) ?_ ?_⟩
  · rw [AlgHom.comp_apply]; dsimp only [φ₁, mestrePullback₁]
    rw [OddMorphismData.pullbackAlgHom_genericX, hσ_alg, hτ_x₁]
  · rw [AlgHom.comp_apply]; dsimp only [φ₁, mestrePullback₁]
    rw [OddMorphismData.pullbackAlgHom_genericY, map_mul, hσ_alg, hσ_w, map_mul (tauRatFunc K), AlgEquiv.commutes, hτ_r₁, mul_neg (algebraMap K (RatFunc K) d), map_neg, neg_mul_neg]
  · rw [AlgHom.comp_apply, AlgHom.comp_apply, hnX]; dsimp only [φ₂, mestrePullback₂]
    rw [OddMorphismData.pullbackAlgHom_genericX, hσ_alg, hτ_x₂]
  · rw [AlgHom.comp_apply, AlgHom.comp_apply, hnY, map_neg]; dsimp only [φ₂, mestrePullback₂]
    rw [OddMorphismData.pullbackAlgHom_genericY, map_mul, hσ_alg, hσ_w, map_mul (tauRatFunc K), AlgEquiv.commutes, hτ_r₂, mul_neg]

/-- **Lemma 7.3 (involution `τ : (t, w) ↦ (t⁻¹, t⁻⁷ w)`)**: `τ` intertwines `ϕ₁` and `ϕ₂`
(`ϕ₂ = ϕ₁ ∘ τ`). -/
theorem mestreTau_comp_pullback₁ :
    (mestreTau K E d).toAlgHom.comp (mestrePullback₁ K E ha hb hbad d hd) =
      mestrePullback₂ K E ha hb hbad d hd := by
  have haK := (mestreBadConst_map_ne_zero_iff E).mp hbad |>.2.1
  obtain ⟨hx1, hx2⟩ := twistXRat_one_eq_xRat K E ha hb d
  obtain ⟨hr1, hr2⟩ := rRat_formulas K E ha hb
  let W := (E.twistCurve d).toAffine
  let τ : HyperellipticField K ((mestreCurve E ha hb).g.map (Int.castRingHom K)) d →ₐ[K]
      HyperellipticField K ((mestreCurve E ha hb).g.map (Int.castRingHom K)) d := (mestreTau K E d).toAlgHom
  let φ₁ := mestrePullback₁ K E ha hb hbad d hd; let φ₂ := mestrePullback₂ K E ha hb hbad d hd
  have hx_trans₂ : Transcendental K (φ₂ W.genericX) :=
    Transcendental.algHom _ φ₂.toRingHom.injective (WeierstrassCurve.Affine.transcendental_genericX W)
  have hH0 : algebraMap K[X] (RatFunc K) (mestreH.map (Int.castRingHom K)) ≠ 0 := RatFunc.algebraMap_ne_zero (mestreH_map_ne_zero K)
  have hσ_x : sigmaRatFunc K ((mestreMorphism₁ E ha hb).twistXRat K d) = (mestreMorphism₂ E ha hb).twistXRat K d := by
    rw [hx1, hx2]; simp only [map_mul, map_div₀, map_neg, ← RatFunc.algebraMap_eq_C, AlgEquiv.commutes,
      sigmaRatFunc_mestreN, sigmaRatFunc_mestreH, map_pow, sigmaRatFunc_X]; field_simp [RatFunc.X_ne_zero, haK, hH0]
  have hσ_r : sigmaRatFunc K ((mestreMorphism₁ E ha hb).rRat K) * (RatFunc.X : RatFunc K)⁻¹ ^ 7 =
      (mestreMorphism₂ E ha hb).rRat K := by
    rw [hr1, hr2]; simp only [map_div₀, map_one, map_mul, map_pow, ← RatFunc.algebraMap_eq_C,
      AlgEquiv.commutes, sigmaRatFunc_X, sigmaRatFunc_mestreH]; field_simp [RatFunc.X_ne_zero, haK, hH0]
  have hτ_alg : ∀ r : RatFunc K, τ (algebraMap (RatFunc K)
        (HyperellipticField K ((mestreCurve E ha hb).g.map (Int.castRingHom K)) d) r) =
      algebraMap (RatFunc K)
        (HyperellipticField K ((mestreCurve E ha hb).g.map (Int.castRingHom K)) d) (sigmaRatFunc K r) := fun r => by
    change (mestreTau K E d) (algebraMap (RatFunc K) (HyperellipticField K ((mestreG E).map (Int.castRingHom K)) d) r) = _
    dsimp only [mestreTau]; rw [liftInvolutionToHyperelliptic_algebraMap]; rfl
  have hτ_w : τ (HyperellipticField.genW K ((mestreCurve E ha hb).g.map (Int.castRingHom K)) d) =
      algebraMap (RatFunc K) (HyperellipticField K ((mestreCurve E ha hb).g.map (Int.castRingHom K)) d)
        ((RatFunc.X : RatFunc K)⁻¹ ^ 7) *
        HyperellipticField.genW K ((mestreCurve E ha hb).g.map (Int.castRingHom K)) d := by
    change (mestreTau K E d) (HyperellipticField.genW K ((mestreG E).map (Int.castRingHom K)) d) =
      algebraMap (RatFunc K) (HyperellipticField K ((mestreG E).map (Int.castRingHom K)) d)
        ((RatFunc.X : RatFunc K)⁻¹ ^ 7) *
        HyperellipticField.genW K ((mestreG E).map (Int.castRingHom K)) d
    dsimp only [mestreTau, HyperellipticField.genW]; rw [liftInvolutionToHyperelliptic_root]
  change τ.comp φ₁ = φ₂
  refine mestrePullback_eq_of_eval K _ _ hx_trans₂ ?_ ?_
  · rw [AlgHom.comp_apply]; dsimp only [φ₁, φ₂, mestrePullback₁, mestrePullback₂]
    rw [OddMorphismData.pullbackAlgHom_genericX, OddMorphismData.pullbackAlgHom_genericX, hτ_alg, hσ_x]
  · rw [AlgHom.comp_apply]; dsimp only [φ₁, φ₂, mestrePullback₁, mestrePullback₂]
    rw [OddMorphismData.pullbackAlgHom_genericY, OddMorphismData.pullbackAlgHom_genericY,
      map_mul, hτ_alg, hτ_w, ← mul_assoc, ← map_mul, map_mul (sigmaRatFunc K), AlgEquiv.commutes, mul_assoc, hσ_r]

end InvolutionPullbacks

end Involutions

section Unramifiedness

variable (E : EllipticModelℤ) (ha : E.a ≠ 0) (hb : E.b ≠ 0)

private lemma mestre_rNormFrac_num_one
    {p : ℕ} [Fact p.Prime] (hp₁ : (mestreMorphism₁ E ha hb).HasGoodReductionAt p)
    (t₀ : ZMod p) :
    ((rNormFrac (mestreMorphism₁ E ha hb)).num.map (Int.castRingHom (ZMod p))).eval t₀ ≠ 0 := by
  let ϕ := mestreMorphism₁ E ha hb; let R := rNormFrac ϕ
  have hmapQ : R.a₀.map (Int.castRingHom ℚ) ∣ C ((R.n : ℤ) : ℚ) := by
    have hq := R.map_field_eq ℚ
    rw [show ϕ.rNum.map (Int.castRingHom ℚ) = 1 from by change (1 : Polynomial ℤ).map _ = 1; simp,
      one_mul] at hq
    refine R.hcop_ab.dvd_of_dvd_mul_left (mul_comm (C ((R.n : ℤ) : ℚ)) _ ▸
      ⟨C (R.m : ℚ) * ϕ.rDen.map (Int.castRingHom ℚ), ?_⟩)
    symm; calc R.a₀.map (Int.castRingHom ℚ) * (C (R.m : ℚ) * ϕ.rDen.map (Int.castRingHom ℚ))
        = (C (R.m : ℚ) * R.a₀.map (Int.castRingHom ℚ)) * ϕ.rDen.map (Int.castRingHom ℚ) := by ring
      _ = R.num.map (Int.castRingHom ℚ) * ϕ.rDen.map (Int.castRingHom ℚ) := by
          simp only [NormalizedFrac.num, Polynomial.map_mul, map_C_intCast]
      _ = C ((R.n : ℤ) : ℚ) * R.b₀.map (Int.castRingHom ℚ) := by
          simpa only [NormalizedFrac.den, Polynomial.map_mul, map_C_intCast] using hq
  have hdegZ : R.a₀.natDegree = 0 := by
    have hle := natDegree_le_of_dvd hmapQ (C_ne_zero.mpr (Int.cast_ne_zero.mpr (Int.natCast_ne_zero.mpr R.hn_pos.ne')))
    rw [natDegree_C] at hle
    rw [← natDegree_map_eq_of_injective Int.cast_injective (p := R.a₀) (f := Int.castRingHom ℚ), Nat.le_zero.mp hle]
  let c0 : ℤ := R.a₀.coeff 0
  have ha0_eq : R.a₀ = C c0 := eq_C_of_natDegree_eq_zero hdegZ
  have hm_zp : (R.m : ZMod p) ≠ 0 := fun h => rNormFrac_not_dvd_m ϕ hp₁ ((ZMod.intCast_zmod_eq_zero_iff_dvd R.m p).mp h)
  have ha0_zp : (c0 : ZMod p) ≠ 0 := ((R.ha₀_prim c0 (dvd_of_eq ha0_eq.symm)).map (Int.castRingHom (ZMod p))).ne_zero
  rw [show R.num.map (Int.castRingHom (ZMod p)) = C ((R.m : ZMod p) * (c0 : ZMod p)) by
      dsimp only [NormalizedFrac.num]; rw [ha0_eq, Polynomial.map_mul, map_C_intCast, map_C_intCast, ← C_mul], eval_C]
  exact mul_ne_zero hm_zp ha0_zp

private lemma mestre_zNormFrac_num_eq_mul_den :
    (zNormFrac (mestreMorphism₁ E ha hb)).num =
      (C (E.a * E.b) * X * mestreH * mestreN) *
        (zNormFrac (mestreMorphism₁ E ha hb)).den := by
  let ϕ := mestreMorphism₁ E ha hb; let R := rNormFrac ϕ; let Z := zNormFrac ϕ
  have hR_eq : R.num * ϕ.rDen = R.den := by
    have h := R.heq'; change R.num * ϕ.rDen = (1 : Polynomial ℤ) * R.den at h; rwa [one_mul] at h
  exact mul_right_cancel₀ (mul_ne_zero ϕ.xDen_ne_zero (R.num_ne_zero (rNormFrac_m_ne_zero ϕ))) <|
    calc Z.num * (ϕ.xDen * R.num) = (-ϕ.xNum * R.den) * Z.den := Z.heq'
      _ = (-ϕ.xNum * (R.num * ϕ.rDen)) * Z.den := by rw [hR_eq]
      _ = ((-ϕ.xNum * ϕ.rDen) * Z.den) * R.num := by ring
      _ = ((C (E.a * E.b) * X * mestreH * mestreN) * Z.den) * (ϕ.xDen * R.num) := by
          dsimp only [ϕ, mestreMorphism₁, mestreXNum₁, mestreXDen₁, mestreRDen₁]
          simp only [Polynomial.C_mul, Polynomial.C_pow]; ring

/-- **Lemma 7.3 (unramifiedness of `ϕ₁`)**: For `p ∤ 2 a b (4 a³ + 27 b²)` and any affine point
`pt = (t₀, w₀)` on `C_{d₀}` with `w₀ ≠ 0`, `ϕ₁` is unramified at `pt` if and only if
`2 t₀² + 1 ≠ 0` in `𝔽_p`. -/
theorem mestreMorphism₁_isUnramifiedAt_iff
    {p : ℕ} [Fact p.Prime] (hnd : ¬ ((p : ℤ) ∣ mestreBadConst E))
    (hp₁ : (mestreMorphism₁ E ha hb).HasGoodReductionAt p)
    {d₀ : ZMod p} (hd₀ : d₀ ≠ 0)
    (pt : HyperellipticAffinePoint ((mestreCurve E ha hb).g.map (Int.castRingHom (ZMod p))) d₀)
    (hw₀ : pt.w ≠ 0) :
    (mestreMorphism₁ E ha hb).IsUnramifiedAt hp₁ hd₀ pt ↔ 2 * pt.t ^ 2 + 1 ≠ 0 := by
  obtain ⟨hp2, _, hpa, hpb⟩ := elliptic_hasGoodReductionAt_of_not_dvd_mestreBadConst Fact.out hnd
  have h2p := two_ne_zero_zmod hp2.ne'
  have hap := zmod_int_ne_zero_of_not_dvd hpa
  have hbp := zmod_int_ne_zero_of_not_dvd hpb
  have hH_ne : pt.t ^ 2 + 1 ≠ 0 := fun hH0 => by
    have hpt_eq : d₀ * pt.w ^ 2 = ((mestreG E).map (Int.castRingHom (ZMod p))).eval pt.t := pt.eq
    rw [mestreG_map_eval_eq_zero_of_mestreH_eval_eq_zero E (by simpa [mestreH] using hH0)] at hpt_eq
    exact (mul_eq_zero.mp hpt_eq).elim hd₀ (fun h => hw₀ (sq_eq_zero_iff.mp h))
  have hxDen_eval : ((mestreMorphism₁ E ha hb).xDenK (ZMod p)).eval pt.t = (E.a : ZMod p) * pt.t ^ 2 * (pt.t ^ 2 + 1) := by
    change ((mestreXDen₁ E).map (Int.castRingHom (ZMod p))).eval pt.t = _; dsimp only [mestreXDen₁, mestreH]; simp
  by_cases ht0 : pt.t = 0
  · have hxd0 : ((mestreMorphism₁ E ha hb).xDenK (ZMod p)).eval pt.t = 0 := by rw [hxDen_eval, ht0]; ring
    rw [isUnramifiedAt_iff_case3 (mestreMorphism₁ E ha hb) hp₁ hd₀ pt hw₀ hxd0]
    refine iff_of_true ?_ (by rw [ht0]; simp)
    let Z := zNormFrac (mestreMorphism₁ E ha hb)
    have hZd_ne := (zNormFrac_eval_of_xDen_eq_zero (Crv := mestreCurve E ha hb) (mestreMorphism₁ E ha hb) hp₁ (ZMod p) hxd0).2
    have hZeq : Z.num.map (Int.castRingHom (ZMod p)) = X * (C ((E.a : ZMod p) * (E.b : ZMod p)) *
        mestreH.map (Int.castRingHom (ZMod p)) * mestreN.map (Int.castRingHom (ZMod p)) * Z.den.map (Int.castRingHom (ZMod p))) := by
      have h := congrArg (Polynomial.map (Int.castRingHom (ZMod p))) (mestre_zNormFrac_num_eq_mul_den E ha hb)
      simp only [Polynomial.map_mul, map_C_intCast, Polynomial.map_X, Int.cast_mul] at h; rw [h]; ring
    have hderiv := congrArg (fun q : Polynomial (ZMod p) => q.derivative.eval pt.t) hZeq
    rw [derivative_mul, derivative_X, one_mul, eval_add, eval_mul (p := X), eval_X, ht0, zero_mul, add_zero] at hderiv
    rw [ht0, hderiv]; rw [ht0] at hZd_ne
    simp only [eval_mul, eval_C, mestreH, mestreN, Polynomial.map_add, Polynomial.map_pow,
      Polynomial.map_X, Polynomial.map_one, eval_add, eval_pow, eval_X, eval_one, ne_eq,
      zero_pow two_ne_zero, zero_pow (by decide : 4 ≠ 0), zero_add, mul_one]
    exact mul_ne_zero (mul_ne_zero hap hbp) hZd_ne
  · have hxd_ne : ((mestreMorphism₁ E ha hb).xDenK (ZMod p)).eval pt.t ≠ 0 := by
      rw [hxDen_eval]; exact mul_ne_zero (mul_ne_zero hap (pow_ne_zero 2 ht0)) hH_ne
    rw [isUnramifiedAt_iff_case1 (mestreMorphism₁ E ha hb) hp₁ hd₀ pt hw₀ hxd_ne (mestre_rNormFrac_num_one E ha hb hp₁ pt.t)]
    have hwronsk_int : (mestreXNum₁ E).derivative * mestreXDen₁ E - mestreXNum₁ E * (mestreXDen₁ E).derivative =
        C (2 * E.a * E.b) * X * (2 * X ^ 2 + 1) := by
      dsimp only [mestreXNum₁, mestreXDen₁, mestreN, mestreH]
      simp only [derivative_add, derivative_mul, derivative_neg, derivative_C, derivative_X_pow, derivative_one,
        Nat.cast_ofNat, zero_mul, neg_zero, zero_add, add_zero, Polynomial.C_mul, Polynomial.C_ofNat]; ring
    have hwronsk := congrArg (fun q : Polynomial ℤ => (q.map (Int.castRingHom (ZMod p))).eval pt.t) hwronsk_int
    simp only [Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_add, Polynomial.map_pow,
      map_C_intCast, Polynomial.map_X, Polynomial.map_ofNat, Polynomial.map_one, eval_sub, eval_mul,
      eval_add, eval_pow, eval_C, eval_X, eval_ofNat, eval_one, Int.cast_mul, Int.cast_ofNat,
      ← Polynomial.derivative_map] at hwronsk
    change ((mestreMorphism₁ E ha hb).xNumK (ZMod p)).derivative.eval pt.t * ((mestreMorphism₁ E ha hb).xDenK (ZMod p)).eval pt.t -
      ((mestreMorphism₁ E ha hb).xNumK (ZMod p)).eval pt.t * ((mestreMorphism₁ E ha hb).xDenK (ZMod p)).derivative.eval pt.t =
      2 * (E.a : ZMod p) * (E.b : ZMod p) * pt.t * (2 * pt.t ^ 2 + 1) at hwronsk
    rw [hwronsk, ne_eq, mul_eq_zero]
    simp [mul_ne_zero (mul_ne_zero (mul_ne_zero h2p hap) hbp) ht0]

end Unramifiedness

end MestreMorphisms

/-! ## Section 7.1 (Part 3): Lemma 7.4 (`(H2)` and `(H3)`) -/

section Lemma74

/-- Over an algebraically closed field of characteristic `≠ 2`, multiplication by `2` is
surjective on any short Weierstrass elliptic curve `E`. -/
theorem elliptic_twist_one_two_nsmul_surjective {k : Type*} [Field k] [IsAlgClosed k]
    (E : EllipticModelℤ) (h2 : (2 : k) ≠ 0)
    (hΔ : (4 * (E.a : k) ^ 3 + 27 * (E.b : k) ^ 2) ≠ 0) :
    Function.Surjective (fun Q : (E.twistCurve (1 : k)).toAffine.Point => (2 : ℕ) • Q) := by
  let W := (E.twistCurve (1 : k)).toAffine
  rintro (_ | ⟨x₀, y₀, h₀⟩)
  · exact ⟨0, smul_zero 2⟩
  · let a : k := E.a; let b : k := E.b
    have ⟨ha₁, ha₂, ha₃, ha₄, ha₆⟩ : W.a₁ = 0 ∧ W.a₂ = 0 ∧ W.a₃ = 0 ∧ W.a₄ = a ∧ W.a₆ = b := by
      simp [W, EllipticModelℤ.toWeierstrassCurve, a, b]
    let f₂ : k[X] := X ^ 4 - C (4 * x₀) * X ^ 3 - C (2 * a) * X ^ 2 -
      C (8 * b + 4 * a * x₀) * X + C (a ^ 2 - 4 * b * x₀)
    have hf₂_deg : f₂.degree ≠ 0 := by
      have hm_deg : f₂.natDegree = 4 := natDegree_eq_of_le_of_coeff_ne_zero (by dsimp only [f₂]; compute_degree!)
        (by dsimp only [f₂]; simp only [coeff_add, coeff_sub, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C]; norm_num)
      rw [Polynomial.degree_eq_natDegree (Polynomial.ne_zero_of_natDegree_gt (by omega : 0 < f₂.natDegree)), hm_deg]; decide
    obtain ⟨X₀, hX₀⟩ := IsAlgClosed.exists_root f₂ hf₂_deg
    have hf₂_eval : (3 * X₀ ^ 2 + a) ^ 2 - 4 * (2 * X₀ + x₀) * (X₀ ^ 3 + a * X₀ + b) = 0 := by
      have hev : f₂.eval X₀ = 0 := hX₀
      dsimp only [f₂] at hev; simp only [eval_add, eval_sub, eval_mul, eval_pow, eval_C, eval_X] at hev; linear_combination hev
    obtain ⟨Y₀, hY₀_pow⟩ := IsAlgClosed.exists_pow_nat_eq (X₀ ^ 3 + a * X₀ + b) two_pos
    have hY₀_sq : Y₀ ^ 2 = X₀ ^ 3 + a * X₀ + b := by simpa using hY₀_pow
    have hY₀_ne : Y₀ ≠ 0 := fun hY0 => by
      have hcub : X₀ ^ 3 + a * X₀ + b = 0 := by rw [← hY₀_sq, hY0]; norm_num
      rw [hcub, mul_zero, sub_zero, sq_eq_zero_iff] at hf₂_eval
      exact hΔ (by linear_combination 4 * a ^ 2 * hf₂_eval - 3 * (2 * a * X₀ - 3 * b) * (3 * hcub - X₀ * hf₂_eval))
    have hY_neg : Y₀ ≠ W.negY X₀ Y₀ := fun h => by
      rw [WeierstrassCurve.Affine.negY, ha₁, ha₃] at h
      exact hY₀_ne ((mul_eq_zero.mp (by linear_combination h)).resolve_left h2)
    have hnsQ : W.Nonsingular X₀ Y₀ := by
      rw [WeierstrassCurve.Affine.nonsingular_iff']
      refine ⟨by rw [WeierstrassCurve.Affine.equation_iff, ha₁, ha₂, ha₃, ha₄, ha₆]; linear_combination hY₀_sq,
        Or.inr fun h => ?_⟩
      rw [ha₁, ha₃] at h; exact hY₀_ne ((mul_eq_zero.mp (by linear_combination h)).resolve_left h2)
    let Q := WeierstrassCurve.Affine.Point.some X₀ Y₀ hnsQ
    have h2Q_eq := WeierstrassCurve.Affine.Point.add_some (h₁ := hnsQ) (h₂ := hnsQ) (fun ⟨_, hy⟩ => hY_neg hy)
    have hslope : W.slope X₀ X₀ Y₀ Y₀ = (3 * X₀ ^ 2 + a) / (2 * Y₀) := by
      rw [WeierstrassCurve.Affine.slope_of_Y_ne rfl hY_neg, WeierstrassCurve.Affine.negY, ha₁, ha₂, ha₃, ha₄]; ring
    have haddX : W.addX X₀ X₀ (W.slope X₀ X₀ Y₀ Y₀) = x₀ := by
      rw [WeierstrassCurve.Affine.addX, hslope, ha₁, ha₂]
      field_simp [mul_ne_zero h2 hY₀_ne]
      linear_combination (by rw [hY₀_sq]; exact hf₂_eval : (3 * X₀ ^ 2 + a) ^ 2 - 4 * (2 * X₀ + x₀) * Y₀ ^ 2 = 0)
    let y₁ : k := W.addY X₀ X₀ Y₀ (W.slope X₀ X₀ Y₀ Y₀)
    have hy₁_eq_or : y₁ = y₀ ∨ y₁ = -y₀ := by
      have hns_2Q := WeierstrassCurve.Affine.nonsingular_add hnsQ hnsQ (fun ⟨_, hy⟩ => hY_neg hy)
      change W.Nonsingular (W.addX X₀ X₀ (W.slope X₀ X₀ Y₀ Y₀)) y₁ at hns_2Q
      rw [haddX] at hns_2Q
      have heq1 := hns_2Q.left; have heq0 := h₀.left
      rw [WeierstrassCurve.Affine.equation_iff, ha₁, ha₂, ha₃, ha₄, ha₆] at heq1 heq0
      exact sq_eq_sq_iff_eq_or_eq_neg.mp (by linear_combination heq1 - heq0)
    rcases hy₁_eq_or with hy1 | hy1
    · refine ⟨Q, ?_⟩; change (2 : ℕ) • Q = _; rw [two_smul, h2Q_eq]
      have hx_eq : W.addX X₀ X₀ (W.slope X₀ X₀ Y₀ Y₀) = x₀ := haddX
      have hy_eq : W.addY X₀ X₀ Y₀ (W.slope X₀ X₀ Y₀ Y₀) = y₀ := hy1; congr 1
    · refine ⟨-Q, ?_⟩; change (2 : ℕ) • (-Q) = _; rw [smul_neg, two_smul, h2Q_eq, Point.neg_some]
      have hx_eq : W.addX X₀ X₀ (W.slope X₀ X₀ Y₀ Y₀) = x₀ := haddX
      have hy_eq : W.negY (W.addX X₀ X₀ (W.slope X₀ X₀ Y₀ Y₀)) y₁ = y₀ := by
        rw [WeierstrassCurve.Affine.negY, ha₁, ha₃, hy1]; ring
      congr 1

section KernelTwoTorsion

variable {k : Type*} [Field k]

private lemma split_cubic_of_isAlgClosed [IsAlgClosed k] (a b : k) :
    ∃ e₁ e₂ e₃ : k,
      X ^ 3 + C a * X + C b = (X - C e₁) * (X - C e₂) * (X - C e₃) ∧
      e₁ ^ 3 + a * e₁ + b = 0 ∧ e₂ ^ 3 + a * e₂ + b = 0 ∧ e₃ ^ 3 + a * e₃ + b = 0 ∧
      e₁ + e₂ + e₃ = 0 ∧ e₁ * e₂ + e₁ * e₃ + e₂ * e₃ = a ∧ e₁ * e₂ * e₃ = -b := by
  let f : k[X] := X ^ 3 + C a * X + C b
  have hf_deg : f.degree ≠ 0 := by
    have hnat : f.natDegree = 3 := natDegree_eq_of_le_of_coeff_ne_zero (by dsimp only [f]; compute_degree!)
      (by dsimp only [f]; simp only [coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C]; norm_num)
    rw [Polynomial.degree_eq_natDegree (Polynomial.ne_zero_of_natDegree_gt (by omega : 0 < f.natDegree)), hnat]; decide
  obtain ⟨e₁, he₁⟩ := IsAlgClosed.exists_root f hf_deg
  have he₁' : e₁ ^ 3 + a * e₁ + b = 0 := by simpa [f] using he₁
  let q : k[X] := X ^ 2 + C e₁ * X + C (e₁ ^ 2 + a)
  have hf_fact : f = (X - C e₁) * q := by
    have hb_eq : C b = C (-e₁ ^ 3 - a * e₁) := congrArg C (by linear_combination he₁')
    dsimp only [f, q]; rw [hb_eq]; simp only [Polynomial.C_add, Polynomial.C_sub, Polynomial.C_neg, Polynomial.C_pow, Polynomial.C_mul]; ring
  have hq_deg : q.degree ≠ 0 := by
    have hnat : q.natDegree = 2 := natDegree_eq_of_le_of_coeff_ne_zero (by dsimp only [q]; compute_degree!)
      (by dsimp only [q]; simp only [coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C]; norm_num)
    rw [Polynomial.degree_eq_natDegree (Polynomial.ne_zero_of_natDegree_gt (by omega : 0 < q.natDegree)), hnat]; decide
  obtain ⟨e₂, he₂⟩ := IsAlgClosed.exists_root q hq_deg
  have he₂' : e₂ ^ 2 + e₁ * e₂ + (e₁ ^ 2 + a) = 0 := by simpa [q] using he₂
  let e₃ : k := -(e₁ + e₂)
  have hq_fact : q = (X - C e₂) * (X - C e₃) := by
    have ha_eq : C (e₁ ^ 2 + a) = C (-(e₂ ^ 2 + e₁ * e₂)) := congrArg C (by linear_combination he₂')
    dsimp only [q, e₃]; rw [ha_eq]; simp only [Polynomial.C_neg, Polynomial.C_add, Polynomial.C_mul, Polynomial.C_pow]; ring
  have hsplit : X ^ 3 + C a * X + C b = (X - C e₁) * (X - C e₂) * (X - C e₃) := by
    change f = _; rw [hf_fact, hq_fact, mul_assoc]
  exact ⟨e₁, e₂, e₃, hsplit, he₁', by simpa using congrArg (eval e₂) hsplit, by simpa using congrArg (eval e₃) hsplit,
    by dsimp only [e₃]; ring, by dsimp only [e₃]; linear_combination -he₂',
    by have h0 := congrArg (eval 0) hsplit; simp at h0; linear_combination h0⟩

private lemma roots_distinct_of_cubic_discr {a b e₁ e₂ e₃ : k}
    (hΔ : 4 * a ^ 3 + 27 * b ^ 2 ≠ 0)
    (hsum : e₁ + e₂ + e₃ = 0) (hsym : e₁ * e₂ + e₁ * e₃ + e₂ * e₃ = a) (hprod : e₁ * e₂ * e₃ = -b) :
    e₁ ≠ e₂ ∧ e₁ ≠ e₃ ∧ e₂ ≠ e₃ := by
  have hdisc : (e₁ - e₂) ^ 2 * (e₁ - e₃) ^ 2 * (e₂ - e₃) ^ 2 = -(4 * a ^ 3 + 27 * b ^ 2) := by
    rw [← hsym, show b = -(e₁ * e₂ * e₃) by linear_combination hprod, show e₃ = -(e₁ + e₂) by linear_combination hsum]; ring
  refine ⟨fun h => hΔ ?_, fun h => hΔ ?_, fun h => hΔ ?_⟩ <;>
  · have hz : -(4 * a ^ 3 + 27 * b ^ 2) = 0 := by rw [← hdisc, h]; ring
    linear_combination -hz

section MestreNMFactorization

variable (E : EllipticModelℤ)

/-- Polynomial `n(e, t) = (b + a e) t⁴ + (b + a e) t² + b`. -/
private noncomputable def mestreNPoly (e : k) : k[X] :=
  C ((E.b : k) + (E.a : k) * e) * X ^ 4 + C ((E.b : k) + (E.a : k) * e) * X ^ 2 + C (E.b : k)

/-- Polynomial `m(e, t) = b t⁴ + (b + a e) t² + (b + a e)`. -/
private noncomputable def mestreMPoly (e : k) : k[X] :=
  C (E.b : k) * X ^ 4 + C ((E.b : k) + (E.a : k) * e) * X ^ 2 + C ((E.b : k) + (E.a : k) * e)

private lemma mestre_b_add_a_mul_ne_zero (_ha : (E.a : k) ≠ 0) (hb : (E.b : k) ≠ 0) {e : k}
    (he : e ^ 3 + (E.a : k) * e + (E.b : k) = 0) :
    (E.b : k) + (E.a : k) * e ≠ 0 := fun h0 => by
  have hae : (E.a : k) * e = -(E.b : k) := by linear_combination h0
  have hb3 : -((E.b : k) ^ 3) = 0 := by
    calc -((E.b : k) ^ 3) = (-(E.b : k)) ^ 3 + (E.a : k) ^ 3 * (-(E.b : k)) + (E.a : k) ^ 3 * (E.b : k) := by ring
      _ = ((E.a : k) * e) ^ 3 + (E.a : k) ^ 3 * ((E.a : k) * e) + (E.a : k) ^ 3 * (E.b : k) := by rw [hae]
      _ = (E.a : k) ^ 3 * (e ^ 3 + (E.a : k) * e + (E.b : k)) := by ring
      _ = 0 := by rw [he, mul_zero]
  exact pow_ne_zero 3 hb (neg_eq_zero.mp hb3)

private lemma mestreNPoly_natDegree {e : k} (hbae : (E.b : k) + (E.a : k) * e ≠ 0) :
    (mestreNPoly E e).natDegree = 4 := by
  dsimp only [mestreNPoly]
  have h1 : (C ((E.b : k) + (E.a : k) * e) * X ^ 4 : k[X]).natDegree = 4 := by
    rw [natDegree_C_mul hbae, natDegree_X_pow]
  have h2 : (C ((E.b : k) + (E.a : k) * e) * X ^ 2 + C (E.b : k) : k[X]).natDegree < 4 :=
    (by compute_degree! : (C ((E.b : k) + (E.a : k) * e) * X ^ 2 + C (E.b : k) : k[X]).natDegree ≤ 2).trans_lt
      (by decide)
  rw [add_assoc, natDegree_add_eq_left_of_natDegree_lt (by rw [h1]; exact h2), h1]

private lemma mestreNPoly_ne_C_mul_mestreMPoly (ha : (E.a : k) ≠ 0) (_hb : (E.b : k) ≠ 0)
    {eᵢ eⱼ : k} (hprod : eᵢ ≠ 0) (lam : k) :
    mestreNPoly E eᵢ ≠ C lam * mestreMPoly E eⱼ := fun heq => by
  have hc0 := congrArg (fun p : k[X] => p.coeff 0) heq
  have hc2 := congrArg (fun p : k[X] => p.coeff 2) heq
  dsimp only [mestreNPoly, mestreMPoly] at hc0 hc2
  simp only [coeff_add, coeff_C_mul, coeff_X_pow, coeff_C, mul_ite, mul_one, mul_zero] at hc0 hc2
  norm_num at hc0 hc2
  exact (mul_eq_zero.mp (by linear_combination hc2 - hc0 : (E.a : k) * eᵢ = 0)).elim ha hprod

private lemma mestreG_eq_prod_YZ {e₁ e₂ e₃ : k} (hsum : e₁ + e₂ + e₃ = 0)
    (hsym : e₁ * e₂ + e₁ * e₃ + e₂ * e₃ = (E.a : k)) (hprod : e₁ * e₂ * e₃ = -(E.b : k))
    {P₁ P₂ P₃ Z : k[X]}
    (hP₁ : P₁ = C (E.b : k) * mestreN.map (Int.castRingHom k) + C ((E.a : k) * e₁) * Z)
    (hP₂ : P₂ = C (E.b : k) * mestreN.map (Int.castRingHom k) + C ((E.a : k) * e₂) * Z)
    (hP₃ : P₃ = C (E.b : k) * mestreN.map (Int.castRingHom k) + C ((E.a : k) * e₃) * Z)
    (hZ : Z ^ 2 * (mestreN.map (Int.castRingHom k) - Z) =
      (X : k[X]) ^ 4 * (mestreH.map (Int.castRingHom k)) ^ 2) :
    (mestreG E).map (Int.castRingHom k) =
      C (-(E.a : k)) * mestreH.map (Int.castRingHom k) * (P₁ * P₂ * P₃) := by
  let Y := mestreN.map (Int.castRingHom k)
  have hprodP : P₁ * P₂ * P₃ = C (E.b : k) * (mestreQ E).map (Int.castRingHom k) := by
    rw [hP₁, hP₂, hP₃]
    have hexp :
        (C (E.b : k) * Y + C ((E.a : k) * e₁) * Z) *
          (C (E.b : k) * Y + C ((E.a : k) * e₂) * Z) *
          (C (E.b : k) * Y + C ((E.a : k) * e₃) * Z) =
        C ((E.b : k) ^ 3) * Y ^ 3 +
          C ((E.b : k) ^ 2 * (E.a : k) * (e₁ + e₂ + e₃)) * Y ^ 2 * Z +
          C ((E.b : k) * (E.a : k) ^ 2 * (e₁ * e₂ + e₁ * e₃ + e₂ * e₃)) * Y * Z ^ 2 +
          C ((E.a : k) ^ 3 * (e₁ * e₂ * e₃)) * Z ^ 3 := by
      simp only [Polynomial.C_add, Polynomial.C_mul, Polynomial.C_pow]; ring
    rw [hexp, hsum, mul_zero, map_zero, zero_mul, zero_mul, add_zero, hsym, hprod]
    calc C ((E.b : k) ^ 3) * Y ^ 3 +
          C ((E.b : k) * (E.a : k) ^ 2 * (E.a : k)) * Y * Z ^ 2 +
          C ((E.a : k) ^ 3 * -(E.b : k)) * Z ^ 3
        = C (E.b : k) * (C ((E.b : k) ^ 2) * Y ^ 3 + C ((E.a : k) ^ 3) * (Z ^ 2 * (Y - Z))) := by
          simp only [Polynomial.C_mul, Polynomial.C_pow, Polynomial.C_neg]; ring
      _ = C (E.b : k) * (mestreQ E).map (Int.castRingHom k) := by
          rw [hZ]; dsimp only [mestreQ, Y]
          simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, map_C_intCast,
            Polynomial.map_X, Int.cast_pow, mul_assoc]
  rw [mestreG_eq, Polynomial.map_mul, Polynomial.map_mul, map_C_intCast,
    Int.cast_mul, Int.cast_neg,
    show C (-(E.a : k) * (E.b : k)) * mestreH.map (Int.castRingHom k) *
        (mestreQ E).map (Int.castRingHom k) =
      C (-(E.a : k)) * mestreH.map (Int.castRingHom k) *
        (C (E.b : k) * (mestreQ E).map (Int.castRingHom k)) by
      simp only [Polynomial.C_neg, Polynomial.C_mul]; ring,
    ← hprodP]

private lemma mestreG_eq_prod_nPoly {e₁ e₂ e₃ : k} (hsum : e₁ + e₂ + e₃ = 0)
    (hsym : e₁ * e₂ + e₁ * e₃ + e₂ * e₃ = (E.a : k)) (hprod : e₁ * e₂ * e₃ = -(E.b : k)) :
    (mestreG E).map (Int.castRingHom k) =
      C (-(E.a : k)) * mestreH.map (Int.castRingHom k) *
        (mestreNPoly E e₁ * mestreNPoly E e₂ * mestreNPoly E e₃) := by
  have hn : ∀ e : k, mestreNPoly E e = C (E.b : k) * mestreN.map (Int.castRingHom k) +
      C ((E.a : k) * e) * ((X : k[X]) ^ 2 * mestreH.map (Int.castRingHom k)) := fun e => by
    dsimp only [mestreNPoly, mestreN, mestreH]
    simp only [Polynomial.map_add, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_one,
      Polynomial.C_add, Polynomial.C_mul]; ring
  have hsub : mestreN.map (Int.castRingHom k) - X ^ 2 * mestreH.map (Int.castRingHom k) = 1 := by
    simpa using congrArg (Polynomial.map (Int.castRingHom k)) mestreN_sub_X_sq_mul_mestreH
  exact mestreG_eq_prod_YZ E hsum hsym hprod (hn e₁) (hn e₂) (hn e₃) (by rw [hsub, mul_one]; ring)

private lemma mestreG_eq_prod_mPoly {e₁ e₂ e₃ : k} (hsum : e₁ + e₂ + e₃ = 0)
    (hsym : e₁ * e₂ + e₁ * e₃ + e₂ * e₃ = (E.a : k)) (hprod : e₁ * e₂ * e₃ = -(E.b : k)) :
    (mestreG E).map (Int.castRingHom k) =
      C (-(E.a : k)) * mestreH.map (Int.castRingHom k) *
        (mestreMPoly E e₁ * mestreMPoly E e₂ * mestreMPoly E e₃) := by
  have hm : ∀ e : k, mestreMPoly E e = C (E.b : k) * mestreN.map (Int.castRingHom k) +
      C ((E.a : k) * e) * mestreH.map (Int.castRingHom k) := fun e => by
    dsimp only [mestreMPoly, mestreN, mestreH]
    simp only [Polynomial.map_add, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_one,
      Polynomial.C_add, Polynomial.C_mul]; ring
  have hsub : mestreN.map (Int.castRingHom k) - mestreH.map (Int.castRingHom k) = X ^ 4 := by
    have h0 : mestreN - mestreH = X ^ 4 := by dsimp only [mestreN, mestreH]; ring
    simpa using congrArg (Polynomial.map (Int.castRingHom k)) h0
  exact mestreG_eq_prod_YZ E hsum hsym hprod (hm e₁) (hm e₂) (hm e₃) (by rw [hsub]; ring)

end MestreNMFactorization

private lemma squarefree_and_isCoprime_of_squarefree_mul {A B : k[X]}
    (hAB : Squarefree (A * B)) : Squarefree A ∧ Squarefree B ∧ IsCoprime A B :=
  ⟨hAB.of_mul_left, hAB.of_mul_right, EuclideanDomain.isCoprime_of_dvd
    (fun ⟨hA, _⟩ => left_ne_zero_of_mul hAB.ne_zero hA)
    (fun z hz _ hzdA hzdB => hz (hAB z (mul_dvd_mul hzdA hzdB)))⟩

private lemma not_isSquare_mul_of_squarefree_ne_C_mul
    {A B : k[X]} (hA_sqf : Squarefree A) (hB_sqf : Squarefree B)
    (_hA_deg : 1 ≤ A.natDegree) (hne : ∀ lam : k, A ≠ C lam * B) :
    ¬ IsSquare (algebraMap k[X] (RatFunc k) (A * B)) := by
  intro hsq
  let d := EuclideanDomain.gcd A B
  have hdA : d ∣ A := EuclideanDomain.gcd_dvd_left A B; have hdB : d ∣ B := EuclideanDomain.gcd_dvd_right A B
  obtain ⟨u, hu⟩ := hdA; obtain ⟨v, hv⟩ := hdB
  have hd0 : d ≠ 0 := fun hd_zero => hA_sqf.ne_zero (by rw [hu, hd_zero, zero_mul])
  have hv0 : v ≠ 0 := fun hv_zero => hB_sqf.ne_zero (by rw [hv, hv_zero, mul_zero])
  have hcop_uv : IsCoprime u v := ⟨EuclideanDomain.gcdA A B, EuclideanDomain.gcdB A B, by
    refine (mul_left_cancel₀ hd0 ?_).symm
    calc d * 1 = A * EuclideanDomain.gcdA A B + B * EuclideanDomain.gcdB A B := by rw [mul_one]; exact EuclideanDomain.gcd_eq_gcd_ab A B
      _ = (d * u) * EuclideanDomain.gcdA A B + (d * v) * EuclideanDomain.gcdB A B := by rw [← hu, ← hv]
      _ = d * (EuclideanDomain.gcdA A B * u + EuclideanDomain.gcdB A B * v) := by ring⟩
  have hu_sqf : Squarefree u := by rw [hu] at hA_sqf; exact hA_sqf.of_mul_right
  have hv_sqf : Squarefree v := by rw [hv] at hB_sqf; exact hB_sqf.of_mul_right
  have hsq_uv : IsSquare (algebraMap k[X] (RatFunc k) (u * v)) := by
    rcases hsq with ⟨z, hz⟩; refine ⟨z / algebraMap k[X] (RatFunc k) d, ?_⟩
    rw [show A * B = d ^ 2 * (u * v) by rw [hu, hv]; ring, map_mul, map_pow] at hz
    field_simp [RatFunc.algebraMap_ne_zero hd0]; linear_combination hz
  have hu_deg0 : u.natDegree = 0 := by
    by_contra hu_ne0; exact not_isSquare_ratFunc_of_factor_mul hu_sqf (Nat.pos_of_ne_zero hu_ne0) hcop_uv hsq_uv
  have hv_deg0 : v.natDegree = 0 := by
    by_contra hv_ne0; exact not_isSquare_ratFunc_of_factor_mul hv_sqf (Nat.pos_of_ne_zero hv_ne0) hcop_uv.symm (by simpa only [mul_comm u v] using hsq_uv)
  have hu_C := eq_C_of_natDegree_eq_zero hu_deg0; have hv_C := eq_C_of_natDegree_eq_zero hv_deg0
  have hcv : v.coeff 0 ≠ 0 := fun hc => hv0 (by rw [hv_C, hc, map_zero])
  let c₁ := u.coeff 0; let c₂ := v.coeff 0
  apply hne (c₁ / c₂)
  calc A = d * u := hu
    _ = C (c₁ / c₂) * (d * v) := by
        rw [hu_C, hv_C, show C c₁ = C (c₁ / c₂) * C c₂ by rw [← C_mul, div_mul_cancel₀ _ hcv]]; ring
    _ = C (c₁ / c₂) * B := by rw [← hv]

private lemma isSquare_hyperelliptic_div_sq_iff {K F : Type*} [Field K] [Field F]
    [Algebra (RatFunc K) F] {x y : RatFunc K} (hy : y ≠ 0) :
    IsSquare (algebraMap (RatFunc K) F (x / y ^ 2)) ↔ IsSquare (algebraMap (RatFunc K) F x) := by
  have hy' : algebraMap (RatFunc K) F y ≠ 0 := by simpa using (algebraMap (RatFunc K) F).injective.ne hy
  rw [map_div₀, map_pow]
  exact ⟨fun ⟨z, hz⟩ => ⟨z * algebraMap (RatFunc K) F y, by rw [div_eq_iff (pow_ne_zero 2 hy')] at hz; linear_combination hz⟩,
    fun ⟨z, hz⟩ => ⟨z / algebraMap (RatFunc K) F y, by rw [hz]; ring⟩⟩

private lemma mestrePullback_twoTorsion_check [IsAlgClosed k]
    (E : EllipticModelℤ) (ha : E.a ≠ 0) (hb : E.b ≠ 0) (hbad : (mestreBadConst E : k) ≠ 0)
    [Fact (Irreducible (twistCurvePoly k ((mestreCurve E ha hb).g.map (Int.castRingHom k)) (1 : k)))]
    [(E.twistCurve (1 : k)).IsElliptic] :
    let W := (E.twistCurve (1 : k)).toAffine
    let _F := HyperellipticField k ((mestreCurve E ha hb).g.map (Int.castRingHom k)) (1 : k)
    have hF := HyperellipticField.isFunctionField
      (K := k) (gK := (mestreCurve E ha hb).g.map (Int.castRingHom k)) (d := (1 : k))
    let φ₁ := mestrePullback₁ k E ha hb hbad 1 one_ne_zero
    let φ₂ := mestrePullback₂ k E ha hb hbad 1 one_ne_zero
    (∀ T : W.Point, T ≠ 0 → (2 : ℕ) • T = 0 → pointPullback W hF φ₁ T ≠ 0) ∧
    (∀ T₁ T₂ : W.Point, T₁ ≠ 0 → T₂ ≠ 0 → (2 : ℕ) • T₁ = 0 → (2 : ℕ) • T₂ = 0 →
      pointPullback W hF φ₁ T₁ ≠ pointPullback W hF φ₂ T₂) := by
  intro W F hF φ₁ φ₂
  obtain ⟨h2k, haK, hbK, hΔ⟩ := (mestreBadConst_map_ne_zero_iff E).mp hbad
  have hg_sqf_c : Squarefree ((mestreCurve E ha hb).g.map (Int.castRingHom k)) := by
    rw [mestreCurve_g]
    exact squarefree_mestreG_map E hbad
  have hg_deg_c : 0 < ((mestreCurve E ha hb).g.map (Int.castRingHom k)).natDegree := by
    rw [mestreCurve_g, (mestreG_map_natDegree_and_lc E haK hbK).1]
    decide
  have hg_sqf : Squarefree ((mestreG E).map (Int.castRingHom k)) :=
    squarefree_mestreG_map E hbad
  have hex : IsIntegrallyClosedIn k F :=
    HyperellipticField.isIntegrallyClosedIn h2k hg_sqf_c hg_deg_c one_ne_zero
  obtain ⟨e₁, e₂, e₃, hsplit, he₁, he₂, he₃, hsum, hsym, hprod⟩ :=
    split_cubic_of_isAlgClosed (E.a : k) (E.b : k)
  obtain ⟨_, _, _⟩ := roots_distinct_of_cubic_discr hΔ hsum hsym hprod
  have hgN := mestreG_eq_prod_nPoly E hsum hsym hprod
  have hgM := mestreG_eq_prod_mPoly E hsum hsym hprod
  have hH_sqf : Squarefree (mestreH.map (Int.castRingHom k)) := by
    rw [hgN] at hg_sqf
    exact (squarefree_and_isCoprime_of_squarefree_mul hg_sqf).1.of_mul_right
  have hperm : ∀ {P : k → k[X]} {e : k}, e = e₁ ∨ e = e₂ ∨ e = e₃ →
      ∃ eb ec : k, eb ∈ ({e₁, e₂, e₃} : Set k) ∧ ec ∈ ({e₁, e₂, e₃} : Set k) ∧
        P e₁ * P e₂ * P e₃ = P e * (P eb * P ec) := by
    rintro P e (rfl | rfl | rfl)
    · exact ⟨e₂, e₃, by simp, by simp, by ring⟩
    · exact ⟨e₁, e₃, by simp, by simp, by ring⟩
    · exact ⟨e₁, e₂, by simp, by simp, by ring⟩
  have hsqf_cop_of_fac : ∀ (P Q : k[X]), (mestreG E).map (Int.castRingHom k) =
      (mestreH.map (Int.castRingHom k) * P) * (C (-(E.a : k)) * Q) →
      Squarefree P ∧ IsCoprime (mestreH.map (Int.castRingHom k)) P := by
    intro P Q hg'
    have hs := hg_sqf
    rw [hg'] at hs
    have hs2 :=
      squarefree_and_isCoprime_of_squarefree_mul
        (squarefree_and_isCoprime_of_squarefree_mul hs).1
    exact ⟨hs2.2.1, hs2.2.2⟩
  have hn_props : ∀ e ∈ ({e₁, e₂, e₃} : Set k),
      Squarefree (mestreNPoly E e) ∧ 1 ≤ (mestreNPoly E e).natDegree ∧
      IsCoprime (mestreH.map (Int.castRingHom k)) (mestreNPoly E e) := by
    intro e he_mem
    have he_cub : e ^ 3 + (E.a : k) * e + (E.b : k) = 0 := by
      rcases he_mem with rfl | rfl | rfl <;> assumption
    have hdeg : 1 ≤ (mestreNPoly E e).natDegree := by
      rw [mestreNPoly_natDegree E (mestre_b_add_a_mul_ne_zero E haK hbK he_cub)]
      decide
    obtain ⟨eb, ec, _, _, hp⟩ := hperm (P := mestreNPoly E) (by simpa using he_mem)
    have hfac_n : (mestreG E).map (Int.castRingHom k) =
        (mestreH.map (Int.castRingHom k) * mestreNPoly E e) *
          (C (-(E.a : k)) * (mestreNPoly E eb * mestreNPoly E ec)) := by
      rw [hgN, hp]
      ring
    obtain ⟨hs, hc⟩ :=
      hsqf_cop_of_fac (mestreNPoly E e) (mestreNPoly E eb * mestreNPoly E ec) hfac_n
    exact ⟨hs, hdeg, hc⟩
  have hm_sqf : ∀ e ∈ ({e₁, e₂, e₃} : Set k),
      Squarefree (mestreMPoly E e) ∧
        IsCoprime (mestreH.map (Int.castRingHom k)) (mestreMPoly E e) := by
    intro e he_mem
    obtain ⟨eb, ec, _, _, hp⟩ := hperm (P := mestreMPoly E) (by simpa using he_mem)
    have hfac_m : (mestreG E).map (Int.castRingHom k) =
        (mestreH.map (Int.castRingHom k) * mestreMPoly E e) *
          (C (-(E.a : k)) * (mestreMPoly E eb * mestreMPoly E ec)) := by
      rw [hgM, hp]
      ring
    exact hsqf_cop_of_fac (mestreMPoly E e) (mestreMPoly E eb * mestreMPoly E ec) hfac_m
  have hT_root : ∀ T : W.Point, T ≠ 0 → (2 : ℕ) • T = 0 →
      ∃ e : k, (e = e₁ ∨ e = e₂ ∨ e = e₃) ∧
        ∃ hns : W.Nonsingular e 0, T = .some e 0 hns := by
    intro T hT0 h2T
    cases T with
    | zero => exact absurd rfl hT0
    | some x y hns =>
      have hy0 := twoTorsion_some_eq h2k E (1 : k) hns h2T
      subst hy0
      have heq := hns.left
      rw [WeierstrassCurve.Affine.equation_iff] at heq
      have hcub : x ^ 3 + (E.a : k) * x + (E.b : k) = 0 := by
        simp only [W, EllipticModelℤ.twistCurve] at heq
        linear_combination -heq
      have hev := (congrArg (eval x) hsplit).symm
      simp only [eval_add, eval_mul, eval_sub, eval_pow, eval_C, eval_X,
        hcub, mul_eq_zero, sub_eq_zero] at hev
      have hx_or : x = e₁ ∨ x = e₂ ∨ x = e₃ := by
        rcases hev with (h | h) | h <;> simp [h]
      exact ⟨x, hx_or, hns, rfl⟩
  have hnegY0 : ∀ x : k, W.negY x 0 = 0 := fun x => by
    simp [W, WeierstrassCurve.Affine.negY, EllipticModelℤ.toWeierstrassCurve]
  have hH_x : (RatFunc.X ^ 2 + 1 : RatFunc k) ≠ 0 := by
    simpa [mestreH, RatFunc.algebraMap_X] using
      RatFunc.algebraMap_ne_zero (mestreH_map_ne_zero k)
  have hCa : (RatFunc.C (E.a : k) : RatFunc k) ≠ 0 := by
    rw [← RatFunc.algebraMap_C]
    exact RatFunc.algebraMap_ne_zero (C_ne_zero.mpr haK)
  have hx1_sub : ∀ e : k, φ₁ W.genericX - algebraMap k F e = algebraMap (RatFunc k) F
      (algebraMap k[X] (RatFunc k)
          (-C (E.a : k) * mestreH.map (Int.castRingHom k) * mestreNPoly E e) /
        (algebraMap k[X] (RatFunc k)
          (C (E.a : k) * X * mestreH.map (Int.castRingHom k))) ^ 2) := by
    intro e
    dsimp only [φ₁, mestrePullback₁]
    rw [OddMorphismData.pullbackAlgHom_genericX,
      IsScalarTower.algebraMap_apply k (RatFunc k) F,
      RatFunc.algebraMap_eq_C, ← map_sub]
    congr 1
    rw [(twistXRat_one_eq_xRat k E ha hb 1).1]
    simp only [mestreNPoly, mestreN, mestreH, Polynomial.map_add, Polynomial.map_pow,
      Polynomial.map_X, Polynomial.map_one, map_add, map_mul, map_pow, map_neg,
      RatFunc.algebraMap_C, RatFunc.algebraMap_X, ← RatFunc.algebraMap_C (1 : k), map_one]
    field_simp [hCa, RatFunc.X_ne_zero, hH_x]
    ring
  have hx2_sub : ∀ e : k, φ₂ W.genericX - algebraMap k F e = algebraMap (RatFunc k) F
      (algebraMap k[X] (RatFunc k)
          (-C (E.a : k) * mestreH.map (Int.castRingHom k) * mestreMPoly E e) /
        (algebraMap k[X] (RatFunc k)
          (C (E.a : k) * mestreH.map (Int.castRingHom k))) ^ 2) := by
    intro e
    dsimp only [φ₂, mestrePullback₂]
    rw [OddMorphismData.pullbackAlgHom_genericX,
      IsScalarTower.algebraMap_apply k (RatFunc k) F,
      RatFunc.algebraMap_eq_C, ← map_sub]
    congr 1
    rw [(twistXRat_one_eq_xRat k E ha hb 1).2]
    simp only [mestreMPoly, mestreN, mestreH, Polynomial.map_add, Polynomial.map_pow,
      Polynomial.map_X, Polynomial.map_one, map_add, map_mul, map_pow, map_neg,
      RatFunc.algebraMap_C, RatFunc.algebraMap_X, ← RatFunc.algebraMap_C (1 : k), map_one]
    field_simp [hCa, hH_x]
    ring
  have hden1_ne :
      algebraMap k[X] (RatFunc k)
        (C (E.a : k) * X * mestreH.map (Int.castRingHom k)) ≠ 0 :=
    RatFunc.algebraMap_ne_zero
      (mul_ne_zero (mul_ne_zero (C_ne_zero.mpr haK) X_ne_zero) (mestreH_map_ne_zero k))
  have isSquare_ratFunc_mul_sq_iff :
      ∀ {x y : RatFunc k}, y ≠ 0 → (IsSquare (x * y ^ 2) ↔ IsSquare x) := by
    intro x y hy
    constructor
    · rintro ⟨z, hz⟩
      refine ⟨z / y, ?_⟩
      field_simp [hy]
      linear_combination hz
    · rintro ⟨z, hz⟩
      refine ⟨z * y, ?_⟩
      rw [hz]
      ring
  refine ⟨?_, ?_⟩
  · intro T hT0 h2T hpull
    obtain ⟨e, he_or, hns, rfl⟩ := hT_root T hT0 h2T
    rw [pointPullback_twoTorsion_eq_zero_iff_of_isAlgClosed W hF _ hex hns (hnegY0 e),
      hx1_sub e] at hpull
    obtain ⟨eb, ec, heb, _, hp⟩ := hperm (P := mestreNPoly E) he_or
    have hfac : (mestreCurve E ha hb).g.map (Int.castRingHom k) =
        (mestreH.map (Int.castRingHom k) * mestreNPoly E e) *
          (C (-(E.a : k)) * (mestreNPoly E eb * mestreNPoly E ec)) := by
      rw [mestreCurve_g, hgN, hp]
      ring
    have hg_fac := hg_sqf
    rw [← mestreCurve_g E ha hb, hfac] at hg_fac
    have hp_sqf : Squarefree (mestreH.map (Int.castRingHom k) * mestreNPoly E e) :=
      hg_fac.of_mul_left
    have hq_sqf : Squarefree (C (-(E.a : k)) * (mestreNPoly E eb * mestreNPoly E ec)) :=
      hg_fac.of_mul_right
    have hp_deg : 0 < (mestreH.map (Int.castRingHom k) * mestreNPoly E e).natDegree := by
      rw [natDegree_mul (mestreH_map_ne_zero k) (right_ne_zero_of_mul hp_sqf.ne_zero),
        mestreH_map_natDegree k]
      omega
    have hq_deg :
        0 < (C (-(E.a : k)) * (mestreNPoly E eb * mestreNPoly E ec)).natDegree := by
      have hbc0 := right_ne_zero_of_mul hq_sqf.ne_zero
      rw [natDegree_C_mul (neg_ne_zero.mpr haK),
        natDegree_mul (left_ne_zero_of_mul hbc0) (right_ne_zero_of_mul hbc0)]
      have hdeg_eb := (hn_props eb heb).2.1
      omega
    have hnum_eq :
        algebraMap k[X] (RatFunc k)
            (-C (E.a : k) * mestreH.map (Int.castRingHom k) * mestreNPoly E e) =
          RatFunc.C (-(E.a : k)) *
            algebraMap k[X] (RatFunc k)
              (mestreH.map (Int.castRingHom k) * mestreNPoly E e) := by
      rw [← RatFunc.algebraMap_C, ← map_mul]
      congr 1
      simp only [C_neg]
      ring
    rw [hnum_eq] at hpull
    exact not_isSquare_hyperelliptic_div_sq
      h2k (neg_ne_zero.mpr haK) one_ne_zero
      hg_sqf_c hg_deg_c hp_sqf hp_deg
      hq_sqf hq_deg hfac hden1_ne hpull
  · intro T₁ T₂ hT1 hT2 h2T1 h2T2 hpull
    obtain ⟨ei, hei_or, hns1, rfl⟩ := hT_root T₁ hT1 h2T1
    obtain ⟨ej, hej_or, hns2, rfl⟩ := hT_root T₂ hT2 h2T2
    rw [pointPullback_twoTorsion_eq_iff W hF φ₁ φ₂ hex
        hns1 (hnegY0 ei) hns2 (hnegY0 ej),
      hx1_sub ei, hx2_sub ej, ← map_mul] at hpull
    have hrat :
        (algebraMap k[X] (RatFunc k)
            (-C (E.a : k) * mestreH.map (Int.castRingHom k) * mestreNPoly E ei) /
          (algebraMap k[X] (RatFunc k)
            (C (E.a : k) * X * mestreH.map (Int.castRingHom k))) ^ 2) *
        (algebraMap k[X] (RatFunc k)
            (-C (E.a : k) * mestreH.map (Int.castRingHom k) * mestreMPoly E ej) /
          (algebraMap k[X] (RatFunc k)
            (C (E.a : k) * mestreH.map (Int.castRingHom k))) ^ 2) =
        algebraMap k[X] (RatFunc k) (mestreNPoly E ei * mestreMPoly E ej) /
          (algebraMap k[X] (RatFunc k)
            (C (E.a : k) * X * mestreH.map (Int.castRingHom k))) ^ 2 := by
      have ha_alg := RatFunc.algebraMap_ne_zero (C_ne_zero.mpr haK)
      have hH_alg := RatFunc.algebraMap_ne_zero (mestreH_map_ne_zero k)
      simp only [map_mul, map_neg] at hden1_ne ⊢
      field_simp [ha_alg, RatFunc.X_ne_zero, hH_alg]
    rw [hrat, isSquare_hyperelliptic_div_sq_iff hden1_ne,
      isSquare_algebraMap_hyperellipticField_iff h2k hg_sqf_c hg_deg_c one_ne_zero] at hpull
    have hei_mem : ei ∈ ({e₁, e₂, e₃} : Set k) := by simpa using hei_or
    have hej_mem : ej ∈ ({e₁, e₂, e₃} : Set k) := by simpa using hej_or
    rcases hpull with hsq1 | hsq2
    · obtain ⟨hni_sqf, hni_deg, _⟩ := hn_props ei hei_mem
      obtain ⟨hmj_sqf, _⟩ := hm_sqf ej hej_mem
      have hei0 : ei ≠ 0 := fun h0 => by
        have he_cub : ei ^ 3 + (E.a : k) * ei + (E.b : k) = 0 := by
          rcases hei_or with rfl | rfl | rfl <;> assumption
        rw [h0] at he_cub
        exact hbK (by linear_combination he_cub)
      exact not_isSquare_mul_of_squarefree_ne_C_mul hni_sqf hmj_sqf hni_deg
        (fun lam => mestreNPoly_ne_C_mul_mestreMPoly E haK hbK hei0 lam) hsq1
    · obtain ⟨_, _, hcop_Hi⟩ := hn_props ei hei_mem
      have hH_deg : 1 ≤ (mestreH.map (Int.castRingHom k)).natDegree := by
        rw [mestreH_map_natDegree k]
        decide
      obtain ⟨eb, ec, heb, hec, hp⟩ := hperm (P := mestreMPoly E) hej_or
      obtain ⟨_, hcop_Hb⟩ := hm_sqf eb heb
      obtain ⟨_, hcop_Hc⟩ := hm_sqf ec hec
      have hcop_const : IsCoprime (mestreH.map (Int.castRingHom k)) (C (-(E.a : k))) :=
        ⟨0, C (-(E.a : k))⁻¹, by
          rw [zero_mul, zero_add, ← C_mul, inv_mul_cancel₀ (neg_ne_zero.mpr haK), map_one]⟩
      have hcop := ((hcop_const.mul_right hcop_Hi).mul_right hcop_Hb).mul_right hcop_Hc
      have hmj_alg := RatFunc.algebraMap_ne_zero (hm_sqf ej hej_mem).1.ne_zero
      have heq_B : algebraMap k[X] (RatFunc k) (mestreNPoly E ei * mestreMPoly E ej) *
            (algebraMap k (RatFunc k) 1 *
              algebraMap k[X] (RatFunc k) ((mestreCurve E ha hb).g.map (Int.castRingHom k))) =
          algebraMap k[X] (RatFunc k) (mestreH.map (Int.castRingHom k) *
              (C (-(E.a : k)) * mestreNPoly E ei * mestreMPoly E eb * mestreMPoly E ec)) *
            (algebraMap k[X] (RatFunc k) (mestreMPoly E ej)) ^ 2 := by
        rw [mestreCurve_g, hgM, hp, map_one, one_mul]
        simp only [← map_mul, ← map_pow]
        congr 1
        simp only [C_neg]
        ring
      rw [heq_B, isSquare_ratFunc_mul_sq_iff hmj_alg] at hsq2
      exact not_isSquare_ratFunc_of_factor_mul hH_sqf hH_deg hcop hsq2

end KernelTwoTorsion

private lemma mestre_algebraicClosure_zmod_bad_ne_zero (E : EllipticModelℤ) {p : ℕ}
    [Fact p.Prime] (hnd : ¬ ((p : ℤ) ∣ mestreBadConst E)) :
    (mestreBadConst E : AlgebraicClosure (ZMod p)) ≠ 0 := by
  have hpz := mestreBadConst_zmod_ne_zero_of_not_dvd hnd
  rw [show (mestreBadConst E : AlgebraicClosure (ZMod p)) =
      algebraMap (ZMod p) (AlgebraicClosure (ZMod p)) (mestreBadConst E : ZMod p) by simp]
  simpa using (algebraMap (ZMod p) (AlgebraicClosure (ZMod p))).injective.ne hpz

section MestreGoodPrimeZMod

variable (E : EllipticModelℤ) (ha : E.a ≠ 0) (hb : E.b ≠ 0)
  {p : ℕ} [Fact p.Prime]

private lemma mestre_goodPrime_u_inj
    (hnd : ¬ ((p : ℤ) ∣ mestreBadConst E))
    [Fact (Irreducible (twistCurvePoly (AlgebraicClosure (ZMod p))
      ((mestreCurve E ha hb).g.map (Int.castRingHom (AlgebraicClosure (ZMod p))))
      (1 : AlgebraicClosure (ZMod p))))]
    [(E.twistCurve (1 : AlgebraicClosure (ZMod p))).IsElliptic]
    (l : Bool) {R : (E.twistCurve (1 : AlgebraicClosure (ZMod p))).toAffine.Point}
    (h4 : (4 : ℕ) • R = 0)
    (hpull : pointPullback (E.twistCurve (1 : AlgebraicClosure (ZMod p))).toAffine
      HyperellipticField.isFunctionField
      (if l then mestrePullback₁ (AlgebraicClosure (ZMod p)) E ha hb
          (mestre_algebraicClosure_zmod_bad_ne_zero E hnd) 1 one_ne_zero
        else mestrePullback₂ (AlgebraicClosure (ZMod p)) E ha hb
          (mestre_algebraicClosure_zmod_bad_ne_zero E hnd) 1 one_ne_zero) R = 0) :
    R = 0 := by
  let W := (E.twistCurve (1 : AlgebraicClosure (ZMod p))).toAffine
  have hF := HyperellipticField.isFunctionField (K := AlgebraicClosure (ZMod p))
    (gK := (mestreCurve E ha hb).g.map (Int.castRingHom (AlgebraicClosure (ZMod p))))
    (d := (1 : AlgebraicClosure (ZMod p)))
  have hbad := mestre_algebraicClosure_zmod_bad_ne_zero E hnd
  have htwo := (mestrePullback_twoTorsion_check E ha hb hbad).1
  have htwo_gen : ∀ T : W.Point, T ≠ 0 → (2 : ℕ) • T = 0 →
      pointPullback W hF (if l then mestrePullback₁ (AlgebraicClosure (ZMod p)) E ha hb hbad 1 one_ne_zero
        else mestrePullback₂ (AlgebraicClosure (ZMod p)) E ha hb hbad 1 one_ne_zero) T ≠ 0 := by
    intro T hT0 h2T
    cases l
    · simp only [Bool.false_eq_true, ite_false]
      let τ : Gal(HyperellipticField (AlgebraicClosure (ZMod p))
          ((mestreCurve E ha hb).g.map (Int.castRingHom (AlgebraicClosure (ZMod p)))) 1 /
          AlgebraicClosure (ZMod p)) := mestreTau (AlgebraicClosure (ZMod p)) E 1
      have hτ₁ := mestreTau_comp_pullback₁ (AlgebraicClosure (ZMod p)) E ha hb hbad 1 one_ne_zero
      have hτ₂ : (τ : HyperellipticField (AlgebraicClosure (ZMod p))
            ((mestreCurve E ha hb).g.map (Int.castRingHom (AlgebraicClosure (ZMod p)))) 1 →ₐ[
              AlgebraicClosure (ZMod p)]
            HyperellipticField (AlgebraicClosure (ZMod p))
              ((mestreCurve E ha hb).g.map (Int.castRingHom (AlgebraicClosure (ZMod p)))) 1).comp
          (mestrePullback₂ (AlgebraicClosure (ZMod p)) E ha hb hbad 1 one_ne_zero) =
          mestrePullback₁ (AlgebraicClosure (ZMod p)) E ha hb hbad 1 one_ne_zero := by
        have hτ₁' : (τ : _ →ₐ[AlgebraicClosure (ZMod p)] _).comp
            (mestrePullback₁ (AlgebraicClosure (ZMod p)) E ha hb hbad 1 one_ne_zero) =
            mestrePullback₂ (AlgebraicClosure (ZMod p)) E ha hb hbad 1 one_ne_zero := hτ₁
        rw [← hτ₁']
        exact AlgHom.ext fun x => mestreTau_involutive _ E 1 _
      have hdiv := divDegZeroMap_pointPullback W hF τ
        (mestrePullback₂ (AlgebraicClosure (ZMod p)) E ha hb hbad 1 one_ne_zero) T
      rw [hτ₂] at hdiv
      exact fun h0 => htwo T hT0 h2T (by rw [← hdiv, h0, map_zero])
    · exact htwo T hT0 h2T
  by_contra hR
  by_cases h2R : (2 : ℕ) • R = 0
  · exact htwo_gen R hR h2R hpull
  · exact htwo_gen ((2 : ℕ) • R) h2R (by rwa [← mul_nsmul]) (by rw [map_nsmul, hpull, nsmul_zero])

private lemma mestreGoodPrime_ker_u_twoTorsion
    (hnd : ¬ ((p : ℤ) ∣ mestreBadConst E))
    (hp₁ : (mestreMorphism₁ E ha hb).HasGoodReductionAt (C := mestreCurve E ha hb) p)
    (hp₂ : (mestreMorphism₂ E ha hb).HasGoodReductionAt (C := mestreCurve E ha hb) p)
    [Fact (Irreducible (twistCurvePoly (AlgebraicClosure (ZMod p))
      ((mestreCurve E ha hb).g.map (Int.castRingHom (AlgebraicClosure (ZMod p))))
      (1 : AlgebraicClosure (ZMod p))))]
    [(E.twistCurve (1 : AlgebraicClosure (ZMod p))).IsElliptic]
    {P Q : (E.twistCurve (1 : AlgebraicClosure (ZMod p))).toAffine.Point}
    (hmem : (P, Q) ∈ (goodPrimeUSum hp₁ hp₂).ker) :
    have hbad := mestre_algebraicClosure_zmod_bad_ne_zero E hnd
    let W := (E.twistCurve (1 : AlgebraicClosure (ZMod p))).toAffine
    have hF := HyperellipticField.isFunctionField (K := AlgebraicClosure (ZMod p))
      (gK := (mestreCurve E ha hb).g.map (Int.castRingHom (AlgebraicClosure (ZMod p))))
      (d := (1 : AlgebraicClosure (ZMod p)))
    let φ₁ := mestrePullback₁ (AlgebraicClosure (ZMod p)) E ha hb hbad 1 one_ne_zero
    let φ₂ := mestrePullback₂ (AlgebraicClosure (ZMod p)) E ha hb hbad 1 one_ne_zero
    pointPullback W hF φ₁ P + pointPullback W hF φ₂ Q = 0 ∧
      (2 : ℕ) • P = 0 ∧ (2 : ℕ) • Q = 0 := by
  have hbad := mestre_algebraicClosure_zmod_bad_ne_zero E hnd
  let W := (E.twistCurve (1 : AlgebraicClosure (ZMod p))).toAffine
  have hF := HyperellipticField.isFunctionField (K := AlgebraicClosure (ZMod p))
    (gK := (mestreCurve E ha hb).g.map (Int.castRingHom (AlgebraicClosure (ZMod p))))
    (d := (1 : AlgebraicClosure (ZMod p)))
  let φ₁ := mestrePullback₁ (AlgebraicClosure (ZMod p)) E ha hb hbad 1 one_ne_zero
  let φ₂ := mestrePullback₂ (AlgebraicClosure (ZMod p)) E ha hb hbad 1 one_ne_zero
  let σPos : Gal(HyperellipticField (AlgebraicClosure (ZMod p))
      ((mestreCurve E ha hb).g.map (Int.castRingHom (AlgebraicClosure (ZMod p)))) 1 /
      AlgebraicClosure (ZMod p)) := mestreSigmaPos (AlgebraicClosure (ZMod p)) E 1
  rw [AddMonoidHom.mem_ker, goodPrimeUSum, AddMonoidHom.coprod_apply] at hmem
  have hmem' : pointPullback W hF φ₁ P + pointPullback W hF φ₂ Q = 0 := hmem
  have hσ := mestreSigmaPos_comp_pullbacks (AlgebraicClosure (ZMod p)) E ha hb hbad 1 one_ne_zero
  have hσ₁ : (σPos : _ →ₐ[AlgebraicClosure (ZMod p)] _).comp φ₁ =
      φ₁.comp (TauCeti.Isogeny.negIsogeny W).fieldPullback := hσ.1
  have hσ₂ : (σPos : _ →ₐ[AlgebraicClosure (ZMod p)] _).comp φ₂ = φ₂ := hσ.2
  have hmap_sum := congrArg (divDegZeroMap hF σPos) hmem'
  rw [map_add, map_zero, divDegZeroMap_pointPullback, hσ₁, pointPullback_comp_negIsogeny,
    divDegZeroMap_pointPullback, hσ₂] at hmap_sum
  have h2u₁ : pointPullback W hF φ₁ ((2 : ℕ) • P) = 0 := by
    rw [map_nsmul, two_nsmul]
    calc pointPullback W hF φ₁ P + pointPullback W hF φ₁ P
        = (pointPullback W hF φ₁ P + pointPullback W hF φ₂ Q) - (-pointPullback W hF φ₁ P + pointPullback W hF φ₂ Q) := by abel
      _ = 0 := by rw [hmem', hmap_sum, sub_zero]
  have h2u₂ : pointPullback W hF φ₂ ((2 : ℕ) • Q) = 0 := by
    rw [map_nsmul, two_nsmul]
    calc pointPullback W hF φ₂ Q + pointPullback W hF φ₂ Q
        = (pointPullback W hF φ₁ P + pointPullback W hF φ₂ Q) + (-pointPullback W hF φ₁ P + pointPullback W hF φ₂ Q) := by abel
      _ = 0 := by rw [hmem', hmap_sum, add_zero]
  have h4_2P : (4 : ℕ) • ((2 : ℕ) • P) = 0 := by
    have hv := congrArg (pointPushforward W hF φ₁) h2u₁; rwa [map_zero, pointPushforward_pointPullback, mestrePullback₁_finrank_eq_four] at hv
  have h4_2Q : (4 : ℕ) • ((2 : ℕ) • Q) = 0 := by
    have hv := congrArg (pointPushforward W hF φ₂) h2u₂; rwa [map_zero, pointPushforward_pointPullback, mestrePullback₂_finrank_eq_four] at hv
  exact ⟨hmem', mestre_goodPrime_u_inj E ha hb hnd true h4_2P h2u₁, mestre_goodPrime_u_inj E ha hb hnd false h4_2Q h2u₂⟩

/-- **Lemma 7.4 (`ker u = ⊥`)**: Over `k = AlgebraicClosure (ZMod p)` for any prime
`p ∤ 2 a b (4 a³ + 27 b²)`, the map `goodPrimeUSum` has trivial kernel. -/
theorem mestreGoodPrime_ker_u_eq_bot
    (hnd : ¬ ((p : ℤ) ∣ mestreBadConst E))
    (hp₁ : (mestreMorphism₁ E ha hb).HasGoodReductionAt (C := mestreCurve E ha hb) p)
    (hp₂ : (mestreMorphism₂ E ha hb).HasGoodReductionAt (C := mestreCurve E ha hb) p)
    [Fact (Irreducible (twistCurvePoly (AlgebraicClosure (ZMod p))
      ((mestreCurve E ha hb).g.map (Int.castRingHom (AlgebraicClosure (ZMod p))))
      (1 : AlgebraicClosure (ZMod p))))]
    [(E.twistCurve (1 : AlgebraicClosure (ZMod p))).IsElliptic] :
    (goodPrimeUSum hp₁ hp₂).ker = ⊥ := by
  have hbad := mestre_algebraicClosure_zmod_bad_ne_zero E hnd
  let W := (E.twistCurve (1 : AlgebraicClosure (ZMod p))).toAffine
  have hF := HyperellipticField.isFunctionField (K := AlgebraicClosure (ZMod p))
    (gK := (mestreCurve E ha hb).g.map (Int.castRingHom (AlgebraicClosure (ZMod p)))) (d := (1 : AlgebraicClosure (ZMod p)))
  let φ₁ := mestrePullback₁ (AlgebraicClosure (ZMod p)) E ha hb hbad 1 one_ne_zero
  let φ₂ := mestrePullback₂ (AlgebraicClosure (ZMod p)) E ha hb hbad 1 one_ne_zero
  obtain ⟨htwo1, htwo2⟩ := mestrePullback_twoTorsion_check E ha hb hbad
  rw [eq_bot_iff]
  rintro ⟨P, Q⟩ hmem
  obtain ⟨hmem', h2P, h2Q⟩ := mestreGoodPrime_ker_u_twoTorsion E ha hb hnd hp₁ hp₂ hmem
  have hP0 : P = 0 := by
    by_contra hP
    by_cases hQ : Q = 0
    · exact htwo1 P hP h2P (by rw [hQ, (pointPullback W hF φ₂).map_zero, add_zero] at hmem'; exact hmem')
    · have hneg2 : -(pointPullback W hF φ₂ Q) = pointPullback W hF φ₂ Q := by
        rw [← (pointPullback W hF φ₂).map_neg, show -Q = Q by rw [two_nsmul, add_eq_zero_iff_neg_eq] at h2Q; exact h2Q]
      exact htwo2 P Q hP hQ h2P h2Q (by
        calc pointPullback W hF φ₁ P
            = (pointPullback W hF φ₁ P + pointPullback W hF φ₂ Q) - pointPullback W hF φ₂ Q := by abel
          _ = pointPullback W hF φ₂ Q := by rw [hmem', zero_sub, hneg2])
  have hQ0 : Q = 0 := by
    subst hP0
    refine mestre_goodPrime_u_inj E ha hb hnd false
      (by rw [show (4 : ℕ) = 2 * 2 by decide, mul_nsmul, h2Q, nsmul_zero]) ?_
    rw [(pointPullback W hF φ₁).map_zero, zero_add] at hmem'; exact hmem'
  rw [AddSubgroup.mem_bot, Prod.ext_iff]; exact ⟨hP0, hQ0⟩

/-- **Lemma 7.4 (`v` surjective)**: Over `k = AlgebraicClosure (ZMod p)` for any prime
`p ∤ 2 a b (4 a³ + 27 b²)`, the map `goodPrimeVProd` is surjective. -/
theorem mestreGoodPrime_v_surjective
    (hnd : ¬ ((p : ℤ) ∣ mestreBadConst E))
    (hp₁ : (mestreMorphism₁ E ha hb).HasGoodReductionAt (C := mestreCurve E ha hb) p)
    (hp₂ : (mestreMorphism₂ E ha hb).HasGoodReductionAt (C := mestreCurve E ha hb) p)
    [Fact (Irreducible (twistCurvePoly (AlgebraicClosure (ZMod p))
      ((mestreCurve E ha hb).g.map (Int.castRingHom (AlgebraicClosure (ZMod p))))
      (1 : AlgebraicClosure (ZMod p))))]
    [(E.twistCurve (1 : AlgebraicClosure (ZMod p))).IsElliptic] :
    Function.Surjective (goodPrimeVProd hp₁ hp₂) := by
  have hbad := mestre_algebraicClosure_zmod_bad_ne_zero E hnd
  obtain ⟨h2k, _, _, hΔk⟩ := (mestreBadConst_map_ne_zero_iff E).mp hbad
  let W := (E.twistCurve (1 : AlgebraicClosure (ZMod p))).toAffine
  have hF := HyperellipticField.isFunctionField (K := AlgebraicClosure (ZMod p))
    (gK := (mestreCurve E ha hb).g.map (Int.castRingHom (AlgebraicClosure (ZMod p)))) (d := (1 : AlgebraicClosure (ZMod p)))
  let φ₁ := mestrePullback₁ (AlgebraicClosure (ZMod p)) E ha hb hbad 1 one_ne_zero
  let φ₂ := mestrePullback₂ (AlgebraicClosure (ZMod p)) E ha hb hbad 1 one_ne_zero
  let σPos : Gal(HyperellipticField (AlgebraicClosure (ZMod p))
      ((mestreCurve E ha hb).g.map (Int.castRingHom (AlgebraicClosure (ZMod p)))) 1 /
      AlgebraicClosure (ZMod p)) := mestreSigmaPos (AlgebraicClosure (ZMod p)) E 1
  let σNeg : Gal(HyperellipticField (AlgebraicClosure (ZMod p))
      ((mestreCurve E ha hb).g.map (Int.castRingHom (AlgebraicClosure (ZMod p)))) 1 /
      AlgebraicClosure (ZMod p)) := mestreSigmaNeg (AlgebraicClosure (ZMod p)) E 1
  have hkill12 : ∀ Q : W.Point, pointPushforward W hF φ₁ (pointPullback W hF φ₂ ((2 : ℕ) • Q)) = 0 := fun Q => by
    have hσ := mestreSigmaNeg_comp_pullbacks (AlgebraicClosure (ZMod p)) E ha hb hbad 1 one_ne_zero
    have hσ₁ : (σNeg : _ →ₐ[AlgebraicClosure (ZMod p)] _).comp φ₁ = φ₁ := hσ.1
    have hσ₂ : (σNeg : _ →ₐ[AlgebraicClosure (ZMod p)] _).comp φ₂ = φ₂.comp (TauCeti.Isogeny.negIsogeny W).fieldPullback := hσ.2
    have h2 := pointPushforward_divDegZeroMap W hF σNeg φ₁ hσ₁ (pointPullback W hF φ₂ Q)
    rw [divDegZeroMap_pointPullback, hσ₂, pointPullback_comp_negIsogeny, map_neg] at h2
    rw [map_nsmul, map_nsmul, two_nsmul]; exact neg_eq_iff_add_eq_zero.mp h2
  have hkill21 : ∀ P : W.Point, pointPushforward W hF φ₂ (pointPullback W hF φ₁ ((2 : ℕ) • P)) = 0 := fun P => by
    have hσ := mestreSigmaPos_comp_pullbacks (AlgebraicClosure (ZMod p)) E ha hb hbad 1 one_ne_zero
    have hσ₁ : (σPos : _ →ₐ[AlgebraicClosure (ZMod p)] _).comp φ₁ = φ₁.comp (TauCeti.Isogeny.negIsogeny W).fieldPullback := hσ.1
    have hσ₂ : (σPos : _ →ₐ[AlgebraicClosure (ZMod p)] _).comp φ₂ = φ₂ := hσ.2
    have h2 := pointPushforward_divDegZeroMap W hF σPos φ₂ hσ₂ (pointPullback W hF φ₁ P)
    rw [divDegZeroMap_pointPullback, hσ₁, pointPullback_comp_negIsogeny, map_neg] at h2
    rw [map_nsmul, map_nsmul, two_nsmul]; exact neg_eq_iff_add_eq_zero.mp h2
  have h8 : ∀ R' : W.Point, ∃ R : W.Point, (4 : ℕ) • ((2 : ℕ) • R) = R' := fun R' => by
    obtain ⟨R₂, hR₂⟩ := elliptic_twist_one_two_nsmul_surjective E h2k hΔk R'
    obtain ⟨R₁, hR₁⟩ := elliptic_twist_one_two_nsmul_surjective E h2k hΔk R₂
    obtain ⟨R, hR⟩ := elliptic_twist_one_two_nsmul_surjective E h2k hΔk R₁
    dsimp only at hR hR₁ hR₂
    exact ⟨R, by rw [← mul_nsmul, show (4 : ℕ) * 2 = 2 * (2 * 2) by decide, mul_nsmul, mul_nsmul, hR, hR₁, hR₂]⟩
  intro ⟨P', Q'⟩; obtain ⟨P, h8P⟩ := h8 P'; obtain ⟨Q, h8Q⟩ := h8 Q'
  refine ⟨goodPrimeUSum hp₁ hp₂ ((2 : ℕ) • P, (2 : ℕ) • Q), ?_⟩
  change (pointPushforward W hF φ₁ (pointPullback W hF φ₁ ((2 : ℕ) • P) + pointPullback W hF φ₂ ((2 : ℕ) • Q)),
    pointPushforward W hF φ₂ (pointPullback W hF φ₁ ((2 : ℕ) • P) + pointPullback W hF φ₂ ((2 : ℕ) • Q))) = (P', Q')
  refine Prod.ext ?_ ?_ <;> dsimp only
  · rw [map_add, pointPushforward_pointPullback, mestrePullback₁_finrank_eq_four, hkill12 Q, add_zero, h8P]
  · rw [map_add, pointPushforward_pointPullback, mestrePullback₂_finrank_eq_four, hkill21 P, zero_add, h8Q]

end MestreGoodPrimeZMod

section MestreH0ToH3

variable (E : EllipticModelℤ) (ha : E.a ≠ 0) (hb : E.b ≠ 0)

/-- **Lemmas 7.2–7.4**: Mestre's curve and two degree-4 morphisms satisfy `(H0)`–`(H2)` with
`P₀ = max 3 ((2 a b (4a³ + 27b²)).natAbs + 1)` and `c_ker = 1` (hence also `(H3)`). -/
noncomputable def mestreHypothesesH0ToH2 :
    HypothesesH0ToH2 where
  E := E; C := mestreCurve E ha hb; ϕ₁ := mestreMorphism₁ E ha hb; ϕ₂ := mestreMorphism₂ E ha hb
  P₀ := max 3 ((mestreBadConst E).natAbs + 1); P₀_gt_two := by omega
  c_ker := 1; c_ker_pos := by decide
  good₁ := fun _ hp₀ hp => mestreMorphism₁_hasGoodReductionAt E ha hb hp (not_dvd_mestreBadConst_of_le ha hb (le_trans (le_max_right _ _) hp₀))
  good₂ := fun _ hp₀ hp => mestreMorphism₂_hasGoodReductionAt E ha hb hp (not_dvd_mestreBadConst_of_le ha hb (le_trans (le_max_right _ _) hp₀))
  coprime_c_ker := fun p _ _ => Nat.coprime_one_right p
  v_surjective := fun _ hp₀ _ _ _ _ => mestreGoodPrime_v_surjective E ha hb (not_dvd_mestreBadConst_of_le ha hb (le_trans (le_max_right _ _) hp₀)) _ _
  ker_u_finite := fun _ hp₀ hp _ _ _ => by
    have hnd := not_dvd_mestreBadConst_of_le ha hb (le_trans (le_max_right _ _) hp₀)
    have hbot := mestreGoodPrime_ker_u_eq_bot E ha hb hnd (mestreMorphism₁_hasGoodReductionAt E ha hb hp hnd) (mestreMorphism₂_hasGoodReductionAt E ha hb hp hnd)
    exact Set.Subsingleton.finite fun x hx y hy => (AddSubgroup.mem_bot.mp (hbot ▸ hx)).trans (AddSubgroup.mem_bot.mp (hbot ▸ hy)).symm
  ker_u_card_dvd := fun _ hp₀ hp _ _ _ => by
    have hnd := not_dvd_mestreBadConst_of_le ha hb (le_trans (le_max_right _ _) hp₀)
    have hbot := mestreGoodPrime_ker_u_eq_bot E ha hb hnd (mestreMorphism₁_hasGoodReductionAt E ha hb hp hnd) (mestreMorphism₂_hasGoodReductionAt E ha hb hp hnd)
    rw [show Nat.card (goodPrimeUSum (mestreMorphism₁_hasGoodReductionAt E ha hb hp hnd) (mestreMorphism₂_hasGoodReductionAt E ha hb hp hnd)).ker = 1 by rw [hbot]; exact Nat.card_unique]

/-- **Lemma 7.4 (`(H3)`)**: `mestreHypothesesH0ToH2` satisfies `(H3)` unconditionally (`c_ker = 1`). -/
theorem mestreHypothesisH3 :
    HypothesisH3 (mestreHypothesesH0ToH2 E ha hb) := rfl

end MestreH0ToH3

end Lemma74

/-! ## Section 7.1 (Part 4): Auxiliary helpers for Section 7 theorems -/

section MestreAux

section MestreNonCM

variable (E : EllipticModelℤ) (hncm : E.IsNonCM)
include E hncm

/-- Non-CM wrapper for `mestreHypothesesH0ToH2` using `PadicElliptic.nonCM_imp_ab_ne_zero`. -/
noncomputable def mestreHypothesesH0ToH2OfNonCM : HypothesesH0ToH2 :=
  mestreHypothesesH0ToH2 E (nonCM_imp_ab_ne_zero E hncm).1 (nonCM_imp_ab_ne_zero E hncm).2

theorem mestreHypothesisH3_of_nonCM : HypothesisH3 (mestreHypothesesH0ToH2OfNonCM E hncm) := rfl

end MestreNonCM

/-- If `s : ℤ` satisfies `s² + 1 ≡ 0 (mod p)` (`p ∤ 2 a b`), then `g'(s) ≡ -2 a b³ s ≢ 0 (mod p)`,
giving immediate Hensel lifting / `v_p(g(s)) = 1` control in Theorem 1.3 / Corollary 7.11. -/
theorem mestreG_derivative_toZMod_ne_zero_of_h_eq_zero {E : EllipticModelℤ} {p : ℕ} [Fact p.Prime]
    (hnd : ¬ ((p : ℤ) ∣ mestreBadConst E)) {r : ZMod p} (hr : r ^ 2 + 1 = 0) :
    ((mestreG E).derivative.map (Int.castRingHom (ZMod p))).eval r ≠ 0 := by
  obtain ⟨hp2, _, hpa, hpb⟩ := elliptic_hasGoodReductionAt_of_not_dvd_mestreBadConst Fact.out hnd
  have h2p := two_ne_zero_zmod hp2.ne'; have hap := zmod_int_ne_zero_of_not_dvd hpa; have hbp := zmod_int_ne_zero_of_not_dvd hpb
  have hr_ne : r ≠ 0 := fun h => by rw [h, zero_pow two_ne_zero, zero_add] at hr; exact one_ne_zero hr
  have hHr : (mestreH.map (Int.castRingHom (ZMod p))).eval r = 0 := by dsimp only [mestreH]; simpa using hr
  rw [mestreG_derivative_eval_of_mestreH_eval_eq_zero E hHr]
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr h2p) hap) (pow_ne_zero 3 hbp)) hr_ne

end MestreAux

end Kummer
