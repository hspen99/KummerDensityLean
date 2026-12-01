/-
Copyright (c) 2026 Kummer Formalisation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Kummer.Section6
public import Kummer.Section7.MestreForm
public import Kummer.Section2.Pannekoek
public import Kummer.Section7.SerreTraceDensity
public import Kummer.Section7.StewartTopCount
public import Kummer.Section7.StewartTopRank
import Mathlib.Data.Nat.Factorization.Basic

@[expose] public section

/-!
# Section 7 (continued): Mestre's Construction and the Main Theorems

This file completes Section 7 by combining `Kummer.Section6` (`theorem_6_1`,
`theorem_6_1_padic_dense`), `Kummer.Section7.MestreForm` (`mestreHypothesesH0ToH2OfNonCM`,
`mestreHypothesisH3_of_nonCM`), `Kummer.Section2.KummerSurface` (`thm_1_6_single`),
`Kummer.Section2.Twists` (`prop_2_5_of_twoTorsion`), `Kummer.Section2.Pannekoek`
(`pannekoek_ramified_twist`), `Kummer.Section7.SerreTraceDensity`
(`serre_trace_ne_zero_density_zero`), `Kummer.Section7.StewartTopRank`
(`mestre_rank_at_least_two_off_finite`), and `Kummer.Section7.StewartTopCount`
(`mestre_squarefree_values_congruence`) to prove:

- `theorem_1_7`: `p`-adic density on `Kum(E × E)` from hypotheses `(H0)–(H3)` (unconditional).
- `theorem_1_1`: `p`-adic density on `Kum(E × E)` for non-CM `E` and `p ≫_E 1` with
  `E.frobeniusTrace p ∉ {1, -1}` (unconditional).
- `theorem_1_1_density_one`: prime natural density `1` for the primes of `p`-adic density
  (unconditional).
- `theorem_1_2`: unconditional `p`-adic density for `p ≫_E 1` when `E` has rational `2`-torsion.
- `theorem_1_8`: Stewart-type lower bound on squarefree twists with rank `≥ 2` and `p`-adic
  density (unconditional).
-/

namespace Kummer

open Filter
open scoped Topology

section TraceAndTwoTorsion

private lemma card_sq_eq_add_quadraticChar {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) (c : ZMod p) :
    (Nat.card { y : ZMod p // y ^ 2 = c } : ℤ) = 1 + quadraticChar (ZMod p) c := by
  have hq := quadraticChar_card_sqrts ((ZMod.ringChar_zmod_n p).substr hp2) c
  have hcard : Nat.card { y : ZMod p // y ^ 2 = c } = {x : ZMod p | x ^ 2 = c}.toFinset.card := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]; congr 1; ext; simp
  omega

private lemma natCard_shortWeierstrass_eq {F : Type*} [Field F] [Fintype F]
    (W : WeierstrassCurve F) [W.IsElliptic]
    (ha1 : W.a₁ = 0) (ha2 : W.a₂ = 0) (ha3 : W.a₃ = 0) :
    Nat.card W.toAffine.Point =
      1 + ∑ x : F, Nat.card { y : F // y ^ 2 = x ^ 3 + W.a₄ * x + W.a₆ } := by
  rw [← W.pointCount_eq_card_point, WeierstrassCurve.pointCount_def]
  let e : { p : F × F // W.toAffine.Equation p.1 p.2 } ≃
      (x : F) × { y : F // y ^ 2 = x ^ 3 + W.a₄ * x + W.a₆ } :=
    { toFun := fun ⟨⟨x, y⟩, h⟩ => ⟨x, ⟨y, by
        rw [WeierstrassCurve.Affine.equation_iff, ha1, ha2, ha3] at h; linear_combination h⟩⟩
      invFun := fun ⟨x, ⟨y, hy⟩⟩ => ⟨(x, y), by
        rw [WeierstrassCurve.Affine.equation_iff, ha1, ha2, ha3]; linear_combination hy⟩
      left_inv := fun ⟨⟨_, _⟩, _⟩ => rfl
      right_inv := fun ⟨_, ⟨_, _⟩⟩ => rfl }
  let : ∀ x : F, Fintype { y : F // y ^ 2 = x ^ 3 + W.a₄ * x + W.a₆ } := fun _ => Fintype.ofFinite _
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_sigma]
  simp only [Nat.card_eq_fintype_card]; rw [add_comm]

section PrimeTwistCount

variable (E : EllipticModelℤ) {p : ℕ} [hp : Fact p.Prime] (hgood : E.HasGoodReductionAt p)
include hgood

/-- Over `ZMod p` for an odd prime `p` of good reduction for `E`, the cardinality of the quadratic
twist `E.twistCurve d₀` is `p + 1 - χ(d₀) * a_p(E)`. -/
lemma twist_card_eq_sub_quadraticChar_mul_frobeniusTrace {d₀ : ZMod p} (hd₀ : d₀ ≠ 0) :
    (Nat.card (E.twistCurve d₀).toAffine.Point : ℤ) =
      (p : ℤ) + 1 - quadraticChar (ZMod p) d₀ * E.frobeniusTrace p := by
  have hp2 := prime_ne_two_of_elliptic_good hgood
  have : (E.toWeierstrassCurve (ZMod p)).IsElliptic := E.isElliptic_zmod hgood
  have htwist_sum : ∀ {c : ZMod p} (hc : c ≠ 0),
      (Nat.card (E.twistCurve c).toAffine.Point : ℤ) = (p : ℤ) + 1 + quadraticChar (ZMod p) c *
        ∑ x : ZMod p, quadraticChar (ZMod p) (x ^ 3 + (E.a : ZMod p) * x + (E.b : ZMod p)) := by
    intro c hc
    have : (E.twistCurve c).IsElliptic := E.isElliptic_twist_zmod hgood hc
    have h0 : (Nat.card (E.twistCurve c).toAffine.Point : ℤ) = 1 + ∑ x : ZMod p,
        (Nat.card { y : ZMod p //
          y ^ 2 = x ^ 3 + (E.a : ZMod p) * c ^ 2 * x + (E.b : ZMod p) * c ^ 3 } : ℤ) := by
      exact_mod_cast natCard_shortWeierstrass_eq (E.twistCurve c) rfl rfl rfl
    rw [h0]; simp_rw [card_sq_eq_add_quadraticChar hp2]
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul, mul_one]
    have hsum : ∑ x : ZMod p, quadraticChar (ZMod p)
          (x ^ 3 + (E.a : ZMod p) * c ^ 2 * x + (E.b : ZMod p) * c ^ 3) =
        quadraticChar (ZMod p) c * ∑ u : ZMod p,
          quadraticChar (ZMod p) (u ^ 3 + (E.a : ZMod p) * u + (E.b : ZMod p)) := by
      rw [← (Fintype.sum_bijective (Equiv.mulLeft₀ c hc)
        (Equiv.mulLeft₀ c hc).bijective _ _ (fun _ => rfl)), Finset.mul_sum]
      refine Finset.sum_congr rfl fun u _ => ?_
      simp only [Equiv.mulLeft₀_apply]
      rw [show (c * u) ^ 3 + (E.a : ZMod p) * c ^ 2 * (c * u) + (E.b : ZMod p) * c ^ 3 =
        c ^ 2 * (c * (u ^ 3 + (E.a : ZMod p) * u + (E.b : ZMod p))) by ring,
        map_mul, map_mul, map_pow, quadraticChar_sq_one hc, one_mul]
    rw [hsum]; ring
  have h1 := htwist_sum (c := 1) one_ne_zero
  rw [E.twistCurve_one, map_one, one_mul] at h1
  have htr : E.frobeniusTrace p = (p : ℤ) + 1 -
      (Nat.card (E.toWeierstrassCurve (ZMod p)).toAffine.Point : ℤ) := by
    simp only [EllipticModelℤ.frobeniusTrace, hp.out, hgood, ↓reduceDIte]
    rw [WeierstrassCurve.frobeniusTrace_eq_card_point, Nat.card_zmod]
  have hsum_eq : ∑ x : ZMod p,
      (quadraticChar (ZMod p) (x ^ 3 + (E.a : ZMod p) * x + (E.b : ZMod p)) : ℤ) =
      -E.frobeniusTrace p := by linarith
  rw [htwist_sum hd₀, hsum_eq]; ring

/-- For `7 ≤ p` of good reduction with `E.frobeniusTrace p ≠ ±1`, no nontrivial quadratic twist
over `ZMod p` has `p`-divisible point count. -/
lemma twist_not_dvd_card_of_frobeniusTrace_ne (hp7 : 7 ≤ p)
    (ht1 : E.frobeniusTrace p ≠ 1) (ht_neg1 : E.frobeniusTrace p ≠ -1)
    {d₀ : ZMod p} (hd₀ : d₀ ≠ 0) :
    ¬ p ∣ Nat.card (E.twistCurve d₀).toAffine.Point := by
  have : (E.twistCurve d₀).IsElliptic := E.isElliptic_twist_zmod hgood hd₀
  refine not_dvd_card_of_ne_prime hp7 (E.twistCurve d₀) fun heq => ?_
  have hcard := twist_card_eq_sub_quadraticChar_mul_frobeniusTrace E hgood hd₀
  have hmul : quadraticChar (ZMod p) d₀ * E.frobeniusTrace p = 1 := by
    have : (Nat.card (E.twistCurve d₀).toAffine.Point : ℤ) = p := by exact_mod_cast heq
    linarith
  rcases sq_eq_one_iff.mp (quadraticChar_sq_one hd₀) with h | h <;> rw [h] at hmul
  · exact ht1 (by linarith)
  · exact ht_neg1 (by linarith)

/-- At `d₀ = 1 : ZMod p` for `7 ≤ p` of good reduction, `E.frobeniusTrace p ≠ 1` suffices for
`p ∤ Nat.card (E.twistCurve 1).toAffine.Point`. -/
lemma twist_one_not_dvd_card_of_frobeniusTrace_ne_one (hp7 : 7 ≤ p) (ht1 : E.frobeniusTrace p ≠ 1) :
    ¬ p ∣ Nat.card (E.twistCurve (1 : ZMod p)).toAffine.Point := by
  have : (E.twistCurve (1 : ZMod p)).IsElliptic := E.isElliptic_twist_zmod hgood one_ne_zero
  refine not_dvd_card_of_ne_prime hp7 (E.twistCurve (1 : ZMod p)) fun heq => ?_
  have hcard := twist_card_eq_sub_quadraticChar_mul_frobeniusTrace E hgood (d₀ := 1) one_ne_zero
  have : (Nat.card (E.twistCurve (1 : ZMod p)).toAffine.Point : ℤ) = p := by exact_mod_cast heq
  rw [map_one, one_mul] at hcard; exact ht1 (by linarith)

/-- If `E` has a nontrivial rational `2`-torsion point, then `2 ∣ E.frobeniusTrace p` for every
odd prime `p` of good reduction. -/
lemma even_frobeniusTrace_of_twoTorsion
    (h2T : ∃ T : (E.toWeierstrassCurve ℚ).toAffine.Point, T ≠ 0 ∧ (2 : ℕ) • T = 0) :
    (2 : ℤ) ∣ E.frobeniusTrace p := by
  have hp2 := prime_ne_two_of_elliptic_good hgood
  rcases h2T with ⟨_ | ⟨x, y, hEq⟩, hT0, hT2⟩
  · exact False.elim (hT0 rfl)
  have hy_poly := (WeierstrassCurve.Affine.Point.some_add_self_eq_zero_iff hEq).mp
    (by simpa [two_nsmul] using hT2)
  have hy0 : y = 0 := by
    simp only [WeierstrassCurve.Affine.evalEval_polynomialY, EllipticModelℤ.toWeierstrassCurve,
      zero_mul, add_zero] at hy_poly; linarith
  have hxEq : x ^ 3 + (E.a : ℚ) * x + (E.b : ℚ) = 0 := by
    have hEq' := (WeierstrassCurve.Affine.equation_iff _ _).mp
      (WeierstrassCurve.Affine.equation_iff_nonsingular.mpr hEq)
    simp only [EllipticModelℤ.toWeierstrassCurve, zero_mul, add_zero, hy0, ne_eq,
      OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow] at hEq'; linarith
  have hclear : (x.num : ℤ) ^ 3 + E.a * x.num * (x.den : ℤ) ^ 2 + E.b * (x.den : ℤ) ^ 3 = 0 := by
    rw [← Rat.num_div_den x] at hxEq
    field_simp [(Nat.cast_pos.mpr x.den_pos : (0 : ℚ) < x.den).ne'] at hxEq
    exact_mod_cast (by push_cast; linarith :
      ((x.num ^ 3 + E.a * x.num * (x.den : ℤ) ^ 2 + E.b * (x.den : ℤ) ^ 3 : ℤ) : ℚ) = 0)
  have hdvd_n : x.den ∣ x.num.natAbs ^ 3 := by
    simpa [Int.natAbs_pow] using Int.natAbs_dvd_natAbs.mpr
      (⟨-(E.a * x.num * x.den + E.b * (x.den : ℤ) ^ 2), by linarith⟩ : (x.den : ℤ) ∣ (x.num : ℤ) ^ 3)
  have hden1 : x.den = 1 :=
    Nat.eq_one_of_dvd_one ((x.reduced.symm.pow_right 3).dvd_of_dvd_mul_left (by simpa using hdvd_n))
  have hx_int : x.num ^ 3 + E.a * x.num + E.b = 0 := by rw [hden1] at hclear; simpa using hclear
  let W := E.toWeierstrassCurve (ZMod p)
  have : W.IsElliptic := E.isElliptic_zmod hgood
  have hEq_p : W.toAffine.Nonsingular (x.num : ZMod p) 0 := by
    rw [← WeierstrassCurve.Affine.equation_iff_nonsingular, WeierstrassCurve.Affine.equation_iff]
    have hz : ((x.num ^ 3 + E.a * x.num + E.b : ℤ) : ZMod p) = 0 := by rw [hx_int, Int.cast_zero]
    push_cast at hz
    simp only [W, EllipticModelℤ.toWeierstrassCurve, mul_zero, add_zero, zero_mul, ne_eq,
      OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
    linear_combination -hz
  let P : W.toAffine.Point := .some (x.num : ZMod p) 0 hEq_p
  have hP2 : (2 : ℕ) • P = 0 := by
    rw [two_nsmul, WeierstrassCurve.Affine.Point.some_add_self_eq_zero_iff hEq_p]
    simp [WeierstrassCurve.Affine.evalEval_polynomialY, W, EllipticModelℤ.toWeierstrassCurve]
  have hord2 : addOrderOf P = 2 := (Nat.dvd_prime Nat.prime_two).mp
    (addOrderOf_dvd_of_nsmul_eq_zero hP2) |>.resolve_left
    (fun h => by have h0 := addOrderOf_nsmul_eq_zero P; rw [h, one_nsmul] at h0; simp [P] at h0)
  have : Finite W.toAffine.Point := finite_point_of_finite W
  have htr : E.frobeniusTrace p = (p : ℤ) + 1 - Nat.card W.toAffine.Point := by
    simp only [EllipticModelℤ.frobeniusTrace, hp.out, hgood, ↓reduceDIte]
    rw [WeierstrassCurve.frobeniusTrace_eq_card_point, Nat.card_zmod]
  obtain ⟨k, hk⟩ := Nat.odd_iff.mpr (hp.out.eq_two_or_odd.resolve_left hp2)
  rw [htr]
  exact dvd_sub ⟨k + 1, by omega⟩ (by exact_mod_cast hord2 ▸ addOrderOf_dvd_natCard P)

lemma frobeniusTrace_ne_pm_one_of_twoTorsion
    (h2T : ∃ T : (E.toWeierstrassCurve ℚ).toAffine.Point, T ≠ 0 ∧ (2 : ℕ) • T = 0) :
    E.frobeniusTrace p ≠ 1 ∧ E.frobeniusTrace p ≠ -1 := by
  obtain ⟨k, hk⟩ := even_frobeniusTrace_of_twoTorsion E hgood h2T; constructor <;> omega

end PrimeTwistCount

end TraceAndTwoTorsion

section DensityAndStewartHelpers

lemma tendsto_card_primesLE_atTop :
    Tendsto (fun N : ℕ => ((Nat.primesLE N).card : ℝ)) atTop atTop := by
  have hex : ∀ k : ℕ, ∃ N : ℕ, k ≤ (Nat.primesLE N).card := by
    intro k
    induction k with
    | zero => exact ⟨0, Nat.zero_le _⟩
    | succ k ih =>
      obtain ⟨N, hN⟩ := ih
      obtain ⟨q, hq_ge, hq_prime⟩ := Nat.exists_infinite_primes (N + 1)
      have hsub : Nat.primesLE N ⊂ Nat.primesLE q := Finset.ssubset_iff_of_subset
        (fun r hr => have ⟨h1, h2⟩ := Nat.mem_primesLE.mp hr; Nat.mem_primesLE.mpr ⟨by omega, h2⟩)
        |>.mpr ⟨q, Nat.mem_primesLE.mpr ⟨le_rfl, hq_prime⟩,
          fun hm => by have := (Nat.mem_primesLE.mp hm).1; omega⟩
      exact ⟨q, by have := Finset.card_lt_card hsub; omega⟩
  refine tendsto_atTop_atTop.mpr fun b => ?_
  obtain ⟨k, hk⟩ := exists_nat_ge b
  obtain ⟨N, hN⟩ := hex k
  refine ⟨N, fun M hMN => hk.trans ?_⟩
  exact_mod_cast hN.trans (Finset.card_le_card fun r hr =>
    have ⟨hrle, hrp⟩ := Nat.mem_primesLE.mp hr
    Nat.mem_primesLE.mpr ⟨hrle.trans hMN, hrp⟩)

open scoped Classical in
lemma hasPrimeNaturalDensity_eq_one_of_compl_le
    {S S₁ S₂ : Set ℕ} {P₁ : ℕ}
    (hS₁ : HasPrimeNaturalDensity S₁ 0)
    (hS₂ : HasPrimeNaturalDensity S₂ 0)
    (hcov : ∀ p : ℕ, p.Prime → p ∉ S → p < P₁ ∨ p ∈ S₁ ∨ p ∈ S₂) :
    HasPrimeNaturalDensity S 1 := by
  unfold HasPrimeNaturalDensity at hS₁ hS₂ ⊢
  let f : ℕ → ℝ := fun N =>
    (((Nat.primesLE N).filter (· ∈ S)).card : ℝ) / ((Nat.primesLE N).card : ℝ)
  let bnd : ℕ → ℝ := fun N => (P₁ : ℝ) / ((Nat.primesLE N).card : ℝ) +
    (((Nat.primesLE N).filter (· ∈ S₁)).card : ℝ) / ((Nat.primesLE N).card : ℝ) +
    (((Nat.primesLE N).filter (· ∈ S₂)).card : ℝ) / ((Nat.primesLE N).card : ℝ)
  have hbnd : Tendsto bnd atTop (𝓝 0) := by
    have hdiv : Tendsto (fun N : ℕ => (P₁ : ℝ) / ((Nat.primesLE N).card : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_card_primesLE_atTop
    simpa [bnd] using (hdiv.add hS₁).add hS₂
  have hdiff : Tendsto (fun N => 1 - f N) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hbnd ?_ ?_ <;>
      filter_upwards [eventually_ge_atTop 2] with N hN2
    · have hpos : (0 : ℝ) < ((Nat.primesLE N).card : ℝ) := Nat.cast_pos.mpr
        (Finset.card_pos.mpr ⟨2, Nat.mem_primesLE.mpr ⟨hN2, Nat.prime_two⟩⟩)
      have hle : f N ≤ 1 := (div_le_one hpos).mpr (by exact_mod_cast Finset.card_filter_le _ _)
      linarith
    · have hpos : (0 : ℝ) < ((Nat.primesLE N).card : ℝ) := Nat.cast_pos.mpr
        (Finset.card_pos.mpr ⟨2, Nat.mem_primesLE.mpr ⟨hN2, Nat.prime_two⟩⟩)
      have hsum : (((Nat.primesLE N).filter (· ∈ S)).card : ℝ) +
          (((Nat.primesLE N).filter (· ∉ S)).card : ℝ) = ((Nat.primesLE N).card : ℝ) := by
        exact_mod_cast (Nat.primesLE N).card_filter_add_card_filter_not (· ∈ S)
      have hsub : (Nat.primesLE N).filter (· ∉ S) ⊆
          Finset.range P₁ ∪ (Nat.primesLE N).filter (· ∈ S₁) ∪ (Nat.primesLE N).filter (· ∈ S₂) := by
        rintro p hp
        rcases Finset.mem_filter.mp hp with ⟨hp_le, hp_not⟩
        rcases hcov p (Nat.mem_primesLE.mp hp_le).2 hp_not with hlt | h1 | h2
        · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_range.mpr hlt))
        · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hp_le, h1⟩))
        · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hp_le, h2⟩)
      have hcard_le : (((Nat.primesLE N).filter (· ∉ S)).card : ℝ) ≤ (P₁ : ℝ) +
          (((Nat.primesLE N).filter (· ∈ S₁)).card : ℝ) +
          (((Nat.primesLE N).filter (· ∈ S₂)).card : ℝ) := by
        exact_mod_cast (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans
          (Nat.add_le_add_right ((Finset.card_union_le _ _).trans (by rw [Finset.card_range])) _))
      have hsub_eq : 1 - f N =
          (((Nat.primesLE N).filter (· ∉ S)).card : ℝ) / ((Nat.primesLE N).card : ℝ) := by
        dsimp [f]; rw [one_sub_div hpos.ne', ← hsum, add_sub_cancel_left]
      rw [hsub_eq]
      calc _ ≤ ((P₁ : ℝ) + (((Nat.primesLE N).filter (· ∈ S₁)).card : ℝ) +
              (((Nat.primesLE N).filter (· ∈ S₂)).card : ℝ)) / ((Nat.primesLE N).card : ℝ) := by gcongr
        _ = bnd N := by simp [bnd]; ring
  rw [show (fun N => (((Nat.primesLE N).filter (· ∈ S)).card : ℝ) / ((Nat.primesLE N).card : ℝ)) =
    fun N => 1 - (1 - f N) from funext fun N => by dsimp [f]; ring]
  simpa using tendsto_const_nhds (x := (1 : ℝ)).sub hdiff

lemma hasRankAtLeastTwo_of_eq_sq_mul (E : EllipticModelℤ) {D₁ D₂ u : ℚ}
    (hD₁ : D₁ ≠ 0) (hEq : D₂ = u ^ 2 * D₁) (hu : u ≠ 0)
    (hrank : HasRankAtLeastTwo (E.twistCurve D₁)) :
    HasRankAtLeastTwo (E.twistCurve D₂) := by
  let e := twistPointAddEquiv E hD₁ hEq hu
  rcases hrank with ⟨P, Q, hLI⟩
  refine ⟨e P, e Q, ?_⟩
  rw [Fintype.linearIndependent_iff] at hLI ⊢
  intro c hc i
  have hmap : ∑ j : Fin 2, c j • ![e P, e Q] j = e (∑ j : Fin 2, c j • ![P, Q] j) := by
    rw [map_sum]; refine Finset.sum_congr rfl fun j _ => by rw [map_zsmul]; fin_cases j <;> rfl
  exact hLI c (e.injective (by simpa [hmap] using hc)) i

lemma squarefree_eq_of_rat_mul_sq {D₁ D₂ : ℤ}
    (hsq1 : Squarefree D₁) (hsq2 : Squarefree D₂)
    (hpos1 : 0 < |D₁|) (hpos2 : 0 < |D₂|)
    {q : ℚ} (hq : q ≠ 0) (hEq : (D₁ : ℚ) = q ^ 2 * (D₂ : ℚ)) :
    D₁ = D₂ := by
  have hn10 : D₁.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr (abs_pos.mp hpos1)
  have hn20 : D₂.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr (abs_pos.mp hpos2)
  have hsign : 0 ≤ D₁ ↔ 0 ≤ D₂ := by
    have : (0 : ℚ) ≤ D₁ ↔ (0 : ℚ) ≤ D₂ := by
      rw [hEq, mul_nonneg_iff_of_pos_left (sq_pos_of_ne_zero hq)]
    exact_mod_cast this
  have hnat : D₁.natAbs = D₂.natAbs := by
    have hclear_z : D₁ * (q.den : ℤ) ^ 2 = q.num ^ 2 * D₂ := by
      rw [← Rat.num_div_den q] at hEq
      field_simp [Nat.cast_ne_zero.mpr q.den_nz] at hEq
      exact_mod_cast (by push_cast; linarith :
        ((D₁ * (q.den : ℤ) ^ 2 : ℤ) : ℚ) = ((q.num ^ 2 * D₂ : ℤ) : ℚ))
    have hclear_n : D₁.natAbs * q.den ^ 2 = q.num.natAbs ^ 2 * D₂.natAbs := by
      simpa [Int.natAbs_mul, Int.natAbs_pow] using congrArg Int.natAbs hclear_z
    refine Nat.factorization_inj hn10 hn20 (Finsupp.ext fun p => ?_)
    have hl := congrArg (fun m => Nat.factorization m p) hclear_n
    rw [Nat.factorization_mul hn10 (pow_ne_zero 2 q.den_nz),
      Nat.factorization_mul (pow_ne_zero 2 (Int.natAbs_ne_zero.mpr (Rat.num_ne_zero.mpr hq))) hn20,
      Nat.factorization_pow, Nat.factorization_pow] at hl
    simp only [Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul] at hl
    have h1 := (Int.squarefree_natAbs.mpr hsq1).natFactorization_le_one p
    have h2 := (Int.squarefree_natAbs.mpr hsq2).natFactorization_le_one p
    omega
  rcases Int.natAbs_eq D₁ with h1 | h1 <;> rcases Int.natAbs_eq D₂ with h2 | h2 <;> omega

lemma threshold_rpow_one_seventh_div_log_sq {C : ℝ} (hC : 0 < C) (M : ℕ) :
    ∃ T₀ : ℝ, 2 ≤ T₀ ∧ ∀ T : ℝ, T₀ ≤ T →
      (M : ℝ) ≤ (C / 2) * T ^ ((1 : ℝ) / 7) / (Real.log T) ^ 2 := by
  let A : ℝ := 2 * 784 * (M : ℝ) / C + 1
  have hA0 : 0 ≤ A := by positivity
  refine ⟨max 2 (A ^ (14 : ℕ)), le_max_left _ _, fun T hT => ?_⟩
  have hT2 : 2 ≤ T := (le_max_left _ _).trans hT
  have hT0 : 0 < T := by linarith
  have hlog_pos : 0 < Real.log T := Real.log_pos (by linarith)
  have hlog_le : Real.log T ≤ 28 * T ^ ((1 : ℝ) / 28) := by
    linarith [Real.log_le_rpow_div hT0.le (show (0 : ℝ) < 1 / 28 by norm_num)]
  have hlog_sq : (Real.log T) ^ 2 ≤ 784 * T ^ ((1 : ℝ) / 14) := by
    have h2 : (T ^ ((1 : ℝ) / 28)) ^ 2 = T ^ ((1 : ℝ) / 14) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hT0.le]; norm_num
    nlinarith [pow_le_pow_left₀ hlog_pos.le hlog_le 2]
  have hT_rpow_ge : A ≤ T ^ ((1 : ℝ) / 14) := by
    have hA_eq : (A ^ (14 : ℕ)) ^ ((1 : ℝ) / 14) = A := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hA0]; norm_num
    linarith [Real.rpow_le_rpow (pow_nonneg hA0 14) ((le_max_right _ _).trans hT)
      (show (0 : ℝ) ≤ 1 / 14 by norm_num)]
  have hT_split : T ^ ((1 : ℝ) / 7) = T ^ ((1 : ℝ) / 14) * T ^ ((1 : ℝ) / 14) := by
    rw [← Real.rpow_add hT0]; norm_num
  have hT14_pos : 0 < T ^ ((1 : ℝ) / 14) := Real.rpow_pos_of_pos hT0 _
  have hfrac : T ^ ((1 : ℝ) / 14) / 784 ≤ T ^ ((1 : ℝ) / 7) / (Real.log T) ^ 2 := by
    rw [hT_split, div_le_div_iff₀ (by norm_num) (pow_pos hlog_pos 2)]
    nlinarith
  have hM_le : (M : ℝ) ≤ (C / 2) * (T ^ ((1 : ℝ) / 14) / 784) := by
    have hM' : (M : ℝ) = (C / 2) * ((2 * 784 * (M : ℝ) / C) / 784) := by field_simp [hC.ne']
    rw [hM']
    have : 2 * 784 * (M : ℝ) / C ≤ T ^ ((1 : ℝ) / 14) := by dsimp [A] at hT_rpow_ge; linarith
    gcongr
  calc (M : ℝ) ≤ (C / 2) * (T ^ ((1 : ℝ) / 14) / 784) := hM_le
    _ ≤ (C / 2) * (T ^ ((1 : ℝ) / 7) / (Real.log T) ^ 2) := by gcongr
    _ = (C / 2) * T ^ ((1 : ℝ) / 7) / (Real.log T) ^ 2 := by ring

private lemma nonCM_good_of_mestreBadConst_le (E : EllipticModelℤ) (hnoncm : E.IsNonCM)
    {p : ℕ} [Fact p.Prime] (hp : (mestreBadConst E).natAbs + 1 ≤ p) :
    ¬ ((p : ℤ) ∣ mestreBadConst E) ∧ 2 < p ∧ E.HasGoodReductionAt p ∧
      ¬ ((p : ℤ) ∣ E.a * E.b) ∧ ¬ ((p : ℤ) ∣ E.a * E.b * (4 * E.a ^ 3 + 27 * E.b ^ 2)) := by
  obtain ⟨ha0, hb0⟩ := nonCM_imp_ab_ne_zero E hnoncm
  have hnd := not_dvd_mestreBadConst_of_le ha0 hb0 hp
  have ⟨hp2, hgood, hna, hnb⟩ := (not_dvd_mestreBadConst_iff Fact.out).mp hnd
  have hpz : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp Fact.out
  refine ⟨hnd, hp2, hgood, fun hd => (hpz.dvd_or_dvd hd).elim hna hnb, fun hd => hnd ?_⟩
  simpa [mestreBadConst, mul_assoc] using dvd_mul_of_dvd_right hd 2

private lemma mestreBinaryForm_scale_rat (E : EllipticModelℤ) {p : ℕ} [hp : Fact p.Prime]
    {D u v z : ℤ} (hD0 : D ≠ 0) (hz0 : z ≠ 0) (hv : v ≡ 1 [ZMOD (p : ℤ) ^ 2])
    (hform : mestreBinaryForm E u v = D * z ^ 2) :
    v ≠ 0 ∧ let s : ℚ := (u : ℚ) / (v : ℚ);
      let D_s : ℚ := Polynomial.eval s (Polynomial.map (Int.castRingHom ℚ) (mestreG E));
      D_s ≠ 0 ∧ (D : ℚ) = ((v : ℚ) ^ 7 / (z : ℚ)) ^ 2 * D_s ∧ (v : ℚ) ^ 7 / (z : ℚ) ≠ 0 := by
  have hv0 : v ≠ 0 := fun h => by
    rw [h] at hv
    have hdvd1 : (p : ℤ) ^ 2 ∣ 1 := by simpa using (Int.modEq_iff_dvd.mp hv.symm).neg_right
    have hp2_ge : (2 : ℤ) ≤ p := by exact_mod_cast hp.out.two_le
    nlinarith [Int.le_of_dvd (by decide) hdvd1]
  refine ⟨hv0, ?_⟩
  dsimp only
  set s : ℚ := (u : ℚ) / (v : ℚ)
  set D_s : ℚ := Polynomial.eval s (Polynomial.map (Int.castRingHom ℚ) (mestreG E))
  have hbin : (mestreBinaryForm E u v : ℚ) = (v : ℚ) ^ 14 * D_s :=
    mestreBinaryForm_eq_eval_div E u hv0
  have hform_q : (D : ℚ) * (z : ℚ) ^ 2 = (v : ℚ) ^ 14 * D_s := by
    have hq : ((mestreBinaryForm E u v : ℤ) : ℚ) = ((D * z ^ 2 : ℤ) : ℚ) := by exact_mod_cast hform
    push_cast at hq; linarith
  have hvq0 : (v : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hv0
  have hzq0 : (z : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hz0
  have hDs_ne : D_s ≠ 0 := fun h0 => by
    rw [h0, mul_zero] at hform_q
    exact mul_ne_zero (Int.cast_ne_zero.mpr hD0) (pow_ne_zero 2 hzq0) hform_q
  refine ⟨hDs_ne, ?_, div_ne_zero (pow_ne_zero 7 hvq0) hzq0⟩
  field_simp [hvq0, hzq0]; linear_combination hform_q

end DensityAndStewartHelpers

section CoreKummerDensity

/-- Shared core for `theorem_1_7` and `theorem_1_2`: combines `theorem_6_1_padic_dense`
for unramified `p`-adic square classes (`d.valuation = 0`) with an explicit ramified-twist
oracle (`d.valuation = 1`) via `thm_1_6_single`. -/
private lemma kummer_dense_of_hypotheses_and_ramified
    (H : HypothesesH0ToH2) (h3 : HypothesisH3 H) (hnoncm : H.E.IsNonCM)
    (h_ram : ∀ (p : ℕ) [Fact p.Prime], 7 < p → H.E.HasGoodReductionAt p →
      ¬ ((p : ℤ) ∣ H.E.a * H.E.b) →
      H.E.frobeniusTrace p ≠ 1 → H.E.frobeniusTrace p ≠ -1 →
      ∀ d : ℚ_[p], d ≠ 0 → d.valuation = 1 →
        ∃ D : ℚ, D ≠ 0 ∧ IsSquare (d / (D : ℚ_[p])) ∧ IsPadicDenseTwist H.E p D) :
    ∃ P₀ : ℕ, ∀ (p : ℕ) [Fact p.Prime], P₀ ≤ p →
      H.E.frobeniusTrace p ≠ 1 → H.E.frobeniusTrace p ≠ -1 →
      Dense (Set.range (KumPoint.map (E := H.E) (algebraMap ℚ ℚ_[p]))) := by
  obtain ⟨P₆, _, h₆⟩ := theorem_6_1_padic_dense H h3 hnoncm
  refine ⟨max P₆ (max 8 ((mestreBadConst H.E).natAbs + 1)), fun p _ hp ht1 ht_neg1 => ?_⟩
  have ⟨_, _, hgood, hnab, _⟩ := nonCM_good_of_mestreBadConst_le H.E hnoncm
    (((le_max_right _ _).trans (le_max_right _ _)).trans hp)
  refine thm_1_6_single H.E p fun d hd0 hdv => ?_
  rcases hdv with hdv0 | hdv1
  · obtain ⟨s₀, hs₀⟩ := h₆ ((le_max_left _ _).trans hp) d hd0 hdv0
      (twist_not_dvd_card_of_frobeniusTrace_ne H.E hgood
        (by have := ((le_max_left _ _).trans (le_max_right _ _)).trans hp; omega)
        ht1 ht_neg1 (padicUnitMod_ne_zero d hd0 hdv0))
    exact ⟨_, hs₀ s₀ (by simp)⟩
  · exact h_ram p (by have := ((le_max_left _ _).trans (le_max_right _ _)).trans hp; omega)
      hgood hnab ht1 ht_neg1 d hd0 hdv1

end CoreKummerDensity

section MainTheorems

/-- **Theorem 1.7 (Theorem 7.1 of the paper):** Under hypotheses `(H0)–(H3)` for a non-CM
elliptic curve `H.E` (unconditional),
the rational points of `Kum(H.E × H.E)` are `p`-adically dense for all sufficiently large
primes `p` with `H.E.frobeniusTrace p ≠ ±1`. -/
theorem theorem_1_7
    (H : HypothesesH0ToH2) (h3 : HypothesisH3 H) (hnoncm : H.E.IsNonCM) :
    ∃ P₀ : ℕ, ∀ (p : ℕ) [Fact p.Prime], P₀ ≤ p →
      H.E.frobeniusTrace p ≠ 1 → H.E.frobeniusTrace p ≠ -1 →
      Dense (Set.range (KumPoint.map (E := H.E) (algebraMap ℚ ℚ_[p]))) :=
  kummer_dense_of_hypotheses_and_ramified H h3 hnoncm (fun p _ hp7 hgood hnab _ _ d hd0 hdv1 =>
    pannekoek_ramified_twist H.E p hp7 hgood hnab d hd0 hdv1)

/-- **Theorem 1.1 (Corollary 7.5 of the paper):** Let `E/ℚ` be an elliptic curve without CM.
Unconditionally, `Kum(E × E)(ℚ)` is
`p`-adically dense in `Kum(E × E)(ℚ_[p])` for all sufficiently large primes `p` such that
`E.frobeniusTrace p ≠ 1` and `E.frobeniusTrace p ≠ -1`. -/
theorem theorem_1_1
    (E : EllipticModelℤ) (hnoncm : E.IsNonCM) :
    ∃ P₀ : ℕ, ∀ (p : ℕ) [Fact p.Prime], P₀ ≤ p →
      E.frobeniusTrace p ≠ 1 → E.frobeniusTrace p ≠ -1 →
      Dense (Set.range (KumPoint.map (E := E) (algebraMap ℚ ℚ_[p]))) :=
  theorem_1_7 (mestreHypothesesH0ToH2OfNonCM E hnoncm)
    (mestreHypothesisH3_of_nonCM E hnoncm) hnoncm

/-- **Theorem 1.1 (density one):** Unconditionally,
the set of primes `p` at which `Kum(E × E)(ℚ)` is `p`-adically
dense has natural density `1` among all primes. -/
theorem theorem_1_1_density_one
    (E : EllipticModelℤ) (hnoncm : E.IsNonCM) :
    HasPrimeNaturalDensity
      {p : ℕ | p.Prime ∧ ∀ [Fact p.Prime],
        Dense (Set.range (KumPoint.map (E := E) (algebraMap ℚ ℚ_[p])))} 1 := by
  obtain ⟨P₀, hP₀⟩ := theorem_1_1 E hnoncm
  let P₁ : ℕ := max P₀ ((mestreBadConst E).natAbs + 1)
  refine hasPrimeNaturalDensity_eq_one_of_compl_le
    (serre_trace_ne_zero_density_zero E 1 one_ne_zero)
    (serre_trace_ne_zero_density_zero E (-1) (neg_ne_zero.mpr one_ne_zero))
    (P₁ := P₁) fun p hp hp_not => ?_
  by_cases hle : P₁ ≤ p
  · have : Fact p.Prime := ⟨hp⟩
    have hgood := (nonCM_good_of_mestreBadConst_le E hnoncm ((le_max_right _ _).trans hle)).2.2.1
    by_contra hcontr
    push Not at hcontr
    refine hp_not ⟨hp, fun [Fact p.Prime] => ?_⟩
    exact hP₀ p ((le_max_left _ _).trans hle)
      (fun h => hcontr.2.1 ⟨hgood, h⟩) (fun h => hcontr.2.2 ⟨hgood, h⟩)
  · exact Or.inl (Nat.lt_of_not_le hle)

/-- **Theorem 1.2 (Corollary 7.6 of the paper):** If `E/ℚ` is non-CM and has a nontrivial
rational `2`-torsion point, then unconditionally `Kum(E × E)(ℚ)` is
`p`-adically dense in `Kum(E × E)(ℚ_[p])` for all sufficiently large primes `p`. -/
theorem theorem_1_2 (E : EllipticModelℤ) (hnoncm : E.IsNonCM)
    (h2T : ∃ T : (E.toWeierstrassCurve ℚ).toAffine.Point, T ≠ 0 ∧ (2 : ℕ) • T = 0) :
    ∃ P₀ : ℕ, ∀ (p : ℕ) [Fact p.Prime], P₀ ≤ p →
      Dense (Set.range (KumPoint.map (E := E) (algebraMap ℚ ℚ_[p]))) := by
  obtain ⟨P₀, hP₀⟩ := kummer_dense_of_hypotheses_and_ramified
    (mestreHypothesesH0ToH2OfNonCM E hnoncm) (mestreHypothesisH3_of_nonCM E hnoncm) hnoncm
    fun p _ hp7 hgood _ _ _ d hd0 hdv1 =>
      prop_2_5_of_twoTorsion E h2T (Or.inl ⟨by omega, hgood⟩) d hd0 hdv1
  refine ⟨max P₀ ((mestreBadConst E).natAbs + 1), fun p _ hp => ?_⟩
  have hgood := (nonCM_good_of_mestreBadConst_le E hnoncm ((le_max_right _ _).trans hp)).2.2.1
  have ht := frobeniusTrace_ne_pm_one_of_twoTorsion E hgood h2T
  exact hP₀ p ((le_max_left _ _).trans hp) ht.1 ht.2

end MainTheorems

section Theorem18

open scoped Classical

section CastAndScaleHelpers

private lemma addEquiv_cast_trans {K : Type*} [Field K] {V₁ V₂ V₃ : WeierstrassCurve K}
    (e₁₂ : V₁ = V₂) (e₂₃ : V₂ = V₃) (x : V₁.toAffine.Point) :
    AddEquiv.cast (M := fun V : WeierstrassCurve K ↦ V.toAffine.Point) e₂₃
      (AddEquiv.cast (M := fun V : WeierstrassCurve K ↦ V.toAffine.Point) e₁₂ x) =
    AddEquiv.cast (M := fun V : WeierstrassCurve K ↦ V.toAffine.Point) (e₁₂.trans e₂₃) x := by
  subst e₁₂ e₂₃; rfl

private lemma addEquiv_cast_curve_eq_affine {K : Type*} [Field K]
    {W₁ W₂ : WeierstrassCurve K} (e : W₁ = W₂) (ea : W₁.toAffine = W₂.toAffine)
    (Q : W₁.toAffine.Point) :
    AddEquiv.cast (M := fun V : WeierstrassCurve K ↦ V.toAffine.Point) e Q =
      AddEquiv.cast (M := fun V : WeierstrassCurve.Affine K ↦ V.Point) ea Q := by
  subst e; rfl

private lemma point_baseChange_rat_padic_eq_mapAlong {p : ℕ} [Fact p.Prime]
    (W : WeierstrassCurve ℚ) (P : W.toAffine.Point) :
    WeierstrassCurve.Affine.Point.baseChange (W' := W.toAffine) ℚ ℚ_[p] P =
      WeierstrassCurve.Affine.Point.mapAlong (algebraMap ℚ ℚ_[p])
        (algebraMap ℚ ℚ_[p]).injective P := by
  rcases P with _ | ⟨x, y, h⟩
  · exact (WeierstrassCurve.Affine.Point.map_zero (W' := W.toAffine) (Algebra.ofId ℚ ℚ_[p])).trans
      (WeierstrassCurve.Affine.Point.mapAlong_zero _ _).symm
  · exact (WeierstrassCurve.Affine.Point.map_some (W' := W.toAffine) (Algebra.ofId ℚ ℚ_[p]) h).trans
      (WeierstrassCurve.Affine.Point.mapAlong_some _ _ h).symm

private lemma twistScaleEllipticPoint_symm_some (E : EllipticModelℤ) {K : Type*} [Field K]
    [DecidableEq K] (d₀ : K) (lam : Kˣ) {X Y : K}
    (h : (E.twistCurve d₀).toAffine.Nonsingular X Y) :
    ∃ h' : (E.twistCurve (d₀ * (lam : K) ^ 2)).toAffine.Nonsingular
        ((lam : K) ^ 2 * X) ((lam : K) ^ 3 * Y),
      (twistScaleEllipticPoint E d₀ lam).symm (.some X Y h) =
        .some ((lam : K) ^ 2 * X) ((lam : K) ^ 3 * Y) h' := by
  have hcast := point_addEquiv_cast_some (twistCurve_variableChange_mul_sq E d₀ lam).symm h
  have h' : (E.twistCurve (d₀ * (lam : K) ^ 2)).toAffine.Nonsingular
      ((lam : K) ^ 2 * X) ((lam : K) ^ 3 * Y) := by
    rw [WeierstrassCurve.Affine.nonsingular_iff] at h ⊢
    refine ⟨(WeierstrassCurve.Affine.equation_iff _ _).mpr ?_, ?_⟩
    · have heq := (WeierstrassCurve.Affine.equation_iff _ _).mp h.1
      simp only [EllipticModelℤ.twistCurve, zero_mul, add_zero] at heq ⊢
      linear_combination (lam : K) ^ 6 * heq
    · simp only [EllipticModelℤ.twistCurve, zero_mul, mul_zero, add_zero, sub_zero] at h ⊢
      rcases h.2 with hx | hy
      · exact Or.inl fun h0 => hx ((mul_eq_zero.mp (by linear_combination -h0 :
          (lam : K) ^ 4 * (3 * X ^ 2 + (E.a : K) * d₀ ^ 2) = 0)).resolve_left
          (pow_ne_zero 4 lam.ne_zero)).symm
      · exact Or.inr fun h0 => hy (by linear_combination (mul_eq_zero.mp (by linear_combination h0 :
          (lam : K) ^ 3 * (2 * Y) = 0)).resolve_left (pow_ne_zero 3 lam.ne_zero))
  refine ⟨h', (congrArg (WeierstrassCurve.Affine.Point.addEquivVariableChange
      (E.twistCurve (d₀ * (lam : K) ^ 2)) ⟨lam, 0, 0, 0⟩) hcast).trans ?_⟩
  rw [WeierstrassCurve.Affine.Point.coe_addEquivVariableChange,
    WeierstrassCurve.Affine.Point.equivVariableChange_some]
  simp only [zero_mul, mul_zero, add_zero]

private lemma evalPointPadic_cast_twist {E : EllipticModelℤ} {Crv : HyperellipticCurveData}
    (ϕ : OddMorphismData E Crv.g) {p : ℕ} [Fact p.Prime] (hp : ϕ.HasGoodReductionAt p)
    {d₁ d₂ : ℚ_[p]} (hd₁ : d₁ ≠ 0) (hd₂ : d₂ ≠ 0) (ed : d₁ = d₂)
    (pt₁ : HyperellipticAffinePoint (Crv.g.map (Int.castRingHom ℚ_[p])) d₁)
    (pt₂ : HyperellipticAffinePoint (Crv.g.map (Int.castRingHom ℚ_[p])) d₂)
    (ht : pt₁.t = pt₂.t) (hw : pt₁.w = pt₂.w) :
    AddEquiv.cast (M := fun V : WeierstrassCurve ℚ_[p] ↦ V.toAffine.Point)
        (congrArg E.twistCurve ed) (evalPointPadic ϕ hp hd₁ pt₁) =
      evalPointPadic ϕ hp hd₂ pt₂ := by
  subst ed; cases pt₁; cases pt₂; simp only at ht hw; subst ht hw; rfl

private lemma evalPointZMod_cast_twist {E : EllipticModelℤ} {Crv : HyperellipticCurveData}
    (ϕ : OddMorphismData E Crv.g) {p : ℕ} [Fact p.Prime] (hp : ϕ.HasGoodReductionAt p)
    {d₁ d₂ : ZMod p} (hd₁ : d₁ ≠ 0) (hd₂ : d₂ ≠ 0) (ed : d₁ = d₂)
    (pt₁ : HyperellipticAffinePoint (Crv.g.map (Int.castRingHom (ZMod p))) d₁)
    (pt₂ : HyperellipticAffinePoint (Crv.g.map (Int.castRingHom (ZMod p))) d₂)
    (ht : pt₁.t = pt₂.t) (hw : pt₁.w = pt₂.w) :
    AddEquiv.cast (M := fun V : WeierstrassCurve (ZMod p) ↦ V.toAffine.Point)
        (congrArg E.twistCurve ed) (evalPointZMod ϕ hp hd₁ pt₁) =
      evalPointZMod ϕ hp hd₂ pt₂ := by
  subst ed; cases pt₁; cases pt₂; simp only at ht hw; subst ht hw; rfl

private lemma poly_eval_ratCast_padic {p : ℕ} [Fact p.Prime] (g : Polynomial ℤ) (s : ℚ) :
    ((Polynomial.eval s (Polynomial.map (Int.castRingHom ℚ) g) : ℚ) : ℚ_[p]) =
      Polynomial.eval (s : ℚ_[p]) (Polynomial.map (Int.castRingHom ℚ_[p]) g) := by
  have hcomp : (algebraMap ℚ ℚ_[p]).comp (Int.castRingHom ℚ) = Int.castRingHom ℚ_[p] :=
    RingHom.ext_int _ _
  simpa [Polynomial.eval_map, hcomp] using
    Polynomial.hom_eval₂ g (Int.castRingHom ℚ) (algebraMap ℚ ℚ_[p]) s

end CastAndScaleHelpers

/-- Helper for `theorem_1_8`: from `theorem_6_1`'s output at `d₀ = 1 : ZMod p`, extract `s₀ : ℤ`
with `p ∤ (mestreG E).eval s₀` such that every `D ≠ 0` represented by `mestreBinaryForm H.E u v = D * z ^ 2`
with `z ≠ 0`, `u ≡ s₀ [ZMOD p ^ 2]`, `v ≡ 1 [ZMOD p ^ 2]` yields `IsPadicDenseTwist H.E p D`. -/
private lemma exists_s0_padicDenseTwist_of_congruence
    (H : HypothesesH0ToH2) (hg : H.C.g = mestreG H.E)
    (p : ℕ) [hp : Fact p.Prime]
    (hp2 : p ≠ 2) (hgood : H.E.HasGoodReductionAt p)
    (hp1 : H.ϕ₁.HasGoodReductionAt p) (hp2' : H.ϕ₂.HasGoodReductionAt p)
    (hndvd : ¬ p ∣ Nat.card (H.E.twistCurve (1 : ZMod p)).toAffine.Point)
    (ct : HyperellipticAffinePoint (H.C.g.map (Int.castRingHom (ZMod p))) 1)
    (hw0 : ct.w ≠ 0)
    (hunr1 : H.ϕ₁.IsUnramifiedAt hp1 one_ne_zero ct)
    (hgen : AddSubgroup.zmultiples (evalPointZMod H.ϕ₁ hp1 one_ne_zero ct) ⊔
        AddSubgroup.zmultiples (evalPointZMod H.ϕ₂ hp2' one_ne_zero ct) = ⊤) :
    ∃ s₀ : ℤ, ¬ ((p : ℤ) ∣ (mestreG H.E).eval s₀) ∧
      ∀ (D u v z : ℤ), D ≠ 0 → z ≠ 0 →
        u ≡ s₀ [ZMOD (p : ℤ) ^ 2] → v ≡ 1 [ZMOD (p : ℤ) ^ 2] →
        mestreBinaryForm H.E u v = D * z ^ 2 →
        IsPadicDenseTwist H.E p (D : ℚ) := by
  obtain ⟨s₀, hs₀_t, hs₀_ball⟩ :=
    prop_3_4_canon H.ϕ₁ hp1 one_ne_zero (1 : ℤ_[p]) (map_one _) ct hw0 hunr1 hndvd
  have hns : ¬ ((p : ℤ) ∣ (mestreG H.E).eval s₀) := fun hdvd => by
    have hz0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr hdvd
    have heval : Polynomial.eval ct.t (Polynomial.map (Int.castRingHom (ZMod p)) H.C.g) = 0 := by
      rw [← hs₀_t, hg]; simp [Polynomial.eval_map, hz0]
    exact hw0 (sq_eq_zero_iff.mp (by simpa [heval] using ct.eq))
  refine ⟨s₀, hns, fun D u v z hD0 hz0 hu hv hform => ?_⟩
  obtain ⟨hv0, hDs_ne, hD_scale, hv7z_ne⟩ := mestreBinaryForm_scale_rat H.E hD0 hz0 hv hform
  set s : ℚ := (u : ℚ) / (v : ℚ)
  set D_s : ℚ := Polynomial.eval s (Polynomial.map (Int.castRingHom ℚ) H.C.g)
  rw [← hg] at hDs_ne hD_scale
  rw [← isPadicDenseTwist_iff_of_eq_sq_mul H.E hDs_ne hD_scale hv7z_ne]
  have hv_zmod : (v : ℤ_[p]).toZMod = (1 : ZMod p) := by
    have h0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr
      (dvd_trans (dvd_pow_self _ (by decide : 2 ≠ 0)) (Int.modEq_iff_dvd.mp hv))
    push_cast at h0; simpa using (sub_eq_zero.mp h0).symm
  have hv_unit : IsUnit (v : ℤ_[p]) :=
    not_not.mp ((padicInt_toZMod_eq_zero_iff (v : ℤ_[p])).not.mp (by rw [hv_zmod]; exact one_ne_zero))
  let v_u : ℤ_[p]ˣ := hv_unit.unit
  let s' : ℤ_[p] := (u : ℤ_[p]) * ((v_u⁻¹ : ℤ_[p]ˣ) : ℤ_[p])
  have hv_inv_mul : (v : ℚ_[p]) * (((v_u⁻¹ : ℤ_[p]ˣ) : ℤ_[p]) : ℚ_[p]) = 1 := by
    rw [← show ((v_u : ℤ_[p]) : ℚ_[p]) = v by simp [v_u], ← PadicInt.coe_mul,
      Units.mul_inv, PadicInt.coe_one]
  have hs'_coe : (s' : ℚ_[p]) = (s : ℚ_[p]) := by
    have hv_inv : (((v_u⁻¹ : ℤ_[p]ˣ) : ℤ_[p]) : ℚ_[p]) = ((v : ℚ_[p]))⁻¹ :=
      mul_left_cancel₀ (Int.cast_ne_zero.mpr hv0)
        (by rw [hv_inv_mul, mul_inv_cancel₀ (Int.cast_ne_zero.mpr hv0)])
    simp [s', s, hv_inv, div_eq_mul_inv]
  have hnorm_s' : ‖(s' : ℚ_[p]) - (s₀ : ℚ_[p])‖ ≤ (p : ℝ) ^ (-2 : ℤ) := by
    have hp2_dvd : (p : ℤ) ^ 2 ∣ u - s₀ * v := by
      rw [show u - s₀ * v = -(s₀ - u) + s₀ * (1 - v) by ring]
      exact dvd_add (Int.modEq_iff_dvd.mp hu).neg_right
        (dvd_mul_of_dvd_right (Int.modEq_iff_dvd.mp hv) s₀)
    obtain ⟨k, hk⟩ := hp2_dvd
    have hk_p : (u : ℚ_[p]) - (s₀ : ℚ_[p]) * (v : ℚ_[p]) = (p : ℚ_[p]) ^ 2 * (k : ℚ_[p]) := by
      exact_mod_cast hk
    have hdiff : (s' : ℚ_[p]) - (s₀ : ℚ_[p]) =
        ((p : ℚ_[p]) ^ 2 * (k : ℚ_[p])) * (((v_u⁻¹ : ℤ_[p]ˣ) : ℤ_[p]) : ℚ_[p]) := by
      rw [← hk_p]; simp only [s', PadicInt.coe_mul, PadicInt.coe_intCast]
      calc (u : ℚ_[p]) * (((v_u⁻¹ : ℤ_[p]ˣ) : ℤ_[p]) : ℚ_[p]) - (s₀ : ℚ_[p])
          = (u : ℚ_[p]) * (((v_u⁻¹ : ℤ_[p]ˣ) : ℤ_[p]) : ℚ_[p]) -
              (s₀ : ℚ_[p]) * ((v : ℚ_[p]) * (((v_u⁻¹ : ℤ_[p]ˣ) : ℤ_[p]) : ℚ_[p])) := by
            rw [hv_inv_mul, mul_one]
        _ = _ := by ring
    rw [hdiff, norm_mul, norm_mul, norm_pow, Padic.norm_p, inv_pow,
      show ((p : ℝ) ^ (2 : ℕ))⁻¹ = (p : ℝ) ^ (-2 : ℤ) by rw [zpow_neg]; norm_cast]
    calc _ ≤ (p : ℝ) ^ (-2 : ℤ) * 1 * 1 := by
          gcongr; exact PadicInt.norm_le_one (k : ℤ_[p]); exact PadicInt.norm_le_one ((v_u⁻¹ : ℤ_[p]ˣ) : ℤ_[p])
      _ = _ := by ring
  obtain ⟨w', hw'_zmod, hw'_eq, hmem_Q, _, _, x, y, hN_ns, hN_eq, hxy_norm⟩ := hs₀_ball s' hnorm_s'
  have hw'_norm1 : ‖(w' : ℚ_[p])‖ = 1 := PadicInt.isUnit_iff.mp
    (not_not.mp ((padicInt_toZMod_eq_zero_iff w').not.mp (by rw [hw'_zmod]; exact hw0)))
  have hw'_q_ne : (w' : ℚ_[p]) ≠ 0 := fun h0 => by rw [h0, norm_zero] at hw'_norm1; linarith
  let d₁ : ℤ_[p] := w' ^ 2
  have hd₁_zmod : PadicInt.toZMod d₁ ≠ 0 := by simp [d₁, hw'_zmod, hw0]
  have hd₁_eq : (d₁ : ℚ_[p]) = (D_s : ℚ_[p]) := by
    have hp_eval := padic_pt_eq hw'_eq
    simp only [PadicInt.coe_one, one_mul, hs'_coe] at hp_eval
    dsimp [d₁]; rw [hp_eval, ← poly_eval_ratCast_padic]
  let pt_rat : HyperellipticAffinePoint (Polynomial.map (Int.castRingHom ℚ) H.C.g) D_s :=
    { t := s, w := 1, eq := by simp [D_s] }
  let R₁ := evalPointRat H.ϕ₁ hp1 hDs_ne pt_rat
  let R₂ := evalPointRat H.ϕ₂ hp2' hDs_ne pt_rat
  let H_rat : AddSubgroup (H.E.twistCurve D_s).toAffine.Point := AddSubgroup.closure {R₁, R₂}
  have hR₁_mem : R₁ ∈ H_rat := AddSubgroup.subset_closure (by simp)
  have hR₂_mem : R₂ ∈ H_rat := AddSubgroup.subset_closure (by simp)
  let lam : ℚ_[p]ˣ := Units.mk0 (w' : ℚ_[p]) hw'_q_ne
  let lam₀ : (ZMod p)ˣ := Units.mk0 ct.w hw0
  have hDs_p_ne : (D_s : ℚ_[p]) ≠ 0 := by exact_mod_cast hDs_ne
  have hs'_toZMod : PadicInt.toZMod s' = ct.t := by
    have hu_zmod : (u : ZMod p) = ct.t := by
      have h0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr
        (dvd_trans (dvd_pow_self _ (by decide : 2 ≠ 0)) (Int.modEq_iff_dvd.mp hu))
      push_cast at h0; rw [hs₀_t] at h0; exact (sub_eq_zero.mp h0).symm
    have hvu_inv : PadicInt.toZMod ((v_u⁻¹ : ℤ_[p]ˣ) : ℤ_[p]) = 1 := by
      have h1 : PadicInt.toZMod (v_u : ℤ_[p]) * PadicInt.toZMod ((v_u⁻¹ : ℤ_[p]ˣ) : ℤ_[p]) = 1 := by
        rw [← map_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one, map_one]
      rw [hv_unit.unit_spec, hv_zmod, one_mul] at h1; exact h1
    simp [s', hvu_inv, hu_zmod]
  let ptQp_rat : HyperellipticAffinePoint (Polynomial.map (Int.castRingHom ℚ_[p]) H.C.g) (D_s : ℚ_[p]) :=
    { t := (s : ℚ_[p]), w := 1,
      eq := by simpa [D_s, one_pow, mul_one] using poly_eval_ratCast_padic (p := p) H.C.g s }
  let ψ := (twistCurveBaseChangeContinuousAddEquiv H.E D_s).toAddEquiv.trans
    (AddEquiv.cast (congrArg WeierstrassCurve.toAffine
      (twistCurve_rat_baseChange_eq_padicInt H.E (p := p) hd₁_eq)))
  have hψ_eval : ∀ (ϕ : OddMorphismData H.E H.C.g) (hpϕ : ϕ.HasGoodReductionAt p),
      ψ ((WeierstrassCurve.Affine.Point.baseChange (W' := (H.E.twistCurve D_s).toAffine) ℚ ℚ_[p])
          (evalPointRat ϕ hpϕ hDs_ne pt_rat)) =
        AddEquiv.cast (M := fun V : WeierstrassCurve ℚ_[p] ↦ V.toAffine.Point)
          (twistCurve_rat_baseChange_eq_padicInt H.E (p := p) hd₁_eq)
          (evalPointPadic ϕ hpϕ hDs_p_ne ptQp_rat) := by
    intro ϕ hpϕ
    dsimp only [ψ, AddEquiv.trans_apply]
    change AddEquiv.cast _ (AddEquiv.cast (H.E.twistCurve_baseChange ℚ ℚ_[p] D_s) _) = _
    congr 1
    refine (congrArg (AddEquiv.cast (H.E.twistCurve_baseChange ℚ ℚ_[p] D_s))
      (point_baseChange_rat_padic_eq_mapAlong _ _)).trans ?_
    refine (addEquiv_cast_curve_eq_affine _ (by ext <;> simp [EllipticModelℤ.twistCurve]) _).trans ?_
    exact evalPointRat_baseChange ϕ hpϕ hDs_ne pt_rat
  have : ((H.E.twistCurve (1 : ℤ_[p])).map PadicInt.toZMod).IsElliptic := by
    rw [twistCurve_map_toZMod_eq]; exact H.E.isElliptic_twist_zmod hgood (by simp : (1 : ℤ_[p]).toZMod ≠ 0)
  have : ((H.E.twistCurve d₁).map PadicInt.toZMod).IsElliptic := by
    rw [twistCurve_map_toZMod_eq]; exact H.E.isElliptic_twist_zmod hgood hd₁_zmod
  refine lemma_3_3 hgood d₁ hd₁_zmod hd₁_eq H_rat R₁ hR₁_mem
    (N := Nat.card (H.E.twistCurve (1 : ZMod p)).toAffine.Point) ?_ ?_
  · have hscale_eq : (1 : ℚ_[p]) * (lam : ℚ_[p]) ^ 2 = (D_s : ℚ_[p]) := by
      simpa [lam, d₁, one_mul] using hd₁_eq
    have h1lam_ne : (1 : ℚ_[p]) * (lam : ℚ_[p]) ^ 2 ≠ 0 := by rw [hscale_eq]; exact hDs_p_ne
    let ptQp : HyperellipticAffinePoint (Polynomial.map (Int.castRingHom ℚ_[p]) H.C.g) (1 : ℚ_[p]) :=
      { t := (s' : ℚ_[p]), w := (w' : ℚ_[p]),
        eq := by simpa [PadicInt.coe_one] using padic_pt_eq hw'_eq }
    let ptQp_scale : HyperellipticAffinePoint (Polynomial.map (Int.castRingHom ℚ_[p]) H.C.g)
        ((1 : ℚ_[p]) * (lam : ℚ_[p]) ^ 2) :=
      { t := (s : ℚ_[p]), w := 1, eq := by rw [hscale_eq]; exact ptQp_rat.eq }
    have hpt_tw : (HyperellipticAffinePoint.twistScale (Polynomial.map (Int.castRingHom ℚ_[p]) H.C.g) 1 lam)
        ptQp_scale = ptQp := by
      ext <;> dsimp [HyperellipticAffinePoint.twistScale, ptQp_scale, ptQp] <;> simp [hs'_coe, lam]
    have h_P1_symm : evalPointPadic H.ϕ₁ hp1 h1lam_ne ptQp_scale =
        (twistScaleEllipticPoint H.E (1 : ℚ_[p]) lam).symm (evalPointPadic H.ϕ₁ hp1 one_ne_zero ptQp) :=
      (twistScaleEllipticPoint H.E (1 : ℚ_[p]) lam).eq_symm_apply.mpr (by rw [evalPointPadic_twistScale, hpt_tw])
    have h_R₁_eq : ψ ((WeierstrassCurve.Affine.Point.baseChange (W' := (H.E.twistCurve D_s).toAffine) ℚ ℚ_[p]) R₁) =
        AddEquiv.cast (M := fun V : WeierstrassCurve ℚ_[p] ↦ V.toAffine.Point)
          ((congrArg H.E.twistCurve hscale_eq).trans (twistCurve_rat_baseChange_eq_padicInt H.E (p := p) hd₁_eq))
          ((twistScaleEllipticPoint H.E (1 : ℚ_[p]) lam).symm (evalPointPadic H.ϕ₁ hp1 one_ne_zero ptQp)) := by
      rw [hψ_eval H.ϕ₁ hp1,
        (evalPointPadic_cast_twist H.ϕ₁ hp1 h1lam_ne hDs_p_ne hscale_eq ptQp_scale ptQp_rat rfl rfl).symm,
        addEquiv_cast_trans, h_P1_symm]
    let N := Nat.card (H.E.twistCurve (1 : ZMod p)).toAffine.Point
    have h_NQ1_some : ∃ hN_ns', N • evalPointPadic H.ϕ₁ hp1 one_ne_zero ptQp =
        WeierstrassCurve.Affine.Point.some x y hN_ns' := by
      have h1_curve : (H.E.twistCurve (1 : ℤ_[p])).baseChange ℚ_[p] = H.E.twistCurve (1 : ℚ_[p]) :=
        (twistCurve_baseChange_padicInt_eq H.E (1 : ℤ_[p])).trans (congrArg H.E.twistCurve PadicInt.coe_one)
      have h_Q : evalPointPadic H.ϕ₁ hp1 one_ne_zero ptQp =
          AddEquiv.cast (M := fun V : WeierstrassCurve ℚ_[p] ↦ V.toAffine.Point) h1_curve
            (AddEquiv.cast (M := fun V : WeierstrassCurve ℚ_[p] ↦ V.toAffine.Point)
              (twistCurve_baseChange_padicInt_eq H.E (1 : ℤ_[p])).symm
              (evalPointPadic H.ϕ₁ hp1 (by simp : ((1 : ℤ_[p]) : ℚ_[p]) ≠ 0)
                { t := (s' : ℚ_[p]), w := (w' : ℚ_[p]),
                  eq := by simpa [PadicInt.coe_one] using padic_pt_eq hw'_eq })) := by
        rw [addEquiv_cast_trans]
        exact (evalPointPadic_cast_twist H.ϕ₁ hp1 (by simp : ((1 : ℤ_[p]) : ℚ_[p]) ≠ 0)
          one_ne_zero PadicInt.coe_one _ ptQp rfl rfl).symm
      rw [h_Q, ← map_nsmul, hN_eq]; exact ⟨_, point_addEquiv_cast_some h1_curve hN_ns⟩
    obtain ⟨hN_ns', h_NQ1_eq⟩ := h_NQ1_some
    obtain ⟨h_tw_ns, h_tw_eq⟩ := twistScaleEllipticPoint_symm_some H.E (1 : ℚ_[p]) lam hN_ns'
    have hNP_eq : N • ψ ((WeierstrassCurve.Affine.Point.baseChange
          (W' := (H.E.twistCurve D_s).toAffine) ℚ ℚ_[p]) R₁) =
        WeierstrassCurve.Affine.Point.some ((lam : ℚ_[p]) ^ 2 * x) ((lam : ℚ_[p]) ^ 3 * y)
          (by rw [← (congrArg H.E.twistCurve hscale_eq).trans
            (twistCurve_rat_baseChange_eq_padicInt H.E (p := p) hd₁_eq)]; exact h_tw_ns) := by
      rw [h_R₁_eq, ← map_nsmul, ← map_nsmul, h_NQ1_eq, h_tw_eq, point_addEquiv_cast_some]
    have hQ_x_gt : 1 < ‖x‖ := by
      rcases (mem_kerReductionPadic_iff (H.E.twistCurve (1 : ℤ_[p])) _).mp hmem_Q with h0 | h1
      · rw [h0] at hN_eq; cases hN_eq
      · rwa [hN_eq, WeierstrassCurve.Affine.Point.xCoord_some] at h1
    have hNP_mem : N • ψ ((WeierstrassCurve.Affine.Point.baseChange
          (W' := (H.E.twistCurve D_s).toAffine) ℚ ℚ_[p]) R₁) ∈ kerReductionPadic (H.E.twistCurve d₁) := by
      rw [mem_kerReductionPadic_iff]; refine Or.inr ?_
      rw [hNP_eq, WeierstrassCurve.Affine.Point.xCoord_some, norm_mul, norm_pow]
      simpa [lam, hw'_norm1] using hQ_x_gt
    have hnorm_NP : ‖-((lam : ℚ_[p]) ^ 2 * x) / ((lam : ℚ_[p]) ^ 3 * y)‖ = (p : ℝ)⁻¹ := by
      rw [show -((lam : ℚ_[p]) ^ 2 * x) / ((lam : ℚ_[p]) ^ 3 * y) = ((lam : ℚ_[p])⁻¹) * (-x / y) by
        field_simp [lam.ne_zero], norm_mul, norm_inv, show ‖(lam : ℚ_[p])‖ = 1 from hw'_norm1,
        inv_one, one_mul, hxy_norm]
    exact ⟨hNP_mem, (dense_range_zsmul_ker_of_norm_eq_inv hp2 (H.E.twistCurve d₁) ⟨_, hNP_mem⟩ hNP_eq hnorm_NP).2⟩
  · let φ_red := (padicReductionHom (H.E.twistCurve d₁)).comp
      (ψ.toAddMonoidHom.comp (WeierstrassCurve.Affine.Point.baseChange (W' := (H.E.twistCurve D_s).toAffine) ℚ ℚ_[p]))
    let ptℤ_rat : HyperellipticAffinePoint (Polynomial.map (Int.castRingHom ℤ_[p]) H.C.g) d₁ :=
      { t := s', w := 1, eq := by simpa [d₁] using hw'_eq }
    let ptZ_rat : HyperellipticAffinePoint (Polynomial.map (Int.castRingHom (ZMod p)) H.C.g)
        (PadicInt.toZMod d₁) :=
      { t := PadicInt.toZMod ptℤ_rat.t, w := PadicInt.toZMod ptℤ_rat.w, eq := by
          have hcomp : PadicInt.toZMod.comp (Int.castRingHom ℤ_[p]) = Int.castRingHom (ZMod p) :=
            RingHom.ext_int _ _
          simpa [Polynomial.eval_map, Polynomial.hom_eval₂, hcomp] using congrArg PadicInt.toZMod ptℤ_rat.eq }
    let e_map : ((H.E.twistCurve d₁).map PadicInt.toZMod).toAffine.Point ≃+
        (H.E.twistCurve (PadicInt.toZMod d₁)).toAffine.Point :=
      AddEquiv.cast (congrArg WeierstrassCurve.toAffine (twistCurve_map_toZMod_eq H.E d₁))
    have hd₁_scale : (1 : ZMod p) * (lam₀ : ZMod p) ^ 2 = PadicInt.toZMod d₁ := by simp [d₁, lam₀, hw'_zmod]
    let e_tw : (H.E.twistCurve (PadicInt.toZMod d₁)).toAffine.Point ≃+
        (H.E.twistCurve (1 : ZMod p)).toAffine.Point :=
      (AddEquiv.cast (congrArg WeierstrassCurve.toAffine (by rw [hd₁_scale]))).trans
        (twistScaleEllipticPoint H.E (1 : ZMod p) lam₀)
    have hred_eq : ∀ (ϕ : OddMorphismData H.E H.C.g) (hpϕ : ϕ.HasGoodReductionAt p),
        e_tw (e_map (φ_red (evalPointRat ϕ hpϕ hDs_ne pt_rat))) = evalPointZMod ϕ hpϕ one_ne_zero ct := by
      intro ϕ hpϕ
      have hd₁_p_ne : (d₁ : ℚ_[p]) ≠ 0 := by rw [hd₁_eq]; exact hDs_p_ne
      let ptQ_padic : HyperellipticAffinePoint (Polynomial.map (Int.castRingHom ℚ_[p]) H.C.g) (d₁ : ℚ_[p]) :=
        { t := ↑ptℤ_rat.t, w := ↑ptℤ_rat.w, eq := by
            simp only [ptℤ_rat, PadicInt.coe_one, one_pow, mul_one, hd₁_eq, hs'_coe]
            simpa [D_s] using poly_eval_ratCast_padic (p := p) H.C.g s }
      have hpsi_eq : ψ ((WeierstrassCurve.Affine.Point.baseChange (W' := (H.E.twistCurve D_s).toAffine) ℚ ℚ_[p])
            (evalPointRat ϕ hpϕ hDs_ne pt_rat)) =
          AddEquiv.cast (M := fun V : WeierstrassCurve ℚ_[p] ↦ V.toAffine.Point)
            (twistCurve_baseChange_padicInt_eq H.E d₁).symm (evalPointPadic ϕ hpϕ hd₁_p_ne ptQ_padic) := by
        rw [hψ_eval ϕ hpϕ, (evalPointPadic_cast_twist ϕ hpϕ hd₁_p_ne hDs_p_ne hd₁_eq ptQ_padic ptQp_rat
          hs'_coe (by simp [ptQ_padic, ptℤ_rat, ptQp_rat])).symm, addEquiv_cast_trans]
      have hmap_eq : e_map (φ_red (evalPointRat ϕ hpϕ hDs_ne pt_rat)) = evalPointZMod ϕ hpϕ hd₁_zmod ptZ_rat := by
        change e_map (padicReductionHom (H.E.twistCurve d₁)
          (ψ ((WeierstrassCurve.Affine.Point.baseChange (W' := (H.E.twistCurve D_s).toAffine) ℚ ℚ_[p])
            (evalPointRat ϕ hpϕ hDs_ne pt_rat)))) = _
        rw [hpsi_eq]; exact padicReductionHom_evalPointPadic ϕ hpϕ hd₁_zmod ptℤ_rat
      let ptZ_scale : HyperellipticAffinePoint (Polynomial.map (Int.castRingHom (ZMod p)) H.C.g)
          ((1 : ZMod p) * (lam₀ : ZMod p) ^ 2) :=
        { t := ptZ_rat.t, w := ptZ_rat.w, eq := by rw [hd₁_scale]; exact ptZ_rat.eq }
      have hptZ_tw : (HyperellipticAffinePoint.twistScale (Polynomial.map (Int.castRingHom (ZMod p)) H.C.g)
          1 lam₀) ptZ_scale = ct := by
        ext <;> dsimp [HyperellipticAffinePoint.twistScale, ptZ_scale, ptZ_rat, ptℤ_rat] <;>
          simp [hs'_toZMod, lam₀]
      have hcast_z : AddEquiv.cast (congrArg WeierstrassCurve.toAffine (by rw [hd₁_scale]))
          (evalPointZMod ϕ hpϕ hd₁_zmod ptZ_rat) =
          evalPointZMod ϕ hpϕ (by rw [hd₁_scale]; exact hd₁_zmod) ptZ_scale :=
        (addEquiv_cast_curve_eq_affine (congrArg H.E.twistCurve hd₁_scale.symm)
          (congrArg WeierstrassCurve.toAffine (by rw [hd₁_scale])) _).symm.trans
          (evalPointZMod_cast_twist ϕ hpϕ hd₁_zmod (by rw [hd₁_scale]; exact hd₁_zmod)
            hd₁_scale.symm ptZ_rat ptZ_scale rfl rfl)
      dsimp only [e_tw, AddEquiv.trans_apply]; rw [hmap_eq, hcast_z, evalPointZMod_twistScale, hptZ_tw]
    let e_all := e_map.trans e_tw
    have he1 : e_all (φ_red R₁) = evalPointZMod H.ϕ₁ hp1 one_ne_zero ct := hred_eq H.ϕ₁ hp1
    have he2 : e_all (φ_red R₂) = evalPointZMod H.ϕ₂ hp2' one_ne_zero ct := hred_eq H.ϕ₂ hp2'
    rw [eq_top_iff]; intro y _
    have hy_top : e_all y ∈ AddSubgroup.zmultiples (evalPointZMod H.ϕ₁ hp1 one_ne_zero ct) ⊔
        AddSubgroup.zmultiples (evalPointZMod H.ϕ₂ hp2' one_ne_zero ct) := by rw [hgen]; trivial
    rcases AddSubgroup.mem_sup.mp hy_top with ⟨y₁, hy₁, y₂, hy₂, hy_sum⟩
    rcases AddSubgroup.mem_zmultiples_iff.mp hy₁ with ⟨k₁, rfl⟩
    rcases AddSubgroup.mem_zmultiples_iff.mp hy₂ with ⟨k₂, rfl⟩
    have hy_eq : y = k₁ • φ_red R₁ + k₂ • φ_red R₂ := e_all.injective <| by
      rw [map_add, map_zsmul, map_zsmul, he1, he2]; exact hy_sum.symm
    rw [hy_eq]
    exact AddSubgroup.add_mem _ (AddSubgroup.zsmul_mem _ (AddSubgroup.mem_map_of_mem φ_red hR₁_mem) k₁)
      (AddSubgroup.zsmul_mem _ (AddSubgroup.mem_map_of_mem φ_red hR₂_mem) k₂)

/-- **Theorem 1.8 (Corollary 7.7 of the paper):** For non-CM `E` and `p ≫_E 1` with
`E.frobeniusTrace p ≠ 1`, unconditionally,
there are `≫_{E,p} T^(1/7) / (log T)^2` squarefree integers `D` with `0 < |D| < T` such that
`E^(D)(ℚ)` has rank `≥ 2` and is `p`-adically dense in `E^(D)(ℚ_[p])`. -/
theorem theorem_1_8
    (E : EllipticModelℤ) (hnoncm : E.IsNonCM) :
    ∃ P₀ : ℕ, ∀ (p : ℕ) [Fact p.Prime], P₀ ≤ p → E.frobeniusTrace p ≠ 1 →
      ∃ C : ℝ, 0 < C ∧ ∃ T₀ : ℝ, 2 ≤ T₀ ∧ ∀ T : ℝ, T₀ ≤ T →
        ∃ S : Finset ℤ,
          (∀ D ∈ S, Squarefree D ∧ 0 < |D| ∧ (|D| : ℝ) < T ∧
            HasRankAtLeastTwo (E.twistCurve (D : ℚ)) ∧ IsPadicDenseTwist E p (D : ℚ)) ∧
          C * T ^ ((1 : ℝ) / 7) / (Real.log T) ^ 2 ≤ (S.card : ℝ) := by
  let H := mestreHypothesesH0ToH2OfNonCM E hnoncm
  have h3 := mestreHypothesisH3_of_nonCM E hnoncm
  obtain ⟨ha0, hb0⟩ := nonCM_imp_ab_ne_zero E hnoncm
  obtain ⟨c₆, _, P₆, _, h₆⟩ := theorem_6_1 H h3 hnoncm
  refine ⟨max P₆ (max 8 ((mestreBadConst E).natAbs + 1)), fun p _ hp ht1 => ?_⟩
  have ⟨_, hp2_gt, hgood, _, hnabd⟩ := nonCM_good_of_mestreBadConst_le E hnoncm
    (((le_max_right _ _).trans (le_max_right _ _)).trans hp)
  have hndvd : ¬ p ∣ Nat.card (E.twistCurve (1 : ZMod p)).toAffine.Point :=
    twist_one_not_dvd_card_of_frobeniusTrace_ne_one E hgood
      (by have := ((le_max_left _ _).trans (le_max_right _ _)).trans hp; omega) ht1
  obtain ⟨hp1, hp2', _, t₀, ht₀, hunr1, hgen, _⟩ := h₆ ((le_max_left _ _).trans hp) one_ne_zero hndvd
  have ht_good : t₀ ∈ goodTSet (Polynomial.map (Int.castRingHom (ZMod p)) H.C.g) 1 :=
    (Finset.mem_filter.mp ht₀).1
  let ct := chosenPoint (Polynomial.map (Int.castRingHom (ZMod p)) H.C.g) 1 ht_good
  obtain ⟨s₀, hns, hdense_cong⟩ := exists_s0_padicDenseTwist_of_congruence H rfl p hp2_gt.ne' hgood
    hp1 hp2' hndvd ct (chosenW_ne_zero _ _ ht_good) hunr1 hgen
  obtain ⟨badS, hbadS⟩ := mestre_rank_at_least_two_off_finite E ha0 hb0
  obtain ⟨C₁, hC₁, T₁, hT₁, hS₁⟩ :=
    mestre_squarefree_values_congruence E ha0 hb0 p Fact.out hp2_gt hnabd s₀ hns
  obtain ⟨T₂, hT₂, hthresh⟩ := threshold_rpow_one_seventh_div_log_sq hC₁ badS.card
  refine ⟨C₁ / 2, by positivity, max T₁ T₂, le_trans hT₁ (le_max_left _ _), fun T hT => ?_⟩
  obtain ⟨S₀, hS₀_mem, hS₀_card⟩ := hS₁ T ((le_max_left _ _).trans hT)
  let S : Finset ℤ := S₀.filter (fun D =>
    HasRankAtLeastTwo (E.twistCurve (D : ℚ)) ∧ IsPadicDenseTwist E p (D : ℚ))
  refine ⟨S, fun D hD => ?_, ?_⟩
  · have hD' := Finset.mem_filter.mp hD
    obtain ⟨hsq, hpos, hlt, _⟩ := hS₀_mem D hD'.1
    exact ⟨hsq, hpos, hlt, hD'.2.1, hD'.2.2⟩
  · have hdiff_sub : ∀ D ∈ S₀ \ S, ∃ s ∈ badS, ∃ q : ℚ, q ≠ 0 ∧
        (D : ℚ) = q ^ 2 * Polynomial.eval₂ (Int.castRingHom ℚ) s (mestreG E) := by
      intro D hD
      rcases Finset.mem_sdiff.mp hD with ⟨hDS₀, hDnS⟩
      obtain ⟨_, hpos, _, u, v, z, hz0, hu, hv, hform⟩ := hS₀_mem D hDS₀
      have hD0 : D ≠ 0 := abs_pos.mp hpos
      obtain ⟨_, hDs_ne, hD_scale, hv7z_ne⟩ := mestreBinaryForm_scale_rat E hD0 hz0 hv hform
      set s : ℚ := (u : ℚ) / (v : ℚ)
      set D_s : ℚ := Polynomial.eval₂ (Int.castRingHom ℚ) s (mestreG E)
      rw [Polynomial.eval_map] at hDs_ne hD_scale
      have hnot_rank : ¬ HasRankAtLeastTwo (E.twistCurve (D : ℚ)) := fun hr =>
        hDnS (Finset.mem_filter.mpr ⟨hDS₀, hr, hdense_cong D u v z hD0 hz0 hu hv hform⟩)
      have hs_bad : s ∈ badS := by
        by_contra hns_bad
        exact hnot_rank (hasRankAtLeastTwo_of_eq_sq_mul E hDs_ne hD_scale hv7z_ne
          (hbadS s hns_bad hDs_ne))
      exact ⟨s, hs_bad, (v : ℚ) ^ 7 / (z : ℚ), hv7z_ne, hD_scale⟩
    let g : ℤ → ℚ := fun D => if h : D ∈ S₀ \ S then (hdiff_sub D h).choose else 0
    have hdiff_le_bad : (S₀ \ S).card ≤ badS.card := by
      refine Finset.card_le_card_of_injOn g
        (fun D hD => by
          have hD' := Finset.mem_coe.mp hD
          simp only [g, hD', ↓reduceDIte]
          exact (hdiff_sub D hD').choose_spec.1)
        (fun D₁ hD₁ D₂ hD₂ heq => ?_)
      have hD₁' := Finset.mem_coe.mp hD₁
      have hD₂' := Finset.mem_coe.mp hD₂
      obtain ⟨q₁, hq₁, hEq₁⟩ := (hdiff_sub D₁ hD₁').choose_spec.2
      obtain ⟨q₂, hq₂, hEq₂⟩ := (hdiff_sub D₂ hD₂').choose_spec.2
      have hg₁ : g D₁ = (hdiff_sub D₁ hD₁').choose := by simp only [g, hD₁', ↓reduceDIte]
      have hg₂ : g D₂ = (hdiff_sub D₂ hD₂').choose := by simp only [g, hD₂', ↓reduceDIte]
      rw [← hg₁, heq] at hEq₁
      rw [← hg₂] at hEq₂
      have hrel : (D₁ : ℚ) = (q₁ / q₂) ^ 2 * (D₂ : ℚ) := by rw [hEq₁, hEq₂]; field_simp [hq₂]
      have h1 := hS₀_mem D₁ (Finset.mem_sdiff.mp hD₁').1
      have h2 := hS₀_mem D₂ (Finset.mem_sdiff.mp hD₂').1
      exact squarefree_eq_of_rat_mul_sq h1.1 h2.1 h1.2.1 h2.2.1 (div_ne_zero hq₁ hq₂) hrel
    have hcard_split : S₀.card = S.card + (S₀ \ S).card := by
      rw [← Finset.card_sdiff_add_card_inter S₀ S,
        Finset.inter_eq_right.mpr (Finset.filter_subset _ _), add_comm]
    have hS₀_le : (S₀.card : ℝ) ≤ (S.card : ℝ) + (badS.card : ℝ) := by
      exact_mod_cast (by omega : S₀.card ≤ S.card + badS.card)
    have hbad_le := hthresh T ((le_max_right _ _).trans hT)
    linarith [show C₁ * T ^ ((1 : ℝ) / 7) / (Real.log T) ^ 2 -
      C₁ / 2 * T ^ ((1 : ℝ) / 7) / (Real.log T) ^ 2 =
      C₁ / 2 * T ^ ((1 : ℝ) / 7) / (Real.log T) ^ 2 by ring]

end Theorem18

end Kummer
