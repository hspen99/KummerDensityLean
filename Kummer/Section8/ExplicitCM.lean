/-
Copyright (c) 2026 Kummer Formalisation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Kummer.Section8.ExplicitCM.Part1
public import Kummer.External
public import Kummer.Section2.KummerSurface
public import Kummer.Section2.Twists
public import Kummer.Section3.Part2
import TauCeti.NumberTheory.Padics.PadicIntegers

/-!
# Section 8.2: Proposition 8.10 and Theorem 1.4 (`ExplicitCM.lean`)

This module proves:
- **`prop_8_10`** (ZERO external typeclasses): for every prime `p ≥ 10^10` with `p % 4 = 1`
  and every `d : (ZMod p)ˣ`, there exists `(t, w)` on `w² = d⁻¹ g(t)` with `t(t⁴ - 1) ≠ 0`,
  `w ≠ 0`, such that `{rsPoint₁, rsPoint₂, rsPoint₃} ∪ G[2]` generates `E_d(𝔽_p)`.
- **`theorem_1_4`** (**`[MagmaCMFiniteCheck]` ONLY**): for every prime `p`, the image of
  `KumPoint cmCurve ℚ` in `KumPoint cmCurve ℚ_[p]` is dense.

All proofs are complete without placeholders, unchecked decisions, or custom axioms.
-/

@[expose] public section

namespace Kummer

open WeierstrassCurve WeierstrassCurve.Affine Polynomial
open scoped Classical

section Prop810Helpers

section TwoTorsionField

variable {K : Type*} [Field K]

private lemma cmCurve_twist_twoTorsion_injective (h2 : (2 : K) ≠ 0) {d : K} (hd : d ≠ 0) :
    Function.Injective
      ![(0 : (cmCurve.twistCurve d).toAffine.Point),
        .some 0 0 (cmCurve_twist_nonsingular_T₀ h2 hd),
        .some d 0 (cmCurve_twist_nonsingular_T₁ h2 hd),
        .some (-d) 0 (cmCurve_twist_nonsingular_T₂ h2 hd)] := by
  intro i j hij
  fin_cases i <;> fin_cases j <;>
    dsimp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hij
  all_goals first
    | rfl
    | (change Point.zero = Point.some _ _ _ at hij; cases hij)
    | (change Point.some _ _ _ = Point.zero at hij; cases hij)
    | (have hx := (Point.some.inj hij).1; exfalso; first
        | exact hd hx | exact hd hx.symm
        | exact neg_ne_zero.mpr hd hx | exact neg_ne_zero.mpr hd hx.symm
        | exact mul_ne_zero h2 hd (by linear_combination hx)
        | exact mul_ne_zero h2 hd (by linear_combination -hx))

private lemma cmCurve_twist_twoTorsion_card_four [DecidableEq K] (h2 : (2 : K) ≠ 0)
    {d : K} (hd : d ≠ 0) :
    Nat.card (AddSubgroup.torsionBy (cmCurve.twistCurve d).toAffine.Point (2 : ℕ)) = 4 := by
  let G := (cmCurve.twistCurve d).toAffine.Point
  let pts : Fin 4 → G :=
    ![0, .some 0 0 (cmCurve_twist_nonsingular_T₀ h2 hd),
      .some d 0 (cmCurve_twist_nonsingular_T₁ h2 hd),
      .some (-d) 0 (cmCurve_twist_nonsingular_T₂ h2 hd)]
  let f : Fin 4 → AddSubgroup.torsionBy G (2 : ℕ) := fun i ↦ ⟨pts i, by
    fin_cases i
    · exact nsmul_zero 2
    · exact (cmCurve_twist_twoTorsion_iff h2 hd _).mpr (Or.inr (Or.inl rfl))
    · exact (cmCurve_twist_twoTorsion_iff h2 hd _).mpr (Or.inr (Or.inr (Or.inl rfl)))
    · exact (cmCurve_twist_twoTorsion_iff h2 hd _).mpr (Or.inr (Or.inr (Or.inr rfl)))⟩
  have hf_bij : Function.Bijective f := by
    refine ⟨fun i j hij ↦ cmCurve_twist_twoTorsion_injective h2 hd (congrArg Subtype.val hij),
      fun ⟨P, hP⟩ ↦ ?_⟩
    rcases (cmCurve_twist_twoTorsion_iff h2 hd P).mp hP with rfl | rfl | rfl | rfl
    · exact ⟨0, rfl⟩
    · exact ⟨1, rfl⟩
    · exact ⟨2, rfl⟩
    · exact ⟨3, rfl⟩
  rw [Nat.card_congr (Equiv.ofBijective f hf_bij).symm, Nat.card_fin]

private lemma cmCurve_twist_add_eq_T₀_mul_x [DecidableEq K] (h2 : (2 : K) ≠ 0)
    {d : K} (hd : d ≠ 0) {x₁ y₁ x₂ y₂ : K}
    (h₁ : (cmCurve.twistCurve d).toAffine.Nonsingular x₁ y₁)
    (h₂ : (cmCurve.twistCurve d).toAffine.Nonsingular x₂ y₂)
    (hsum : Point.some x₁ y₁ h₁ + Point.some x₂ y₂ h₂ =
        Point.some 0 0 (cmCurve_twist_nonsingular_T₀ h2 hd)) :
    x₁ * x₂ = -d ^ 2 := by
  let T₀ : (cmCurve.twistCurve d).toAffine.Point := .some 0 0 (cmCurve_twist_nonsingular_T₀ h2 hd)
  have hy1_sq : y₁ ^ 2 = x₁ ^ 3 - d ^ 2 * x₁ := (cmCurve_twist_equation_iff d x₁ y₁).mp h₁.left
  have hns_neg : (cmCurve.twistCurve d).toAffine.Nonsingular x₁ (-y₁) :=
    (cmCurve_twist_nonsingular_iff h2 hd x₁ (-y₁)).mpr
      (by linear_combination (cmCurve_twist_nonsingular_iff h2 hd x₁ y₁).mp h₁)
  have hQ : Point.some x₂ y₂ h₂ = Point.some x₁ (-y₁) hns_neg + T₀ := by
    have hp_neg : -Point.some x₁ y₁ h₁ = Point.some x₁ (-y₁) hns_neg := by
      rw [Point.neg_some]; congr 1
      simp [WeierstrassCurve.Affine.negY, cmCurve, EllipticModelℤ.twistCurve]
    have h2' : Point.some x₂ y₂ h₂ =
        Point.some 0 0 (cmCurve_twist_nonsingular_T₀ h2 hd) + -Point.some x₁ y₁ h₁ := by
      rw [← hsum]; abel
    change Point.some x₂ y₂ h₂ = T₀ + -Point.some x₁ y₁ h₁ at h2'
    rw [h2', add_comm, hp_neg]
  have hx1_ne : x₁ ≠ 0 := fun hx0 ↦ by
    have hy1_0 : y₁ = 0 := by simpa [hx0] using hy1_sq
    have hp_eq : Point.some x₁ (-y₁) hns_neg = T₀ := by subst hx0; simp [T₀, hy1_0]
    have h2T₀ : T₀ + T₀ = 0 := (two_nsmul T₀).symm ▸
      (cmCurve_twist_twoTorsion_iff h2 hd T₀).mpr (Or.inr (Or.inl rfl))
    rw [hp_eq, h2T₀] at hQ; cases hQ
  rw [Point.add_of_X_ne (h₁ := hns_neg) (h₂ := cmCurve_twist_nonsingular_T₀ h2 hd) hx1_ne] at hQ
  have hx2_eq := (Point.some.inj hQ).1
  simp only [WeierstrassCurve.Affine.addX, WeierstrassCurve.Affine.slope_of_X_ne hx1_ne,
    cmCurve, EllipticModelℤ.twistCurve, sub_zero] at hx2_eq
  rw [hx2_eq]; field_simp [hx1_ne]; linear_combination hy1_sq

end TwoTorsionField

section RSZModHelpers

variable {p : ℕ} [hp_fact : Fact p.Prime]

private lemma rs_poly_t_roots_card_le_five :
    (Finset.univ.filter fun t : ZMod p ↦ t * (t ^ 4 - 1) = 0).card ≤ 5 := by
  let poly : (ZMod p)[X] := X * (X ^ 4 - 1)
  have hdeg : poly.natDegree = 5 := by rw [show poly = X ^ 5 - X by ring]; compute_degree!
  have hne : poly ≠ 0 := fun h0 ↦ by rw [h0, natDegree_zero] at hdeg; omega
  have hsub : (Finset.univ.filter fun t : ZMod p ↦ t * (t ^ 4 - 1) = 0) ⊆ poly.roots.toFinset := by
    intro t ht
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hne, Polynomial.IsRoot.def]
    simpa [poly] using (Finset.mem_filter.mp ht).2
  calc (Finset.univ.filter fun t : ZMod p ↦ t * (t ^ 4 - 1) = 0).card
      ≤ poly.roots.toFinset.card := Finset.card_le_card hsub
    _ ≤ poly.roots.card := Multiset.toFinset_card_le _
    _ ≤ poly.natDegree := Polynomial.card_roots' poly
    _ = 5 := hdeg

private lemma zmod_isSquare_div_iff (a : ZMod p) {b : ZMod p} (hb : b ≠ 0) (hbsq : IsSquare b) :
    IsSquare (a / b) ↔ IsSquare a := by
  rcases hbsq with ⟨r, rfl⟩
  have hr : r ≠ 0 := by rintro rfl; simp at hb
  exact ⟨fun ⟨s, hs⟩ ↦ ⟨s * r, by
    have := congrArg (· * (r * r)) hs
    rw [div_mul_cancel₀ _ (mul_ne_zero hr hr)] at this; linear_combination this⟩,
    fun ⟨s, hs⟩ ↦ ⟨s / r, by rw [hs]; ring⟩⟩

private lemma zmod_isSquare_mul_iff (a : ZMod p) {b : ZMod p} (hb : b ≠ 0) (hbsq : IsSquare b) :
    IsSquare (a * b) ↔ IsSquare a := by
  rcases hbsq with ⟨r, rfl⟩
  have hr : r ≠ 0 := by rintro rfl; simp at hb
  exact ⟨fun ⟨s, hs⟩ ↦ ⟨s / r, by
    have := congrArg (· / (r * r)) hs
    rw [mul_div_cancel_right₀ _ (mul_ne_zero hr hr)] at this; rw [this]; ring⟩,
    fun ⟨s, hs⟩ ↦ ⟨s * r, by rw [hs]; ring⟩⟩

section RSZModTwist

variable (d : (ZMod p)ˣ)

private noncomputable abbrev rsEvalPt (hp3 : 3 < p) (i : Fin 3)
    (pt : HyperellipticAffinePoint (rubinSilverbergCurve.g.map (Int.castRingHom (ZMod p))) (d : ZMod p)) :
    (cmCurve.twistCurve (d : ZMod p)).toAffine.Point :=
  evalPointZMod (rsMorphism i) (rsMorphism_hasGoodReductionAt i hp_fact.out hp3) d.ne_zero pt

private noncomputable abbrev rsGenSubgroup (hp3 : 3 < p)
    (pt : HyperellipticAffinePoint (rubinSilverbergCurve.g.map (Int.castRingHom (ZMod p))) (d : ZMod p)) :
    AddSubgroup (cmCurve.twistCurve (d : ZMod p)).toAffine.Point :=
  AddSubgroup.closure
    ({rsEvalPt d hp3 0 pt, rsEvalPt d hp3 1 pt, rsEvalPt d hp3 2 pt} ∪
      {P : (cmCurve.twistCurve (d : ZMod p)).toAffine.Point | (2 : ℕ) • P = 0})

private noncomputable abbrev rsBadQuotSet (hp3 : 3 < p) (ℓ : ℕ) : Finset (ZMod p) :=
  let _ : (cmCurve.twistCurve (d : ZMod p)).IsElliptic :=
    cmCurve_twist_isElliptic (two_ne_zero_zmod (by omega)) d.ne_zero
  let gK := rubinSilverbergCurve.g.map (Int.castRingHom (ZMod p))
  (goodTSet gK (d : ZMod p)).filter fun t ↦
    ¬ ∃ ht : t ∈ goodTSet gK (d : ZMod p),
      (rsGenSubgroup d hp3 (chosenPoint gK (d : ZMod p) ht)).map
        (ellMulQuotMk (cmCurve.twistCurve (d : ZMod p)).toAffine.Point ℓ) = ⊤

private lemma rs_chosenPoint_inv_eval_pub (hp3 : 3 < p) {t : ZMod p}
    (ht : t ∈ goodTSet (rubinSilverbergCurve.g.map (Int.castRingHom (ZMod p))) (d : ZMod p)) :
    let gK := rubinSilverbergCurve.g.map (Int.castRingHom (ZMod p))
    let pt := chosenPoint gK (d : ZMod p) ht
    pt.inv ≠ pt ∧
      ∀ i : Fin 3, rsEvalPt d hp3 i pt.inv = -rsEvalPt d hp3 i pt := by
  intro gK pt
  have h2 : (2 : ZMod p) ≠ 0 := two_ne_zero_zmod (by omega)
  have hw_ne : pt.w ≠ 0 := chosenW_ne_zero gK (d : ZMod p) ht
  refine ⟨fun heq ↦ ?_, fun i ↦ evalPointZMod_inv (rsMorphism i)
    (rsMorphism_hasGoodReductionAt i Fact.out hp3) d.ne_zero pt⟩
  have hweq : -pt.w = pt.w := congrArg HyperellipticAffinePoint.w heq
  exact (mul_eq_zero.mp (by linear_combination -hweq : (2 : ZMod p) * pt.w = 0)).elim h2 hw_ne

private lemma rs_evalPointZMod_eq_rsPoint (hp3 : 3 < p) {t w : ZMod p} (ht4 : t * (t ^ 4 - 1) ≠ 0)
    (hcurve : (d : ZMod p) * w ^ 2 =
      (rubinSilverbergCurve.g.map (Int.castRingHom (ZMod p))).eval t) :
    let h2 : (2 : ZMod p) ≠ 0 := two_ne_zero_zmod (by omega)
    let h3 : (3 : ZMod p) ≠ 0 := zmod_three_ne_zero hp3
    let _ : (cmCurve.toWeierstrassCurve (ZMod p)).IsElliptic := cmCurve_isElliptic h2
    let _ : (cmCurve.twistCurve (d : ZMod p)).IsElliptic := cmCurve_twist_isElliptic h2 d.ne_zero
    let gK := rubinSilverbergCurve.g.map (Int.castRingHom (ZMod p))
    let pt : HyperellipticAffinePoint gK (d : ZMod p) := ⟨t, w, hcurve⟩
    rsEvalPt d hp3 0 pt = rsPoint₁ (d : ZMod p) h2 h3 ht4 hcurve ∧
    rsEvalPt d hp3 1 pt = rsPoint₂ (d : ZMod p) h2 h3 ht4 hcurve ∧
    rsEvalPt d hp3 2 pt = rsPoint₃ (d : ZMod p) h2 h3 ht4 hcurve := by
  intro h2 h3 _ _ gK pt
  have h6_ne : (6 : ZMod p) ≠ 0 := by
    rw [show (6 : ZMod p) = 2 * 3 by norm_num]; exact mul_ne_zero h2 h3
  have h9_ne : (9 : ZMod p) ≠ 0 := by
    rw [show (9 : ZMod p) = 3 * 3 by norm_num]; exact mul_ne_zero h3 h3
  have h36_ne : (36 : ZMod p) ≠ 0 := by
    rw [show (36 : ZMod p) = 6 * 6 by norm_num]; exact mul_ne_zero h6_ne h6_ne
  have hg_sq : Squarefree gK := by
    dsimp only [gK]; rw [rubinSilverbergCurve_g]; exact squarefree_rubinSilverbergG_map h2 h3
  have hg_deg : 0 < gK.natDegree := by
    dsimp only [gK]; rw [rubinSilverbergCurve_g, rubinSilverbergG_map_natDegree h2 h3]; decide
  have _ : Fact (Irreducible (twistCurvePoly (ZMod p) gK (d : ZMod p))) :=
    ⟨irreducible_twistCurvePoly_rubinSilverberg h2 h3 d.ne_zero⟩
  have ht0 : t ≠ 0 := left_ne_zero_of_mul ht4
  have h4ne : t ^ 4 - 1 ≠ 0 := right_ne_zero_of_mul ht4
  have h2p : t ^ 2 + 1 ≠ 0 := fun h0 ↦ h4ne (by linear_combination (t ^ 2 - 1) * h0)
  have h2m : t ^ 2 - 1 ≠ 0 := fun h0 ↦ h4ne (by linear_combination (t ^ 2 + 1) * h0)
  have hx1 : (rsMorphism₁.xDenK (ZMod p)).eval t ≠ 0 := by
    simp only [OddMorphismData.xDenK, rsMorphism₁, Polynomial.map_mul, Polynomial.map_ofNat,
      Polynomial.map_pow, Polynomial.map_add, Polynomial.map_X, Polynomial.map_one,
      Polynomial.eval_mul, Polynomial.eval_ofNat, Polynomial.eval_pow, Polynomial.eval_add,
      Polynomial.eval_X, Polynomial.eval_one]
    exact mul_ne_zero h3 (pow_ne_zero 2 h2p)
  have hr1 : (rsMorphism₁.rDenK (ZMod p)).eval t ≠ 0 := by
    simp only [OddMorphismData.rDenK, rsMorphism₁, Polynomial.map_mul, Polynomial.map_ofNat,
      Polynomial.map_pow, Polynomial.map_add, Polynomial.map_X, Polynomial.map_one,
      Polynomial.eval_mul, Polynomial.eval_ofNat, Polynomial.eval_pow, Polynomial.eval_add,
      Polynomial.eval_X, Polynomial.eval_one]
    exact mul_ne_zero h9_ne (pow_ne_zero 3 h2p)
  have hx2 : (rsMorphism₂.xDenK (ZMod p)).eval t ≠ 0 := by
    simp only [OddMorphismData.xDenK, rsMorphism₂, Polynomial.map_mul, Polynomial.map_ofNat,
      Polynomial.map_pow, Polynomial.map_sub, Polynomial.map_X, Polynomial.map_one,
      Polynomial.eval_mul, Polynomial.eval_ofNat, Polynomial.eval_pow, Polynomial.eval_sub,
      Polynomial.eval_X, Polynomial.eval_one]
    exact mul_ne_zero h3 (pow_ne_zero 2 h2m)
  have hr2 : (rsMorphism₂.rDenK (ZMod p)).eval t ≠ 0 := by
    simp only [OddMorphismData.rDenK, rsMorphism₂, Polynomial.map_mul, Polynomial.map_ofNat,
      Polynomial.map_pow, Polynomial.map_sub, Polynomial.map_X, Polynomial.map_one,
      Polynomial.eval_mul, Polynomial.eval_ofNat, Polynomial.eval_pow, Polynomial.eval_sub,
      Polynomial.eval_X, Polynomial.eval_one]
    exact mul_ne_zero h9_ne (pow_ne_zero 3 h2m)
  have hx3 : (rsMorphism₃.xDenK (ZMod p)).eval t ≠ 0 := by
    simp only [OddMorphismData.xDenK, rsMorphism₃, Polynomial.map_mul, Polynomial.map_ofNat,
      Polynomial.map_pow, Polynomial.map_X, Polynomial.eval_mul, Polynomial.eval_ofNat,
      Polynomial.eval_pow, Polynomial.eval_X]
    exact mul_ne_zero h6_ne (pow_ne_zero 2 ht0)
  have hr3 : (rsMorphism₃.rDenK (ZMod p)).eval t ≠ 0 := by
    simp only [OddMorphismData.rDenK, rsMorphism₃, Polynomial.map_mul, Polynomial.map_ofNat,
      Polynomial.map_pow, Polynomial.map_X, Polynomial.eval_mul, Polynomial.eval_ofNat,
      Polynomial.eval_pow, Polynomial.eval_X]
    exact mul_ne_zero h36_ne (pow_ne_zero 3 ht0)
  have hmain := rsMorphism_evalAffinePoint_eq h2 h3 (d : ZMod p) d.ne_zero ht4 hcurve
    hx1 hr1 hx2 hr2 hx3 hr3
  have mk_eq : ∀ (i : Fin 3) (hx : ((rsMorphism i).xDenK (ZMod p)).eval t ≠ 0)
      (hr : ((rsMorphism i).rDenK (ZMod p)).eval t ≠ 0)
      (P : (cmCurve.twistCurve (d : ZMod p)).toAffine.Point),
      (rsMorphism i).evalAffinePoint d.ne_zero pt hx hr = P →
      rsEvalPt d hp3 i pt = P := fun i hx hr P hP ↦ by
    rw [rsEvalPt, evalPointZMod_eq_evalPoint,
      evalPoint_eq_evalAffinePoint (rsMorphism i) (ZMod p) h2 hg_sq hg_deg d.ne_zero
        (rsMorphism_hasGoodReductionAt i Fact.out hp3).xDenK_ne_zero_zmod
        (rsMorphism_hasGoodReductionAt i Fact.out hp3).rDenK_ne_zero_zmod
        (rsMorphism_hasGoodReductionAt i Fact.out hp3).xRat_ne_C_zmod pt hx hr]
    exact hP
  exact ⟨mk_eq 0 hx1 hr1 _ hmain.1, mk_eq 1 hx2 hr2 _ hmain.2.1, mk_eq 2 hx3 hr3 _ hmain.2.2⟩

private lemma cmCurve_twist_hasse_and_not_dvd_p (hp7 : 7 < p) (hp4 : p % 4 = 1) :
    let h2 : (2 : ZMod p) ≠ 0 := two_ne_zero_zmod (by omega)
    let _ : (cmCurve.twistCurve (d : ZMod p)).IsElliptic := cmCurve_twist_isElliptic h2 d.ne_zero
    let G := (cmCurve.twistCurve (d : ZMod p)).toAffine.Point
    (Nat.card G : ℝ) ≤ (Real.sqrt p + 1) ^ 2 ∧ ¬ p ∣ Nat.card G ∧ 4 ∣ Nat.card G := by
  intro h2 hell G
  have _ : Finite G := rs_finite_twistPoint d
  obtain ⟨a, b, _, _, _, hab, hstruc⟩ := cmCurve_mod_4_eq_1_structure hp4
  obtain ⟨_, _, _, _, _, hcard_disj⟩ := hstruc d
  have hp_pos : (0 : ℝ) < p := by exact_mod_cast (by omega : 0 < p)
  have ha_sq : (a : ℝ) ^ 2 ≤ p := by
    have : (a : ℝ) ^ 2 + (b : ℝ) ^ 2 = p := by exact_mod_cast hab
    linarith [sq_nonneg (b : ℝ)]
  have ha_abs : |(a : ℝ)| ≤ Real.sqrt p := Real.sqrt_sq_eq_abs (a : ℝ) ▸ Real.sqrt_le_sqrt ha_sq
  have hsq_id : (Real.sqrt p + 1) ^ 2 = (p : ℝ) + 1 + 2 * Real.sqrt p := by
    nlinarith [Real.sq_sqrt hp_pos.le]
  have hhasse : (Nat.card G : ℝ) ≤ (Real.sqrt p + 1) ^ 2 := by
    have ha2_le : a ^ 2 ≤ p := by nlinarith
    have hG_bound_r : (Nat.card G : ℝ) ≤ (p : ℝ) + 1 + 2 * |(a : ℝ)| := by
      rcases hcard_disj with ⟨hcard, _⟩ | ⟨hcard, _⟩
      · have hle : (Nat.card G : ℤ) ≤ p + 1 - 2 * a := by
          rw [(by exact_mod_cast hcard : (Nat.card G : ℤ) = Int.natAbs (p + 1 - 2 * a)),
            Int.natAbs_of_nonneg (by nlinarith [sq_nonneg (a + 1)])]
        linarith [(by exact_mod_cast hle : (Nat.card G : ℝ) ≤ p + 1 - 2 * a), neg_le_abs (a : ℝ)]
      · have hle : (Nat.card G : ℤ) ≤ p + 1 + 2 * a := by
          rw [(by exact_mod_cast hcard : (Nat.card G : ℤ) = Int.natAbs (p + 1 + 2 * a)),
            Int.natAbs_of_nonneg (by nlinarith [sq_nonneg (a - 1)])]
        linarith [(by exact_mod_cast hle : (Nat.card G : ℝ) ≤ p + 1 + 2 * a), le_abs_self (a : ℝ)]
    linarith
  have h4_dvd : 4 ∣ Nat.card G := by
    let Tsub := AddSubgroup.torsionBy G (2 : ℕ)
    have hdvd : Nat.card Tsub ∣ Nat.card G := ⟨Tsub.index, Tsub.card_mul_index.symm⟩
    rwa [cmCurve_twist_twoTorsion_card_four h2 d.ne_zero] at hdvd
  refine ⟨hhasse, fun hpdvd ↦ ?_, h4_dvd⟩
  have hcop : Nat.Coprime 4 p :=
    (Nat.coprime_two_left.mpr (Nat.odd_iff.mpr (by omega))).pow_left 2
  have h4p_le : (4 : ℝ) * p ≤ Nat.card G := by
    exact_mod_cast Nat.le_of_dvd Nat.card_pos (hcop.mul_dvd_of_dvd_of_dvd h4_dvd hpdvd)
  have hp_r : (7 : ℝ) < p := by exact_mod_cast hp7
  have h2sq : 2 * Real.sqrt p < 3 * (p : ℝ) - 1 := by
    have : Real.sqrt p < (3 * p - 1) / 2 := Real.sqrt_lt' (by linarith) |>.mpr (by nlinarith)
    linarith
  linarith

private lemma rs_twoDescentMap_surjective (hp2 : p ≠ 2) :
    let h2 : (2 : ZMod p) ≠ 0 := two_ne_zero_zmod hp2
    let _ : (cmCurve.twistCurve (d : ZMod p)).IsElliptic := cmCurve_twist_isElliptic h2 d.ne_zero
    Function.Surjective (twoDescentMap p hp2 d) := by
  intro h2 hell
  let G := (cmCurve.twistCurve (d : ZMod p)).toAffine.Point
  have _ : Finite G := rs_finite_twistPoint d
  let _ := Fintype.ofFinite G
  let mul2 : G →+ G :=
    { toFun := fun P ↦ (2 : ℕ) • P
      map_zero' := nsmul_zero 2
      map_add' := fun P Q ↦ nsmul_add P Q 2 }
  have hker_card : Nat.card mul2.ker = 4 := by
    rw [show mul2.ker = AddSubgroup.torsionBy G (2 : ℕ) from rfl]
    exact cmCurve_twist_twoTorsion_card_four h2 d.ne_zero
  have hrange_eq : mul2.range = (twoDescentMap p hp2 d).ker := by
    ext P
    simp only [AddMonoidHom.mem_range, AddMonoidHom.mem_ker, mul2, AddMonoidHom.coe_mk,
      ZeroHom.coe_mk]
    exact (twoDescentMap_eq_zero_iff p hp2 d P).symm
  have hG_eq1 : Nat.card mul2.range * 4 = Nat.card G := by
    have h1 := mul2.ker.card_mul_index
    rwa [AddSubgroup.index_eq_card, Nat.card_congr (QuotientAddGroup.quotientKerEquivRange mul2).toEquiv,
      hker_card, mul_comm] at h1
  have hG_eq2 : Nat.card mul2.range * Nat.card (twoDescentMap p hp2 d).range = Nat.card G := by
    have h2' := (twoDescentMap p hp2 d).ker.card_mul_index
    rw [AddSubgroup.index_eq_card,
      Nat.card_congr (QuotientAddGroup.quotientKerEquivRange (twoDescentMap p hp2 d)).toEquiv] at h2'
    rwa [← hrange_eq] at h2'
  have hrange_pos : 0 < Nat.card mul2.range := Nat.card_pos
  have htop : (twoDescentMap p hp2 d).range = ⊤ := by
    apply AddSubgroup.eq_top_of_card_eq
    rw [Nat.card_prod, Nat.card_zmod]; nlinarith
  exact fun y ↦ AddMonoidHom.mem_range.mp (htop ▸ trivial)

private lemma rs_twoDescentMap_closure_iff_ellMulQuot (hp2 : p ≠ 2)
    (S : Set ((cmCurve.twistCurve (d : ZMod p)).toAffine.Point)) :
    (AddSubgroup.closure S).map
        (ellMulQuotMk ((cmCurve.twistCurve (d : ZMod p)).toAffine.Point) 2) = ⊤ ↔
      (AddSubgroup.closure S).map (twoDescentMap p hp2 d) = ⊤ := by
  let G := (cmCurve.twistCurve (d : ZMod p)).toAffine.Point
  have hker_eq : (twoDescentMap p hp2 d).ker = (ellMulQuotMk G 2).ker := by
    ext P
    rw [AddMonoidHom.mem_ker, twoDescentMap_eq_zero_iff p hp2 d P,
      AddMonoidHom.mem_ker, ellMulQuotMk_eq_zero_iff]
  have half : ∀ {B₁ B₂ : Type} [AddCommGroup B₁] [AddCommGroup B₂] (f₁ : G →+ B₁) (f₂ : G →+ B₂),
      Function.Surjective f₂ → f₁.ker = f₂.ker →
      (AddSubgroup.closure S).map f₁ = ⊤ → (AddSubgroup.closure S).map f₂ = ⊤ := by
    intro B₁ B₂ _ _ f₁ f₂ hsurj hker h
    rw [eq_top_iff]; rintro y -
    obtain ⟨x, rfl⟩ := hsurj y
    obtain ⟨P, hP, hPx⟩ := AddSubgroup.mem_map.mp (h ▸ trivial : f₁ x ∈ (AddSubgroup.closure S).map f₁)
    have hxP : x - P ∈ f₂.ker := hker ▸ AddMonoidHom.mem_ker.mpr (by rw [map_sub, hPx, sub_self])
    refine AddSubgroup.mem_map.mpr ⟨P, hP, ?_⟩
    have h0 := AddMonoidHom.mem_ker.mp hxP
    rw [map_sub, sub_eq_zero] at h0
    exact h0.symm
  exact ⟨half _ _ (rs_twoDescentMap_surjective d hp2) hker_eq.symm,
    half _ _ (ellMulQuotMk_surjective G 2) hker_eq⟩

private lemma rs_twoDescent_mod_eight_eq_one_bad (hp5 : 5 ≤ p) (hp8 : p % 8 = 1) {t w : ZMod p}
    (ht : t * (t ^ 4 - 1) ≠ 0) (hw : w ≠ 0)
    (hcurve : (d : ZMod p) * w ^ 2 =
      eval t (rubinSilverbergCurve.g.map (Int.castRingHom (ZMod p)))) :
    let hp2 : 2 < p := by omega
    let hp_ne2 : p ≠ 2 := by omega
    let h2 : (2 : ZMod p) ≠ 0 := two_ne_zero_zmod hp2.ne'
    let h3 : (3 : ZMod p) ≠ 0 := zmod_three_ne_zero (by omega)
    let _ : (cmCurve.twistCurve (d : ZMod p)).IsElliptic := cmCurve_twist_isElliptic h2 d.ne_zero
    let G := (cmCurve.twistCurve (d : ZMod p)).toAffine.Point
    let P₁ := rsPoint₁ (d : ZMod p) h2 h3 ht hcurve
    let P₂ := rsPoint₂ (d : ZMod p) h2 h3 ht hcurve
    let P₃ := rsPoint₃ (d : ZMod p) h2 h3 ht hcurve
    (AddSubgroup.closure ({P₁, P₂, P₃} ∪ {P : G | (2 : ℕ) • P = 0})).map (twoDescentMap p hp_ne2 d) ≠ ⊤ →
    IsSquare (d : ZMod p) ∧
      IsSquare (3 * eval t (rsA0.map (Int.castRingHom (ZMod p)))) ∧
      IsSquare (3 * eval t (rsAm1.map (Int.castRingHom (ZMod p)))) := by
  intro hp2 hp_ne2 h2 h3 hell G P₁ P₂ P₃ hnot_top
  have hm1_sq : IsSquare (-1 : ZMod p) := ZMod.exists_sq_eq_neg_one_iff.mpr (by omega)
  have h2_sq : IsSquare (2 : ZMod p) := (ZMod.exists_sq_eq_two_iff (by omega)).mpr (Or.inl hp8)
  have h6_ne : (6 : ZMod p) ≠ 0 := by
    rw [show (6 : ZMod p) = 2 * 3 by norm_num]
    exact mul_ne_zero h2 h3
  have h9_ne : (9 : ZMod p) ≠ 0 := by
    rw [show (9 : ZMod p) = 3 * 3 by norm_num]
    exact mul_ne_zero h3 h3
  have h36_ne : (36 : ZMod p) ≠ 0 := by
    rw [show (36 : ZMod p) = 6 * 6 by norm_num]
    exact mul_ne_zero h6_ne h6_ne
  let T₀ : G := .some 0 0 (cmCurve_twist_nonsingular_T₀ h2 d.ne_zero)
  let T₁ : G := .some (d : ZMod p) 0 (cmCurve_twist_nonsingular_T₁ h2 d.ne_zero)
  let T₂ : G := .some (-(d : ZMod p)) 0 (cmCurve_twist_nonsingular_T₂ h2 d.ne_zero)
  have hT₀_mem : T₀ ∈ {P : G | (2 : ℕ) • P = 0} :=
    (cmCurve_twist_twoTorsion_iff h2 d.ne_zero T₀).mpr (Or.inr (Or.inl rfl))
  have hT₁_mem : T₁ ∈ {P : G | (2 : ℕ) • P = 0} :=
    (cmCurve_twist_twoTorsion_iff h2 d.ne_zero T₁).mpr (Or.inr (Or.inr (Or.inl rfl)))
  have hd_sq : IsSquare (d : ZMod p) := by
    by_contra hd_nsq
    have hT₀_ne : twoDescentMap p hp_ne2 d T₀ ≠ 0 := by
      intro h0
      rw [twoDescentMap_eq_zero_iff, two_descent_cmCurve h2 d.ne_zero] at h0
      exact hd_nsq (by simpa using h0.2.2)
    have hT₁_ne : twoDescentMap p hp_ne2 d T₁ ≠ 0 := by
      intro h0
      rw [twoDescentMap_eq_zero_iff, two_descent_cmCurve h2 d.ne_zero] at h0
      exact hd_nsq (by simpa using h0.1)
    have hT_ne : twoDescentMap p hp_ne2 d T₀ ≠ twoDescentMap p hp_ne2 d T₁ := by
      intro heq
      have hdiff : twoDescentMap p hp_ne2 d (T₀ - T₁) = 0 := by
        rw [map_sub, heq, sub_self]
      have hneg_T₁ : -T₁ = T₁ := by
        rw [neg_eq_iff_add_eq_zero, ← two_nsmul]
        exact hT₁_mem
      have hsum_T₂ : T₀ - T₁ = T₂ := by
        rw [sub_eq_add_neg, hneg_T₁]
        exact cmCurve_twist_T₀_add_T₁_any h2 d.ne_zero
      rw [hsum_T₂, twoDescentMap_eq_zero_iff, two_descent_cmCurve h2 d.ne_zero] at hdiff
      exact hd_nsq
        ((zmod_isSquare_mul_iff (d : ZMod p) (neg_ne_zero.mpr one_ne_zero) hm1_sq).mp
          (by simpa [mul_comm] using hdiff.1))
    apply hnot_top
    rw [eq_top_iff, ← zmod2_prod_closure_eq_top hT₀_ne hT₁_ne hT_ne, AddSubgroup.closure_le]
    rintro _ (rfl | rfl)
    · exact AddSubgroup.mem_map.mpr ⟨T₀, AddSubgroup.subset_closure (Or.inr hT₀_mem), rfl⟩
    · exact AddSubgroup.mem_map.mpr ⟨T₁, AddSubgroup.subset_closure (Or.inr hT₁_mem), rfl⟩
  refine ⟨hd_sq, ?_⟩
  let A0 := eval t (rsA0.map (Int.castRingHom (ZMod p)))
  let A1 := eval t (rsA1.map (Int.castRingHom (ZMod p)))
  let Am1 := eval t (rsAm1.map (Int.castRingHom (ZMod p)))
  have hg_fac : (d : ZMod p) * w ^ 2 = 6 * A0 * A1 * Am1 := by
    rw [hcurve, rubinSilverbergCurve_g]
    unfold rubinSilverbergG
    simp only [Polynomial.map_mul, Polynomial.map_ofNat,
      Polynomial.eval_mul, Polynomial.eval_ofNat]
    ring
  have hg0 : (d : ZMod p) * w ^ 2 ≠ 0 := mul_ne_zero d.ne_zero (pow_ne_zero 2 hw)
  have hAm1_ne : Am1 ≠ 0 := by
    intro h0
    apply hg0
    rw [hg_fac, h0]
    ring
  have hdw_sq : IsSquare (6 * A0 * A1 * Am1) := by
    rw [← hg_fac]
    exact (zmod_isSquare_mul_iff (w ^ 2) d.ne_zero hd_sq).mpr (IsSquare.sq w) |>.elim
      fun r hr ↦ ⟨r, by linear_combination hr⟩
  have ht0 : t ≠ 0 := left_ne_zero_of_mul ht
  have h4ne : t ^ 4 - 1 ≠ 0 := right_ne_zero_of_mul ht
  have h2p : t ^ 2 + 1 ≠ 0 := fun h0 ↦ h4ne (by linear_combination (t ^ 2 - 1) * h0)
  have h2m : t ^ 2 - 1 ≠ 0 := fun h0 ↦ h4ne (by linear_combination (t ^ 2 + 1) * h0)
  have htp1 : t + 1 ≠ 0 := fun h0 ↦ h4ne (by linear_combination (t ^ 3 - t ^ 2 + t - 1) * h0)
  have htm1 : t - 1 ≠ 0 := fun h0 ↦ h4ne (by linear_combination (t ^ 3 + t ^ 2 + t + 1) * h0)
  let x₁ : ZMod p := -(d : ZMod p) * (A0 / (3 * (t ^ 2 + 1) ^ 2))
  let y₁ : ZMod p := 2 * (d : ZMod p) ^ 2 * w / (9 * (t ^ 2 + 1) ^ 3)
  let x₂ : ZMod p := -(d : ZMod p) * (Am1 / (3 * (t ^ 2 - 1) ^ 2))
  let y₂ : ZMod p := 2 * (d : ZMod p) ^ 2 * w / (9 * (t ^ 2 - 1) ^ 3)
  let x₃ : ZMod p := (d : ZMod p) * (A1 / (6 * t ^ 2))
  let y₃ : ZMod p := (d : ZMod p) ^ 2 * w / (36 * t ^ 3)
  have hA0_eq : A0 = t ^ 4 - 6 * t ^ 2 + 1 := by simp [A0, rsA0]
  have hA1_eq : A1 = t ^ 4 + 1 := by simp [A1, rsA1]
  have hAm1_eq : Am1 = t ^ 4 + 6 * t ^ 2 + 1 := by simp [Am1, rsAm1]
  have hd4w2 :
      ((d : ZMod p) ^ 2) ^ 2 * w ^ 2 = (d : ZMod p) ^ 3 * ((d : ZMod p) * w ^ 2) := by
    ring
  have hns₁ : (cmCurve.twistCurve (d : ZMod p)).toAffine.Nonsingular x₁ y₁ := by
    rw [cmCurve_twist_nonsingular_iff h2 d.ne_zero]
    have hy :
        y₁ ^ 2 = 4 * (d : ZMod p) ^ 3 * (6 * A0 * A1 * Am1) / (3 ^ 4 * (t ^ 2 + 1) ^ 6) := by
      dsimp only [y₁]
      rw [div_pow, mul_pow, mul_pow, mul_assoc (2 ^ 2), hd4w2, hg_fac,
        show (9 : ZMod p) = 3 ^ 2 by norm_num]
      ring
    rw [hy]
    dsimp only [x₁]
    rw [hA0_eq, hA1_eq, hAm1_eq]
    field_simp [h3, h2p]
    ring
  have hns₂ : (cmCurve.twistCurve (d : ZMod p)).toAffine.Nonsingular x₂ y₂ := by
    rw [cmCurve_twist_nonsingular_iff h2 d.ne_zero]
    have hy :
        y₂ ^ 2 = 4 * (d : ZMod p) ^ 3 * (6 * A0 * A1 * Am1) / (3 ^ 4 * (t ^ 2 - 1) ^ 6) := by
      dsimp only [y₂]
      rw [div_pow, mul_pow, mul_pow, mul_assoc (2 ^ 2), hd4w2, hg_fac,
        show (9 : ZMod p) = 3 ^ 2 by norm_num]
      ring
    rw [hy]
    dsimp only [x₂]
    rw [hA0_eq, hA1_eq, hAm1_eq]
    field_simp [h3, h2m]
    ring
  have hns₃ : (cmCurve.twistCurve (d : ZMod p)).toAffine.Nonsingular x₃ y₃ := by
    rw [cmCurve_twist_nonsingular_iff h2 d.ne_zero]
    have hy : y₃ ^ 2 = (d : ZMod p) ^ 3 * (6 * A0 * A1 * Am1) / ((2 * 3) ^ 4 * t ^ 6) := by
      dsimp only [y₃]
      rw [div_pow, mul_pow, hd4w2, hg_fac, show (36 : ZMod p) = (2 * 3) ^ 2 by norm_num]
      ring
    rw [hy]
    dsimp only [x₃]
    rw [hA0_eq, hA1_eq, hAm1_eq, show (6 : ZMod p) = 2 * 3 by norm_num]
    field_simp [h2, h3, ht0]
    ring
  have hP₁_eq : P₁ = .some x₁ y₁ hns₁ := by
    dsimp only [P₁, rsPoint₁]
    congr 1
    simp only [x₁, hA0_eq]
  have hP₂_eq : P₂ = .some x₂ y₂ hns₂ := by
    dsimp only [P₂, rsPoint₂]
    congr 1
    simp only [x₂, hAm1_eq]
  have hP₃_eq : P₃ = .some x₃ y₃ hns₃ := by
    dsimp only [P₃, rsPoint₃]
    congr 1
    simp only [x₃, hA1_eq]
  have hmd_sq : IsSquare (-(d : ZMod p)) := by simpa using hm1_sq.mul hd_sq
  have hd2_sq : IsSquare ((d : ZMod p) * 2) := hd_sq.mul h2_sq
  have hmd_ne : -(d : ZMod p) ≠ 0 := neg_ne_zero.mpr d.ne_zero
  have hd2_ne : (d : ZMod p) * 2 ≠ 0 := mul_ne_zero d.ne_zero h2
  have sq_scale : ∀ (u v c den : ZMod p), den ≠ 0 → c ≠ 0 → IsSquare c →
      u = v * c / den ^ 2 → (IsSquare u ↔ IsSquare v) := by
    intro u v c den hden hc hcsq heq
    rw [heq, zmod_isSquare_div_iff _ (pow_ne_zero 2 hden) (IsSquare.sq _),
      zmod_isSquare_mul_iff _ hc hcsq]
  have hsq_x1 : IsSquare x₁ ↔ IsSquare (3 * A0) := by
    refine sq_scale _ _ _ (3 * (t ^ 2 + 1))
      (mul_ne_zero h3 h2p) hmd_ne hmd_sq ?_
    dsimp only [x₁]
    field_simp [h3, h2p]
  have hsq_x1_add : IsSquare (x₁ + (d : ZMod p)) ↔ IsSquare (3 * Am1) := by
    refine sq_scale _ _ _ (3 * (t ^ 2 + 1))
      (mul_ne_zero h3 h2p) hd2_ne hd2_sq ?_
    dsimp only [x₁]
    rw [hA0_eq, hAm1_eq]
    field_simp [h3, h2p]
    ring
  have hsq_x2 : IsSquare x₂ ↔ IsSquare (3 * Am1) := by
    refine sq_scale _ _ _ (3 * (t ^ 2 - 1))
      (mul_ne_zero h3 h2m) hmd_ne hmd_sq ?_
    dsimp only [x₂]
    field_simp [h3, h2m]
  have hsq_x2_sub : IsSquare (x₂ - (d : ZMod p)) ↔ IsSquare (3 * A1) := by
    refine sq_scale _ _ _ (3 * (t ^ 2 - 1)) (mul_ne_zero h3 h2m)
      (mul_ne_zero hmd_ne (pow_ne_zero 2 h2)) (hmd_sq.mul (IsSquare.sq 2)) ?_
    dsimp only [x₂]
    rw [hAm1_eq, hA1_eq]
    field_simp [h3, h2m]
    ring
  have hsq_x2_add : IsSquare (x₂ + (d : ZMod p)) ↔ IsSquare (3 * A0) := by
    refine sq_scale _ _ _ (3 * (t ^ 2 - 1))
      (mul_ne_zero h3 h2m) hd2_ne hd2_sq ?_
    dsimp only [x₂]
    rw [hAm1_eq, hA0_eq]
    field_simp [h3, h2m]
    ring
  have hsq_x3_sub : IsSquare (x₃ - (d : ZMod p)) ↔ IsSquare (3 * A0) := by
    refine sq_scale _ _ _ (6 * t)
      (mul_ne_zero h6_ne ht0) hd2_ne hd2_sq ?_
    dsimp only [x₃]
    rw [hA1_eq, hA0_eq]
    field_simp [h2, h3, h6_ne, ht0]
    ring
  have hsq_x3_add : IsSquare (x₃ + (d : ZMod p)) ↔ IsSquare (3 * Am1) := by
    refine sq_scale _ _ _ (6 * t)
      (mul_ne_zero h6_ne ht0) hd2_ne hd2_sq ?_
    dsimp only [x₃]
    rw [hA1_eq, hAm1_eq]
    field_simp [h2, h3, h6_ne, ht0]
    ring
  have hsq_x3 : IsSquare x₃ ↔ IsSquare (3 * A1) := by
    refine sq_scale _ _ _ (6 * t)
      (mul_ne_zero h6_ne ht0) hd2_ne hd2_sq ?_
    dsimp only [x₃]
    field_simp [h2, h3, h6_ne, ht0]
    ring
  have hP₁_img : twoDescentMap p hp_ne2 d P₁ ∈
      (AddSubgroup.closure ({P₁, P₂, P₃} ∪ {P : G | (2 : ℕ) • P = 0})).map
        (twoDescentMap p hp_ne2 d) :=
    AddSubgroup.mem_map.mpr
      ⟨P₁, AddSubgroup.subset_closure (Or.inl (Or.inl rfl)), rfl⟩
  have hP₂_img : twoDescentMap p hp_ne2 d P₂ ∈
      (AddSubgroup.closure ({P₁, P₂, P₃} ∪ {P : G | (2 : ℕ) • P = 0})).map
        (twoDescentMap p hp_ne2 d) :=
    AddSubgroup.mem_map.mpr
      ⟨P₂, AddSubgroup.subset_closure (Or.inl (Or.inr (Or.inl rfl))), rfl⟩
  have hP₃_img : twoDescentMap p hp_ne2 d P₃ ∈
      (AddSubgroup.closure ({P₁, P₂, P₃} ∪ {P : G | (2 : ℕ) • P = 0})).map
        (twoDescentMap p hp_ne2 d) :=
    AddSubgroup.mem_map.mpr
      ⟨P₃, AddSubgroup.subset_closure (Or.inl (Or.inr (Or.inr rfl))), rfl⟩
  let v₁ := twoDescentMap p hp_ne2 d P₁
  let v₂ := twoDescentMap p hp_ne2 d P₂
  let v₃ := twoDescentMap p hp_ne2 d P₃
  have hpair : ∀ u v : ZMod 2 × ZMod 2,
      u ∈ ({v₁, v₂, v₃} : Set _) → v ∈ ({v₁, v₂, v₃} : Set _) →
      u = 0 ∨ v = 0 ∨ u = v := by
    intro u v hu hv
    by_contra hcon
    push Not at hcon
    have hsub : AddSubgroup.closure {u, v} ≤
        (AddSubgroup.closure ({P₁, P₂, P₃} ∪ {P : G | (2 : ℕ) • P = 0})).map
          (twoDescentMap p hp_ne2 d) := by
      rw [AddSubgroup.closure_le]
      rintro x (rfl | rfl)
      · rcases hu with rfl | rfl | rfl <;> assumption
      · rcases hv with rfl | rfl | rfl <;> assumption
    rw [zmod2_prod_closure_eq_top hcon.1 hcon.2.1 hcon.2.2, top_le_iff] at hsub
    exact hnot_top hsub
  by_cases hzero : v₁ = 0 ∨ v₂ = 0 ∨ v₃ = 0
  · rcases hzero with h0 | h0 | h0
    · rw [show v₁ = twoDescentMap p hp_ne2 d P₁ from rfl, twoDescentMap_eq_zero_iff,
        hP₁_eq, two_descent_cmCurve h2 d.ne_zero hns₁, hsq_x1, hsq_x1_add] at h0
      exact ⟨h0.1, h0.2.2⟩
    · rw [show v₂ = twoDescentMap p hp_ne2 d P₂ from rfl, twoDescentMap_eq_zero_iff,
        hP₂_eq, two_descent_cmCurve h2 d.ne_zero hns₂, hsq_x2, hsq_x2_add] at h0
      exact ⟨h0.2.2, h0.1⟩
    · rw [show v₃ = twoDescentMap p hp_ne2 d P₃ from rfl, twoDescentMap_eq_zero_iff,
        hP₃_eq, two_descent_cmCurve h2 d.ne_zero hns₃, hsq_x3_sub, hsq_x3_add] at h0
      exact ⟨h0.2.1, h0.2.2⟩
  push Not at hzero
  have hv13 : v₁ = v₃ :=
    (hpair v₁ v₃ (Set.mem_insert _ _) (by simp)).resolve_left hzero.1
      |>.resolve_left hzero.2.2
  have hv23 : v₂ = v₃ :=
    (hpair v₂ v₃ (by simp) (by simp)).resolve_left hzero.2.1 |>.resolve_left hzero.2.2
  have h13_zero : twoDescentMap p hp_ne2 d (P₁ + P₃) = 0 := by
    rw [map_add]
    change v₁ + v₃ = 0
    rw [hv13, ← two_nsmul]
    exact zmod2_prod_two_nsmul v₃
  have h23_zero : twoDescentMap p hp_ne2 d (P₂ + P₃) = 0 := by
    rw [map_add]
    change v₂ + v₃ = 0
    rw [hv23, ← two_nsmul]
    exact zmod2_prod_two_nsmul v₃
  have add_eq_T₀ : ∀ {xa ya xb yb : ZMod p}
      (hxa : (cmCurve.twistCurve (d : ZMod p)).toAffine.Nonsingular xa ya)
      (hxb : (cmCurve.twistCurve (d : ZMod p)).toAffine.Nonsingular xb yb)
      (hne : xa ≠ xb)
      (h0 : (cmCurve.twistCurve (d : ZMod p)).toAffine.addX xa xb
        ((cmCurve.twistCurve (d : ZMod p)).toAffine.slope xa xb ya yb) = 0),
      Point.some xa ya hxa + Point.some xb yb hxb =
        Point.some 0 0 (cmCurve_twist_nonsingular_T₀ h2 d.ne_zero) := by
    intro xa ya xb yb hxa hxb hne h0
    rcases hsum : Point.some xa ya hxa + Point.some xb yb hxb with _ | ⟨xs, ys, hns_s⟩
    · rw [Point.add_of_X_ne hne] at hsum
      cases hsum
    · rw [Point.add_of_X_ne hne] at hsum
      have hxs : xs = 0 := (Point.some.inj hsum).1.symm.trans h0
      have hys : ys = 0 := by
        simpa [hxs] using (cmCurve_twist_equation_iff (d : ZMod p) xs ys).mp hns_s.left
      congr 1
  have sq_of_mul_sq_sq : ∀ (A z : ZMod p), z ≠ 0 →
      (3 * A) * (2 * (2 * z ^ 2)) = 6 * A0 * A1 * Am1 → IsSquare (3 * A) := by
    intro A z hz hfac
    exact (zmod_isSquare_mul_iff (3 * A) (mul_ne_zero h2 (mul_ne_zero h2 (pow_ne_zero 2 hz)))
      ⟨2 * z, by ring⟩).mp (hfac ▸ hdw_sq)
  have hAm1_sq : IsSquare (3 * Am1) := by
    have hx13_ne : x₁ ≠ x₃ := by
      intro heq
      have hcalc : x₁ - x₃ =
          -(d : ZMod p) * ((t ^ 2 - 1) ^ 2 * Am1) / (6 * t ^ 2 * (t ^ 2 + 1) ^ 2) := by
        dsimp only [x₁, x₃]
        rw [hA0_eq, hA1_eq, hAm1_eq]
        field_simp [h2, h3, h6_ne, ht0, h2p]
        ring
      rw [sub_eq_zero.mpr heq] at hcalc
      have hd_mul := congrArg (· * (6 * t ^ 2 * (t ^ 2 + 1) ^ 2)) hcalc.symm
      have hden_ne : 6 * t ^ 2 * (t ^ 2 + 1) ^ 2 ≠ 0 :=
        mul_ne_zero (mul_ne_zero h6_ne (pow_ne_zero 2 ht0)) (pow_ne_zero 2 h2p)
      rw [zero_mul, div_mul_cancel₀ _ hden_ne] at hd_mul
      have h0 := (mul_eq_zero.mp hd_mul).resolve_left hmd_ne
      exact hAm1_ne ((mul_eq_zero.mp h0).resolve_left (pow_ne_zero 2 h2m))
    rw [hP₁_eq, hP₃_eq, Point.add_of_X_ne hx13_ne, twoDescentMap_eq_zero_iff,
      two_descent_cmCurve h2 d.ne_zero] at h13_zero
    let L13 := (cmCurve.twistCurve (d : ZMod p)).toAffine.slope x₁ x₃ y₁ y₃
    let x13 := (cmCurve.twistCurve (d : ZMod p)).toAffine.addX x₁ x₃ L13
    change IsSquare x13 ∧ _ ∧ _ at h13_zero
    let S13 : ZMod p := 1 + 6 * t + 7 * t ^ 2 + 12 * t ^ 3 + 7 * t ^ 4 + 6 * t ^ 5 + t ^ 6
    have hx13_id : x13 * (3 * Am1 * (t ^ 2 + 1) ^ 2 * (t + 1) ^ 4) = -(d : ZMod p) * S13 ^ 2 := by
      have hL13_eq : L13 = (y₁ - y₃) / (x₁ - x₃) :=
        WeierstrassCurve.Affine.slope_of_X_ne hx13_ne
      have hx_diff : x₁ - x₃ =
          -(d : ZMod p) * ((t - 1) ^ 2 * (t + 1) ^ 2 * Am1) / (6 * t ^ 2 * (t ^ 2 + 1) ^ 2) := by
        dsimp only [x₁, x₃]
        rw [hA0_eq, hA1_eq, hAm1_eq]
        field_simp [h2, h3, h6_ne, ht0, h2p]
        ring
      have hy_diff : y₁ - y₃ =
          -(d : ZMod p) ^ 2 * w * ((t - 1) ^ 2 * (t ^ 4 + 2 * t ^ 3 + 6 * t ^ 2 + 2 * t + 1)) /
            (36 * t ^ 3 * (t ^ 2 + 1) ^ 3) := by
        dsimp only [y₁, y₃]
        field_simp [h9_ne, h36_ne, ht0, h2p]
        ring
      have hL13_simp : L13 = (d : ZMod p) * w * (t ^ 4 + 2 * t ^ 3 + 6 * t ^ 2 + 2 * t + 1) /
          (6 * t * (t ^ 2 + 1) * (t + 1) ^ 2 * Am1) := by
        rw [hL13_eq, hy_diff, hx_diff]
        field_simp [h2, h3, h6_ne, h36_ne, ht0, h2p, htp1, htm1, hAm1_ne]
        ring
      have hL13_sq : L13 ^ 2 =
          (d : ZMod p) * A0 * A1 * (t ^ 4 + 2 * t ^ 3 + 6 * t ^ 2 + 2 * t + 1) ^ 2 /
            (6 * t ^ 2 * (t ^ 2 + 1) ^ 2 * (t + 1) ^ 4 * Am1) := by
        rw [hL13_simp, div_pow, mul_pow, mul_pow,
          show (d : ZMod p) ^ 2 * w ^ 2 = d * ((d : ZMod p) * w ^ 2) by ring, hg_fac]
        field_simp [h6_ne, ht0, h2p, htp1, hAm1_ne]
      simp only [x13, WeierstrassCurve.Affine.addX, cmCurve, EllipticModelℤ.twistCurve, hL13_sq,
        sub_zero]
      dsimp only [x₁, x₃, S13]
      rw [show (6 : ZMod p) = 2 * 3 by norm_num]
      field_simp [h2, h3, ht0, h2p, htp1, hAm1_ne]
      rw [hA0_eq, hA1_eq, hAm1_eq]
      ring
    by_cases hS13 : S13 = 0
    · have hx13_0 : x13 = 0 := by
        have h0 : x13 * (3 * Am1 * (t ^ 2 + 1) ^ 2 * (t + 1) ^ 4) = 0 := by
          rw [hx13_id, hS13]
          ring
        have hden : 3 * Am1 * (t ^ 2 + 1) ^ 2 * (t + 1) ^ 4 ≠ 0 :=
          mul_ne_zero (mul_ne_zero (mul_ne_zero h3 hAm1_ne) (pow_ne_zero 2 h2p))
            (pow_ne_zero 4 htp1)
        exact (mul_eq_zero.mp h0).resolve_right hden
      have hmul_x := cmCurve_twist_add_eq_T₀_mul_x h2 d.ne_zero hns₁ hns₃
        (add_eq_T₀ hns₁ hns₃ hx13_ne hx13_0)
      have hA01_sq : A0 * A1 = 2 * (3 * t * (t ^ 2 + 1)) ^ 2 := by
        dsimp only [x₁, x₃] at hmul_x
        refine mul_left_cancel₀ (pow_ne_zero 2 d.ne_zero) ?_
        field_simp [h2, h3, h6_ne, ht0, h2p] at hmul_x ⊢
        linear_combination -hmul_x
      refine sq_of_mul_sq_sq Am1 (3 * t * (t ^ 2 + 1)) (mul_ne_zero (mul_ne_zero h3 ht0) h2p) ?_
      rw [← hA01_sq]
      ring
    · have hx13_ne0 : x13 ≠ 0 := by
        intro h0
        have h0' := hx13_id
        rw [h0, zero_mul] at h0'
        exact mul_ne_zero hmd_ne (pow_ne_zero 2 hS13) h0'.symm
      have h3Am1 : 3 * Am1 = (-(d : ZMod p) * S13 ^ 2) / (x13 * (t ^ 2 + 1) ^ 2 * (t + 1) ^ 4) := by
        field_simp [h3, hAm1_ne, h2p, htp1, hx13_ne0]
        linear_combination hx13_id
      rw [h3Am1]
      exact (hmd_sq.mul (IsSquare.sq S13)).div
        ((h13_zero.1.mul (IsSquare.sq (t ^ 2 + 1))).mul ⟨(t + 1) ^ 2, by ring⟩)
  refine ⟨?_, hAm1_sq⟩
  by_cases hx23 : x₂ = x₃
  · have hA1_sq : IsSquare (3 * A1) := by rwa [← hsq_x3, ← hx23, hsq_x2]
    rwa [← hsq_x3_sub, ← hx23, hsq_x2_sub]
  · rw [hP₂_eq, hP₃_eq, Point.add_of_X_ne hx23, twoDescentMap_eq_zero_iff,
      two_descent_cmCurve h2 d.ne_zero] at h23_zero
    let L23 := (cmCurve.twistCurve (d : ZMod p)).toAffine.slope x₂ x₃ y₂ y₃
    let x23 := (cmCurve.twistCurve (d : ZMod p)).toAffine.addX x₂ x₃ L23
    change IsSquare x23 ∧ _ ∧ _ at h23_zero
    let S23 : ZMod p := 1 - 4 * t + 5 * t ^ 2 - 5 * t ^ 4 - 4 * t ^ 5 - t ^ 6
    let D23 : ZMod p := t ^ 8 + 14 * t ^ 4 + 1
    have hD23_ne : D23 ≠ 0 := by
      intro h0
      apply hx23
      apply sub_eq_zero.mp
      have hcalc : x₂ - x₃ = -(d : ZMod p) * D23 / (6 * t ^ 2 * (t ^ 2 - 1) ^ 2) := by
        dsimp only [x₂, x₃, D23]
        rw [hAm1_eq, hA1_eq]
        field_simp [h2, h3, h6_ne, ht0, h2m]
        ring
      rw [h0, mul_zero, zero_div] at hcalc
      exact hcalc
    have hx23_id : x23 * (3 * D23 ^ 2) = -(d : ZMod p) * A0 * S23 ^ 2 := by
      have hL23_eq : L23 = (y₂ - y₃) / (x₂ - x₃) :=
        WeierstrassCurve.Affine.slope_of_X_ne hx23
      have hx_diff : x₂ - x₃ = -(d : ZMod p) * D23 / (6 * t ^ 2 * (t ^ 2 - 1) ^ 2) := by
        dsimp only [x₂, x₃, D23]
        rw [hAm1_eq, hA1_eq]
        field_simp [h2, h3, h6_ne, ht0, h2m]
        ring
      have hy_diff : y₂ - y₃ = (d : ZMod p) ^ 2 * w * (8 * t ^ 3 - (t ^ 2 - 1) ^ 3) /
          (36 * t ^ 3 * (t ^ 2 - 1) ^ 3) := by
        dsimp only [y₂, y₃]
        field_simp [h9_ne, h36_ne, ht0, h2m]
        ring
      have hL23_simp : L23 = -(d : ZMod p) * w * (8 * t ^ 3 - (t ^ 2 - 1) ^ 3) /
          (6 * t * (t ^ 2 - 1) * D23) := by
        rw [hL23_eq, hy_diff, hx_diff]
        field_simp [h2, h3, h6_ne, h36_ne, ht0, h2m, hD23_ne]
        ring
      have hL23_sq : L23 ^ 2 = (d : ZMod p) * A0 * A1 * Am1 * (8 * t ^ 3 - (t ^ 2 - 1) ^ 3) ^ 2 /
          (6 * t ^ 2 * (t ^ 2 - 1) ^ 2 * D23 ^ 2) := by
        rw [hL23_simp, div_pow, mul_pow, mul_pow, neg_sq,
          show (d : ZMod p) ^ 2 * w ^ 2 = d * ((d : ZMod p) * w ^ 2) by ring, hg_fac]
        field_simp [h6_ne, ht0, h2m, hD23_ne]
      simp only [x23, WeierstrassCurve.Affine.addX, cmCurve, EllipticModelℤ.twistCurve, hL23_sq,
        sub_zero]
      dsimp only [x₂, x₃, S23]
      rw [show (6 : ZMod p) = 2 * 3 by norm_num]
      field_simp [h2, h3, ht0, h2m, hD23_ne]
      dsimp only [D23]
      rw [hA0_eq, hA1_eq, hAm1_eq]
      ring
    by_cases hS23 : S23 = 0
    · have hx23_0 : x23 = 0 := by
        have h0 : x23 * (3 * D23 ^ 2) = 0 := by
          rw [hx23_id, hS23]
          ring
        exact (mul_eq_zero.mp h0).resolve_right (mul_ne_zero h3 (pow_ne_zero 2 hD23_ne))
      have hmul_x := cmCurve_twist_add_eq_T₀_mul_x h2 d.ne_zero hns₂ hns₃
        (add_eq_T₀ hns₂ hns₃ hx23 hx23_0)
      have hAm1_1_sq : Am1 * A1 = 2 * (3 * t * (t ^ 2 - 1)) ^ 2 := by
        dsimp only [x₂, x₃] at hmul_x
        refine mul_left_cancel₀ (pow_ne_zero 2 d.ne_zero) ?_
        field_simp [h2, h3, h6_ne, ht0, h2m] at hmul_x ⊢
        linear_combination -hmul_x
      refine sq_of_mul_sq_sq A0 (3 * t * (t ^ 2 - 1)) (mul_ne_zero (mul_ne_zero h3 ht0) h2m) ?_
      rw [← hAm1_1_sq]
      ring
    · have h3A0 : 3 * A0 = (x23 * (3 * D23) ^ 2) / (-(d : ZMod p) * S23 ^ 2) := by
        field_simp [d.ne_zero, hS23]
        linear_combination hx23_id
      rw [h3A0]
      exact (h23_zero.1.mul (IsSquare.sq (3 * D23))).div (hmd_sq.mul (IsSquare.sq S23))

private lemma rs_prop_8_10_p1_bad_card_le (hp7 : 7 < p) (hp4 : p % 4 = 1) {r : ℕ} (hr2 : 2 < r)
    (hr_mem : r ∈
      let h2 : (2 : ZMod p) ≠ 0 := two_ne_zero_zmod (by omega)
      let _ : (cmCurve.twistCurve (d : ZMod p)).IsElliptic := cmCurve_twist_isElliptic h2 d.ne_zero
      let _ : Finite (cmCurve.twistCurve (d : ZMod p)).toAffine.Point := rs_finite_twistPoint d
      primeSetP1 (cmCurve.twistCurve (d : ZMod p)).toAffine.Point) :
    ((rsBadQuotSet d (by omega) r).card : ℝ) ≤
      ((p : ℝ) + 1) / (2 * (r : ℝ) ^ 3) + (4 + (r : ℝ) ^ (-(3 : ℤ))) * Real.sqrt p := by
  have h2 : (2 : ZMod p) ≠ 0 := two_ne_zero_zmod (by omega)
  have _ : (cmCurve.twistCurve (d : ZMod p)).IsElliptic := cmCurve_twist_isElliptic h2 d.ne_zero
  let G := (cmCurve.twistCurve (d : ZMod p)).toAffine.Point
  let gK := rubinSilverbergCurve.g.map (Int.castRingHom (ZMod p))
  let B_r := rsBadQuotSet d (by omega) r
  have _ : Finite G := rs_finite_twistPoint d
  obtain ⟨hr_prime, hr_dvd, hr_dim⟩ := mem_primeSetP1_iff.mp hr_mem
  have hr_ne_p : r ≠ p := fun heq ↦ (cmCurve_twist_hasse_and_not_dvd_p d hp7 hp4).2.1 (heq ▸ hr_dvd)
  have _ : Fact r.Prime := ⟨hr_prime⟩
  have _ : Finite (ellMulQuot G r) := inferInstance
  let _ := Fintype.ofFinite (ellMulQuot G r)
  have _ : Module.Finite (ZMod r) (ellMulQuot G r) := Module.Finite.of_finite
  let φV : ellMulQuot G r ≃ₗ[ZMod r] ZMod r :=
    LinearEquiv.ofFinrankEq (ellMulQuot G r) (ZMod r) (by rw [hr_dim, Module.finrank_self])
  let U : AddSubgroup G := (ellMulQuotMk G r).ker
  have hcardU : Nat.card (G ⧸ U) = r := by
    rw [Nat.card_congr (QuotientAddGroup.quotientKerEquivOfSurjective (ellMulQuotMk G r)
      (ellMulQuotMk_surjective G r)).toEquiv, Nat.card_congr φV.toEquiv, Nat.card_zmod]
  have h3 : (3 : ZMod p) ≠ 0 := zmod_three_ne_zero (by omega)
  have hg_sq : Squarefree gK := by
    dsimp only [gK]; rw [rubinSilverbergCurve_g]; exact squarefree_rubinSilverbergG_map h2 h3
  have hg_deg : 0 < gK.natDegree := by
    dsimp only [gK]; rw [rubinSilverbergCurve_g, rubinSilverbergG_map_natDegree h2 h3]; decide
  have _ : Fact (Irreducible (twistCurvePoly (ZMod p) gK (d : ZMod p))) :=
    ⟨irreducible_twistCurvePoly_rubinSilverberg h2 h3 d.ne_zero⟩
  let F := HyperellipticField (ZMod p) gK (d : ZMod p)
  have hF_ff : TauCeti.IsFunctionField (ZMod p) F := HyperellipticField.isFunctionField
  let evalP (i : Fin 3) (P : { Q : TauCeti.Place (ZMod p) F // Q.degree = 1 }) :=
    evalPlace (rsMorphism i) (ZMod p) (d : ZMod p)
      (rsMorphism_hasGoodReductionAt i Fact.out (by omega)).xDenK_ne_zero_zmod
      (rsMorphism_hasGoodReductionAt i Fact.out (by omega)).rDenK_ne_zero_zmod
      ((rsMorphism i).twistXRat_ne_C_of_xRat_ne_C d.ne_zero
        (rsMorphism_hasGoodReductionAt i Fact.out (by omega)).xRat_ne_C_zmod) P
  have hmem_U : ∀ (t : ZMod p) (htB : t ∈ B_r), ∀ i : Fin 3,
      rsEvalPt d (by omega) i (chosenPoint gK (d : ZMod p) (Finset.mem_filter.mp htB).1) ∈ U := by
    intro t htB i
    have ht := (Finset.mem_filter.mp htB).1
    have hnot := (Finset.mem_filter.mp htB).2
    let pt := chosenPoint gK (d : ZMod p) ht
    by_contra hnotU
    apply hnot; refine ⟨ht, ?_⟩
    rw [eq_top_iff]; rintro y -
    have hz_sub : AddSubgroup.zmultiples (φV (ellMulQuotMk G r (rsEvalPt d (by omega) i pt))) = ⊤ := by
      have hnz : φV (ellMulQuotMk G r (rsEvalPt d (by omega) i pt)) ≠ 0 :=
        fun h0 ↦ hnotU (φV.injective (by simpa using h0))
      have hcard_r : Nat.card (ZMod r) = r := Nat.card_zmod r
      have hdvd : Nat.card (AddSubgroup.zmultiples (φV (ellMulQuotMk G r (rsEvalPt d (by omega) i pt)))) ∣ r := by
        have h1 : Nat.card (AddSubgroup.zmultiples (φV (ellMulQuotMk G r (rsEvalPt d (by omega) i pt)))) ∣
            Nat.card (ZMod r) := ⟨_, (AddSubgroup.zmultiples _).card_mul_index.symm⟩
        rwa [hcard_r] at h1
      have hne1 : Nat.card (AddSubgroup.zmultiples (φV (ellMulQuotMk G r (rsEvalPt d (by omega) i pt)))) ≠ 1 :=
        fun h1 ↦ hnz (congrArg Subtype.val (@Subsingleton.elim _ (Nat.card_eq_one_iff_unique.mp h1).1
          ⟨φV (ellMulQuotMk G r (rsEvalPt d (by omega) i pt)), AddSubgroup.mem_zmultiples _⟩ 0))
      exact AddSubgroup.eq_top_of_card_eq _ (by rw [hcard_r]; exact (hr_prime.dvd_iff_eq hne1).mp hdvd |>.symm)
    have hmem_z : φV y ∈ AddSubgroup.zmultiples (φV (ellMulQuotMk G r (rsEvalPt d (by omega) i pt))) := by
      rw [hz_sub]; trivial
    rcases AddSubgroup.mem_zmultiples_iff.mp hmem_z with ⟨k, hk⟩
    refine AddSubgroup.mem_map.mpr ⟨k • rsEvalPt d (by omega) i pt,
      AddSubgroup.zsmul_mem _ (AddSubgroup.subset_closure (Or.inl (by
        fin_cases i <;> simp [pt, gK, rubinSilverbergCurve_g]))) k,
      by rw [map_zsmul]; exact φV.injective (by rw [map_zsmul, hk])⟩
  have _ : Finite { Q : TauCeti.Place (ZMod p) F // Q.degree = 1 } :=
    (finite_setOf_degree_eq_one (ZMod p) F hF_ff).to_subtype
  let _ := Fintype.ofFinite { Q : TauCeti.Place (ZMod p) F // Q.degree = 1 }
  let mapPt : B_r × Bool → { P : { Q : TauCeti.Place (ZMod p) F // Q.degree = 1 } //
      ∀ i : Fin 3, evalP i P ∈ U } := fun ⟨⟨t, htB⟩, b⟩ ↦
    let pt := chosenPoint gK (d : ZMod p) (Finset.mem_filter.mp htB).1
    ⟨placeOfAffinePoint h2 rubinSilverbergCurve hg_sq hg_deg d.ne_zero (if b then pt else pt.inv),
      fun i ↦ by
        change rsEvalPt d (by omega) i (if b then pt else pt.inv) ∈ U
        cases b
        · simp only [Bool.false_eq_true, ↓reduceIte]
          rw [(rs_chosenPoint_inv_eval_pub d (by omega) (Finset.mem_filter.mp htB).1).2 i]
          exact U.neg_mem (hmem_U t htB i)
        · exact hmem_U t htB i⟩
  have hmap_inj : Function.Injective mapPt := by
    rintro ⟨⟨t₁, ht₁B⟩, b₁⟩ ⟨⟨t₂, ht₂B⟩, b₂⟩ heq
    have hpt_eq := placeOfAffinePoint_injective h2 rubinSilverbergCurve hg_sq hg_deg d.ne_zero
      (congrArg (fun x ↦ x.1.1) heq)
    have ht_eq : t₁ = t₂ := by
      have hinv_t : ∀ pt : HyperellipticAffinePoint gK (d : ZMod p), pt.inv.t = pt.t := fun _ ↦ rfl
      have ht' := congrArg HyperellipticAffinePoint.t hpt_eq
      cases b₁ <;> cases b₂ <;> simpa [chosenPoint_t, hinv_t] using ht'
    subst ht_eq
    have hne_inv := (rs_chosenPoint_inv_eval_pub d (by omega) (Finset.mem_filter.mp ht₁B).1).1
    cases b₁ <;> cases b₂
    · rfl
    · simp only [Bool.false_eq_true, ↓reduceIte] at hpt_eq; exact absurd hpt_eq hne_inv
    · simp only [Bool.false_eq_true, ↓reduceIte] at hpt_eq; exact absurd hpt_eq.symm hne_inv
    · rfl
  have hle_nat : 2 * B_r.card ≤
      Nat.card { P : { Q : TauCeti.Place (ZMod p) F // Q.degree = 1 } // ∀ i : Fin 3, evalP i P ∈ U } := by
    rw [show 2 * B_r.card = Nat.card (B_r × Bool) by
      rw [Nat.card_eq_fintype_card, Fintype.card_prod, Fintype.card_coe, Fintype.card_bool, mul_comm]]
    exact Nat.card_le_card_of_injective mapPt hmap_inj
  have hcov := rs_threefold_cover_bound hp7 hp4 d hr_prime hr2 hr_ne_p U hcardU
  have hdiv : (B_r.card : ℝ) ≤
      (((p : ℝ) + 1) / (r : ℝ) ^ 3 + (8 + 2 * (r : ℝ) ^ (-(3 : ℤ))) * Real.sqrt p) / 2 := by
    linarith [(by exact_mod_cast hle_nat : (2 : ℝ) * (B_r.card : ℝ) ≤ _).trans hcov]
  exact hdiv.trans_eq (by ring)

end RSZModTwist

end RSZModHelpers

end Prop810Helpers

/-- Lower bound on the cardinality of the non-ramified good `t`-set `A'`. -/
private lemma rs_goodTSet_filter_card_ge
    {p : ℕ} [hp_fact : Fact p.Prime] (hp7 : 7 < p) (d : (ZMod p)ˣ) :
    let gK := rubinSilverbergCurve.g.map (Int.castRingHom (ZMod p))
    let A := goodTSet gK (d : ZMod p)
    let A' := A.filter fun t ↦ t * (t ^ 4 - 1) ≠ 0
    ((p : ℝ) + 1) / 2 - 5 * Real.sqrt p - 12 ≤ (A'.card : ℝ) := by
  intro gK A A'
  have hg_good : rubinSilverbergCurve.HasGoodReductionAt p :=
    rubinSilverbergCurve_hasGoodReductionAt hp_fact.out (by omega)
  have hA_lb : ((p : ℝ) + 1) / 2 - 5 * Real.sqrt p - 7 ≤ (A.card : ℝ) := by
    have h37 := lemma_3_7_two_mul_ge hg_good d.ne_zero (Crv := rubinSilverbergCurve)
    change (p : ℝ) - 2 * 5 * Real.sqrt p - 2 * 5 - 3 ≤ 2 * (A.card : ℝ) at h37
    linarith
  have hpart :=
    Finset.card_filter_add_card_filter_not (s := A) (p := fun t ↦ t * (t ^ 4 - 1) ≠ 0)
  have hroots_le : (A.filter fun t ↦ ¬ t * (t ^ 4 - 1) ≠ 0).card ≤ 5 := by
    refine (Finset.card_le_card fun t ht ↦ ?_).trans rs_poly_t_roots_card_le_five
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, not_not.mp (Finset.mem_filter.mp ht).2⟩
  have hA_le_nat : A.card ≤ A'.card + 5 := by
    rw [← hpart]
    exact Nat.add_le_add_left hroots_le _
  have hA_le : (A.card : ℝ) ≤ (A'.card : ℝ) + 5 := by
    exact_mod_cast hA_le_nat
  linarith

/-- Upper bound on bad `t` parameters for the 2-descent quotient `E_d(𝔽_p)/2`. -/
private lemma rs_badQuotSet_two_card_le
    {p : ℕ} [hp_fact : Fact p.Prime] (hp7 : 7 < p) (hp4 : p % 4 = 1) (d : (ZMod p)ˣ) :
    let gK := rubinSilverbergCurve.g.map (Int.castRingHom (ZMod p))
    let A' := (goodTSet gK (d : ZMod p)).filter fun t ↦ t * (t ^ 4 - 1) ≠ 0
    let B₂ := A' ∩ rsBadQuotSet d (by omega) 2
    (B₂.card : ℝ) ≤ ((p : ℝ) + 1) / 8 + (17 / 4 : ℝ) * Real.sqrt p := by
  intro gK A' B₂
  have hp5 : 5 ≤ p := by omega
  have hp_ne2 : p ≠ 2 := by omega
  have h2 : (2 : ZMod p) ≠ 0 := two_ne_zero_zmod (by omega)
  have h3 : (3 : ZMod p) ≠ 0 := zmod_three_ne_zero (by omega)
  have _ : (cmCurve.toWeierstrassCurve (ZMod p)).IsElliptic := cmCurve_isElliptic h2
  have _ : (cmCurve.twistCurve (d : ZMod p)).IsElliptic := cmCurve_twist_isElliptic h2 d.ne_zero
  let G := (cmCurve.twistCurve (d : ZMod p)).toAffine.Point
  rcases (show p % 8 = 1 ∨ p % 8 = 5 by omega) with hp8 | hp8
  · let S_coset := Finset.univ.filter fun t : ZMod p ↦
      (∃ w : ZMod p, w ≠ 0 ∧ (d : ZMod p) * w ^ 2 = eval t gK) ∧
      IsSquare (((Units.mk0 (3 : ZMod p) h3 : (ZMod p)ˣ) : ZMod p) *
        eval t (rsA0.map (Int.castRingHom (ZMod p)))) ∧
      IsSquare (((Units.mk0 (3 : ZMod p) h3 : (ZMod p)ˣ) : ZMod p) *
        eval t (rsAm1.map (Int.castRingHom (ZMod p))))
    have hB₂_sub : B₂ ⊆ S_coset := by
      intro t htB₂
      obtain ⟨htA', htBad⟩ := Finset.mem_inter.mp htB₂
      obtain ⟨htA, ht4⟩ := Finset.mem_filter.mp htA'
      have hnot2 := (Finset.mem_filter.mp htBad).2
      let w := chosenW gK (d : ZMod p) htA
      have hw0 : w ≠ 0 := chosenW_ne_zero gK (d : ZMod p) htA
      have hweq : (d : ZMod p) * w ^ 2 = eval t gK := chosenW_eq gK (d : ZMod p) htA
      have heval := rs_evalPointZMod_eq_rsPoint d (by omega : 3 < p) ht4 hweq
      have hnot2_td : (AddSubgroup.closure
          ({rsPoint₁ (d : ZMod p) h2 h3 ht4 hweq,
            rsPoint₂ (d : ZMod p) h2 h3 ht4 hweq,
            rsPoint₃ (d : ZMod p) h2 h3 ht4 hweq} ∪
            {P : G | (2 : ℕ) • P = 0})).map (twoDescentMap p hp_ne2 d) ≠ ⊤ := by
        apply mt (rs_twoDescentMap_closure_iff_ellMulQuot d hp_ne2 _).mpr
        intro htop
        apply hnot2
        refine ⟨htA, ?_⟩
        have hcpt : chosenPoint gK (d : ZMod p) htA = ⟨t, w, hweq⟩ := rfl
        have hc_eq : ({rsEvalPt d (by omega) 0 (chosenPoint gK (d : ZMod p) htA),
            rsEvalPt d (by omega) 1 (chosenPoint gK (d : ZMod p) htA),
            rsEvalPt d (by omega) 2 (chosenPoint gK (d : ZMod p) htA)} : Set G) =
            {rsPoint₁ (d : ZMod p) h2 h3 ht4 hweq,
             rsPoint₂ (d : ZMod p) h2 h3 ht4 hweq,
             rsPoint₃ (d : ZMod p) h2 h3 ht4 hweq} := by
          rw [hcpt, heval.1, heval.2.1, heval.2.2]
        dsimp only [rsGenSubgroup]
        rwa [hc_eq]
      obtain ⟨_, hA0_sq, hAm1_sq⟩ :=
        rs_twoDescent_mod_eight_eq_one_bad d hp5 hp8 ht4 hw0 hweq hnot2_td
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨w, hw0, hweq⟩, hA0_sq, hAm1_sq⟩
    have hB₂_card : (B₂.card : ℝ) ≤ (S_coset.card : ℝ) := by
      exact_mod_cast Finset.card_le_card hB₂_sub
    exact hB₂_card.trans (rs_bad_coset_card_le hp5 d (Units.mk0 3 h3) (Units.mk0 3 h3))
  · let S_ns := Finset.univ.filter fun t : ZMod p ↦
      ∃ (ht : t * (t ^ 4 - 1) ≠ 0) (w : ZMod p), w ≠ 0 ∧
        ∃ (hcurve : (d : ZMod p) * w ^ 2 = eval t gK),
        let T₁ : G := .some (d : ZMod p) 0 (cmCurve_twist_nonsingular_T₁ h2 d.ne_zero)
        AddSubgroup.closure
          { twoDescentMap p hp_ne2 d T₁,
            twoDescentMap p hp_ne2 d (rsPoint₁ (d : ZMod p) h2 h3 ht hcurve),
            twoDescentMap p hp_ne2 d (rsPoint₂ (d : ZMod p) h2 h3 ht hcurve),
            twoDescentMap p hp_ne2 d (rsPoint₃ (d : ZMod p) h2 h3 ht hcurve) } ≠ ⊤
    have hB₂_sub : B₂ ⊆ S_ns := by
      intro t htB₂
      obtain ⟨htA', htBad⟩ := Finset.mem_inter.mp htB₂
      obtain ⟨htA, ht4⟩ := Finset.mem_filter.mp htA'
      have hnot2 := (Finset.mem_filter.mp htBad).2
      let w := chosenW gK (d : ZMod p) htA
      have hw0 : w ≠ 0 := chosenW_ne_zero gK (d : ZMod p) htA
      have hweq : (d : ZMod p) * w ^ 2 = eval t gK := chosenW_eq gK (d : ZMod p) htA
      have heval := rs_evalPointZMod_eq_rsPoint d (by omega : 3 < p) ht4 hweq
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht4, w, hw0, hweq, fun htop_sub ↦ ?_⟩
      apply hnot2
      refine ⟨htA, ?_⟩
      have hcpt : chosenPoint gK (d : ZMod p) htA = ⟨t, w, hweq⟩ := rfl
      rw [rsGenSubgroup, hcpt, heval.1, heval.2.1, heval.2.2,
        rs_twoDescentMap_closure_iff_ellMulQuot d hp_ne2, eq_top_iff, ← htop_sub,
        AddSubgroup.closure_le]
      let T₁ : G := .some (d : ZMod p) 0 (cmCurve_twist_nonsingular_T₁ h2 d.ne_zero)
      have hT₁_mem : T₁ ∈ {P : G | (2 : ℕ) • P = 0} :=
        (cmCurve_twist_twoTorsion_iff h2 d.ne_zero T₁).mpr (Or.inr (Or.inr (Or.inl rfl)))
      rintro y (rfl | rfl | rfl | rfl)
      · exact AddSubgroup.mem_map.mpr
          ⟨T₁, AddSubgroup.subset_closure (Or.inr hT₁_mem), rfl⟩
      · exact AddSubgroup.mem_map.mpr
          ⟨_, AddSubgroup.subset_closure (Or.inl (Or.inl rfl)), rfl⟩
      · exact AddSubgroup.mem_map.mpr
          ⟨_, AddSubgroup.subset_closure (Or.inl (Or.inr (Or.inl rfl))), rfl⟩
      · exact AddSubgroup.mem_map.mpr
          ⟨_, AddSubgroup.subset_closure (Or.inl (Or.inr (Or.inr rfl))), rfl⟩
    have hB₂_card : (B₂.card : ℝ) ≤ (S_ns.card : ℝ) := by
      exact_mod_cast Finset.card_le_card hB₂_sub
    exact hB₂_card.trans (rs_non_spanning_card_le hp5 hp8 d)

/-- Upper bound on bad `t` parameters for an odd prime `q ∈ P₂`. -/
private lemma rs_badQuotSet_p2_card_le
    {p : ℕ} [hp_fact : Fact p.Prime] (hp7 : 7 < p) (hp4 : p % 4 = 1) (d : (ZMod p)ˣ)
    {q : ℕ} (hq2 : 2 < q)
    (hq_mem : q ∈
      let h2 : (2 : ZMod p) ≠ 0 := two_ne_zero_zmod (by omega)
      let _ : (cmCurve.twistCurve (d : ZMod p)).IsElliptic :=
        cmCurve_twist_isElliptic h2 d.ne_zero
      let _ : Finite (cmCurve.twistCurve (d : ZMod p)).toAffine.Point := rs_finite_twistPoint d
      primeSetP2 (cmCurve.twistCurve (d : ZMod p)).toAffine.Point) :
    let G := (cmCurve.twistCurve (d : ZMod p)).toAffine.Point
    ((rsBadQuotSet d (by omega) q).card : ℝ) ≤
      min (((p : ℝ) + 1) * ((q : ℝ) + 1) / (2 * (q : ℝ) ^ 3) +
            (4 + (q : ℝ) ^ (-(3 : ℤ))) * ((q : ℝ) + 1) * Real.sqrt p)
          (4 * (q : ℝ) ^ (-(1 : ℝ) / 3) * (Nat.card G : ℝ)) := by
  intro G
  have h2 : (2 : ZMod p) ≠ 0 := two_ne_zero_zmod (by omega)
  have _ : (cmCurve.twistCurve (d : ZMod p)).IsElliptic := cmCurve_twist_isElliptic h2 d.ne_zero
  have _ : Finite G := rs_finite_twistPoint d
  let gK := rubinSilverbergCurve.g.map (Int.castRingHom (ZMod p))
  let A := goodTSet gK (d : ZMod p)
  have hq_prime : q.Prime := (mem_primeSetP2_iff.mp hq_mem).1
  have _ : Fact q.Prime := ⟨hq_prime⟩
  let B_q := A.filter fun t ↦
    ¬ ∃ ht : t ∈ A,
      Submodule.span (ZMod q)
        ({ellMulQuotMk G q (rsEvalPt d (by omega) 0 (chosenPoint gK (d : ZMod p) ht)),
          ellMulQuotMk G q (rsEvalPt d (by omega) 1 (chosenPoint gK (d : ZMod p) ht)),
          ellMulQuotMk G q (rsEvalPt d (by omega) 2 (chosenPoint gK (d : ZMod p) ht))} :
          Set (ellMulQuot G q)) = ⊤
  have hsub : rsBadQuotSet d (by omega) q ⊆ B_q := by
    intro t htB2
    obtain ⟨htA_mem, hnot⟩ := Finset.mem_filter.mp htB2
    refine Finset.mem_filter.mpr ⟨htA_mem, fun ⟨htA, hspan⟩ ↦ hnot ⟨htA, ?_⟩⟩
    rw [eq_top_iff]
    rintro y -
    obtain ⟨P, rfl⟩ := ellMulQuotMk_surjective G q y
    have hy_span : ellMulQuotMk G q P ∈ (⊤ : Submodule (ZMod q) (ellMulQuot G q)) := trivial
    rw [← hspan, Submodule.mem_span_triple] at hy_span
    rcases hy_span with ⟨c₀, c₁, c₂, hc⟩
    simp_rw [ellMulQuot_zmod_smul] at hc
    rw [← hc]
    refine AddSubgroup.add_mem _ (AddSubgroup.add_mem _ ?_ ?_) ?_
    · exact AddSubgroup.nsmul_mem _ (AddSubgroup.mem_map.mpr
        ⟨_, AddSubgroup.subset_closure (Or.inl (Or.inl rfl)), rfl⟩) _
    · exact AddSubgroup.nsmul_mem _ (AddSubgroup.mem_map.mpr
        ⟨_, AddSubgroup.subset_closure (Or.inl (Or.inr (Or.inl rfl))), rfl⟩) _
    · exact AddSubgroup.nsmul_mem _ (AddSubgroup.mem_map.mpr
        ⟨_, AddSubgroup.subset_closure (Or.inl (Or.inr (Or.inr rfl))), rfl⟩) _
  have hcard_le : ((rsBadQuotSet d (by omega) q).card : ℝ) ≤ (B_q.card : ℝ) := by
    exact_mod_cast Finset.card_le_card hsub
  have h89 := lemma_8_9 hp7 hp4 d hq2 hq_mem
  exact le_min (hcard_le.trans h89.1) (hcard_le.trans h89.2)

/-- Divisibility of `|E_d(𝔽_p)|` by `4 ∏_{r ∈ P₁} r ∏_{q ∈ P₂} q²` and log bound. -/
private lemma rs_twist_prime_prod_dvd_card
    {p : ℕ} [hp_fact : Fact p.Prime] (hp7 : 7 < p) (hp4 : p % 4 = 1) (d : (ZMod p)ˣ) :
    let h2 : (2 : ZMod p) ≠ 0 := two_ne_zero_zmod (by omega)
    let _ : (cmCurve.twistCurve (d : ZMod p)).IsElliptic := cmCurve_twist_isElliptic h2 d.ne_zero
    let G := (cmCurve.twistCurve (d : ZMod p)).toAffine.Point
    let _ : Finite G := rs_finite_twistPoint d
    let P1odd := (primeSetP1 G).filter fun r ↦ 2 < r
    let P2odd := (primeSetP2 G).filter fun q ↦ 2 < q
    4 * (∏ r ∈ P1odd, r) * (∏ q ∈ P2odd, q ^ 2) ∣ Nat.card G ∧
      4 * (∏ q ∈ P2odd, (q : ℝ) ^ 2) ≤ (Nat.card G : ℝ) ∧
      P1odd.card ≤
        Nat.floor
          (Real.log ((Nat.card G : ℝ) / (4 * ∏ q ∈ P2odd, (q : ℝ) ^ 2)) / Real.log 3) := by
  intro h2 _ G _ P1odd P2odd
  have ⟨_, _, h4_dvd⟩ := cmCurve_twist_hasse_and_not_dvd_p d hp7 hp4
  have hGpos : 0 < Nat.card G := Nat.card_pos
  have hP2_props : ∀ q ∈ P2odd, q.Prime ∧ 2 < q := fun q hq ↦
    ⟨(mem_primeSetP2_iff.mp (Finset.mem_filter.mp hq).1).1, (Finset.mem_filter.mp hq).2⟩
  have hP1_props : ∀ r ∈ P1odd, r.Prime ∧ 2 < r := fun r hr ↦
    ⟨(mem_primeSetP1_iff.mp (Finset.mem_filter.mp hr).1).1, (Finset.mem_filter.mp hr).2⟩
  have hdisj_P12 : Disjoint P1odd P2odd := Finset.disjoint_left.mpr fun ℓ h1 h2' ↦ by
    have hdim1 := (mem_primeSetP1_iff.mp (Finset.mem_filter.mp h1).1).2.2
    have hdim2 := (mem_primeSetP2_iff.mp (Finset.mem_filter.mp h2').1).2.2
    omega
  have hP2_dvd_nat : ∀ q ∈ P2odd, q ^ 2 ∣ Nat.card G := fun q hq ↦ by
    obtain ⟨hq_prime, hq_dvd, hq_dim⟩ := mem_primeSetP2_iff.mp (Finset.mem_filter.mp hq).1
    obtain ⟨n₁, n₂, hn₁, hdvd₁₂, ⟨e⟩⟩ :=
      elliptic_zmod_structure (by omega : 3 ≤ p) (cmCurve.twistCurve (d : ZMod p))
    have hq_n1 : q ∣ n₁ := by
      by_contra hndvd
      have h1 := (ellMulQuot_finrank_of_structure hn₁ hdvd₁₂ e hq_prime hq_dvd).1 hndvd
      rw [hq_dim] at h1
      omega
    have hG_card : Nat.card G = n₁ * n₂ := by
      rw [Nat.card_congr e.toEquiv, Nat.card_prod, Nat.card_zmod, Nat.card_zmod]
    rw [hG_card, sq]
    exact mul_dvd_mul hq_n1 (dvd_trans hq_n1 hdvd₁₂)
  have hP1_dvd_nat : ∀ r ∈ P1odd, r ∣ Nat.card G := fun r hr ↦
    (mem_primeSetP1_iff.mp (Finset.mem_filter.mp hr).1).2.1
  have hprod_dvd : 4 * (∏ r ∈ P1odd, r) * (∏ q ∈ P2odd, q ^ 2) ∣ Nat.card G := by
    have finset_nat_prod_dvd : ∀ (s : Finset ℕ) (f : ℕ → ℕ),
        (∀ x ∈ s, ∀ y ∈ s, x ≠ y → Nat.Coprime (f x) (f y)) →
        (∀ x ∈ s, f x ∣ Nat.card G) → (∏ x ∈ s, f x) ∣ Nat.card G := by
      intro s
      induction s using Finset.induction_on with
      | empty =>
        intro _ _ _
        simp
      | @insert a s ha ih =>
        intro f hcop hdvd
        rw [Finset.prod_insert ha]
        refine (Nat.Coprime.prod_right fun x hx ↦ hcop a (Finset.mem_insert_self a s) x
          (Finset.mem_insert_of_mem hx) (fun h0 ↦ ha (h0 ▸ hx))).mul_dvd_of_dvd_of_dvd ?_ ?_
        · exact hdvd a (Finset.mem_insert_self a s)
        · refine ih f (fun x hx y hy ↦ ?_) (fun x hx ↦ ?_)
          · exact hcop x (Finset.mem_insert_of_mem hx) y (Finset.mem_insert_of_mem hy)
          · exact hdvd x (Finset.mem_insert_of_mem hx)
    have hprod2_dvd : (∏ q ∈ P2odd, q ^ 2) ∣ Nat.card G := by
      refine finset_nat_prod_dvd P2odd (· ^ 2) (fun q₁ hq₁ q₂ hq₂ hne ↦ ?_) hP2_dvd_nat
      have hp1 := (hP2_props q₁ hq₁).1
      have hp2 := (hP2_props q₂ hq₂).1
      have hcop := hp1.coprime_iff_not_dvd.mpr fun hdvd ↦
        hne ((hp2.dvd_iff_eq hp1.ne_one).mp hdvd).symm
      exact hcop.pow 2 2
    have hprod1_dvd : (∏ r ∈ P1odd, r) ∣ Nat.card G := by
      refine finset_nat_prod_dvd P1odd id (fun r₁ hr₁ r₂ hr₂ hne ↦ ?_) hP1_dvd_nat
      have hp1 := (hP1_props r₁ hr₁).1
      have hp2 := (hP1_props r₂ hr₂).1
      exact hp1.coprime_iff_not_dvd.mpr fun hdvd ↦
        hne ((hp2.dvd_iff_eq hp1.ne_one).mp hdvd).symm
    have hcop4_prime : ∀ {ℓ : ℕ}, ℓ.Prime → 2 < ℓ → Nat.Coprime 4 ℓ :=
      fun {ℓ} hℓp hℓ2 ↦ by
      have hnot_dvd : ¬ ℓ ∣ 2 := by
        intro hdvd
        have := Nat.le_of_dvd (by norm_num : 0 < 2) hdvd
        omega
      exact (hℓp.coprime_iff_not_dvd.mpr hnot_dvd).symm.pow_left 2
    have hcop41 : Nat.Coprime 4 (∏ r ∈ P1odd, r) :=
      Nat.Coprime.prod_right fun r hr ↦ hcop4_prime (hP1_props r hr).1 (hP1_props r hr).2
    have hcop42 : Nat.Coprime 4 (∏ q ∈ P2odd, q ^ 2) :=
      Nat.Coprime.prod_right fun q hq ↦
        (hcop4_prime (hP2_props q hq).1 (hP2_props q hq).2).pow_right 2
    have hcop12 : Nat.Coprime (∏ r ∈ P1odd, r) (∏ q ∈ P2odd, q ^ 2) :=
      Nat.Coprime.prod_left fun r hr ↦ Nat.Coprime.prod_right fun q hq ↦ by
        have hrp := (hP1_props r hr).1
        have hqp := (hP2_props q hq).1
        have hne : r ≠ q := fun heq ↦ Finset.disjoint_left.mp hdisj_P12 hr (heq ▸ hq)
        have hcop := hrp.coprime_iff_not_dvd.mpr fun hdvd ↦
          hne ((hqp.dvd_iff_eq hrp.ne_one).mp hdvd).symm
        exact hcop.pow_right 2
    exact (hcop42.mul_left hcop12).mul_dvd_of_dvd_of_dvd
      (hcop41.mul_dvd_of_dvd_of_dvd h4_dvd hprod1_dvd) hprod2_dvd
  have hP2dvd_r : 4 * (∏ q ∈ P2odd, (q : ℝ) ^ 2) ≤ (Nat.card G : ℝ) := by
    have hle : ((4 * ∏ q ∈ P2odd, q ^ 2 : ℕ) : ℝ) ≤ (Nat.card G : ℝ) := by
      exact_mod_cast Nat.le_of_dvd hGpos (dvd_trans (⟨∏ r ∈ P1odd, r, by ring⟩) hprod_dvd)
    push_cast at hle
    exact hle
  have hk_le : P1odd.card ≤
      Nat.floor
        (Real.log ((Nat.card G : ℝ) / (4 * ∏ q ∈ P2odd, (q : ℝ) ^ 2)) / Real.log 3) := by
    have hprod1_ge : 3 ^ P1odd.card ≤ ∏ r ∈ P1odd, r := by
      calc 3 ^ P1odd.card = ∏ _r ∈ P1odd, 3 := (Finset.prod_const _).symm
        _ ≤ ∏ r ∈ P1odd, r := by
            refine Finset.prod_le_prod fun r hr ↦ ?_
            have := (hP1_props r hr).2
            omega
    have hden_pos : (0 : ℝ) < 4 * ∏ q ∈ P2odd, (q : ℝ) ^ 2 :=
      mul_pos (by norm_num) (Finset.prod_pos fun q hq ↦ by
        have : (0 : ℝ) < q := by exact_mod_cast (hP2_props q hq).1.pos
        positivity)
    have hpow_le :
        (3 : ℝ) ^ P1odd.card ≤ (Nat.card G : ℝ) / (4 * ∏ q ∈ P2odd, (q : ℝ) ^ 2) := by
      rw [le_div_iff₀ hden_pos]
      have hle_r : (∏ r ∈ P1odd, (r : ℝ)) * (4 * ∏ q ∈ P2odd, (q : ℝ) ^ 2) ≤
          (Nat.card G : ℝ) := by
        have h' : (((∏ r ∈ P1odd, r) * (4 * ∏ q ∈ P2odd, q ^ 2) : ℕ) : ℝ) ≤
            (Nat.card G : ℝ) := by
          exact_mod_cast (by linarith [Nat.le_of_dvd hGpos hprod_dvd] :
            (∏ r ∈ P1odd, r) * (4 * ∏ q ∈ P2odd, q ^ 2) ≤ Nat.card G)
        push_cast at h'
        exact h'
      have h3r : (3 : ℝ) ^ P1odd.card ≤ ∏ r ∈ P1odd, (r : ℝ) := by
        have h' : ((3 ^ P1odd.card : ℕ) : ℝ) ≤ ((∏ r ∈ P1odd, r : ℕ) : ℝ) := by
          exact_mod_cast hprod1_ge
        push_cast at h'
        exact h'
      nlinarith
    apply Nat.le_floor
    rw [le_div_iff₀ (Real.log_pos (by norm_num : (1 : ℝ) < 3)),
      ← Real.log_pow 3 P1odd.card]
    exact Real.log_le_log (by positivity) hpow_le
  exact ⟨hprod_dvd, hP2dvd_r, hk_le⟩

/-- Combined upper bound on the bad-set cardinalities summed over `P1odd` and `P2odd`. -/
private lemma rs_bad_prime_sums_le
    {p Gcard : ℕ} {P1odd P2odd : Finset ℕ} {B1 B2 : ℕ → Finset (ZMod p)}
    (hP1_props : ∀ r ∈ P1odd, r.Prime ∧ 2 < r)
    (hP2_props : ∀ q ∈ P2odd, q.Prime ∧ 2 < q)
    (hdisj_P12 : Disjoint P1odd P2odd)
    (hk_le : P1odd.card ≤
      Nat.floor
        (Real.log ((Gcard : ℝ) / (4 * ∏ q ∈ P2odd, (q : ℝ) ^ 2)) / Real.log 3))
    (hB1_le : ∀ r ∈ P1odd,
      ((B1 r).card : ℝ) ≤
        ((p : ℝ) + 1) / (2 * (r : ℝ) ^ 3) + (4 + (r : ℝ) ^ (-(3 : ℤ))) * Real.sqrt p)
    (hB2_le : ∀ q ∈ P2odd,
      ((B2 q).card : ℝ) ≤
        min (((p : ℝ) + 1) * ((q : ℝ) + 1) / (2 * (q : ℝ) ^ 3) +
              (4 + (q : ℝ) ^ (-(3 : ℤ))) * ((q : ℝ) + 1) * Real.sqrt p)
            (4 * (q : ℝ) ^ (-(1 : ℝ) / 3) * (Gcard : ℝ))) :
    (∑ r ∈ P1odd, ((B1 r).card : ℝ)) + (∑ q ∈ P2odd, ((B2 q).card : ℝ)) ≤
      (13 / 100 : ℝ) * ((p : ℝ) + 1) +
        (81 / 20 : ℝ) *
          (Nat.floor
            (Real.log ((Gcard : ℝ) / (4 * ∏ q ∈ P2odd, (q : ℝ) ^ 2)) / Real.log 3) : ℝ) *
          Real.sqrt p +
        ∑ q ∈ P2odd,
          min ((81 / 20 : ℝ) * ((q : ℝ) + 1) * Real.sqrt p)
            (4 * (q : ℝ) ^ (-(1 : ℝ) / 3) * (Gcard : ℝ)) := by
  have hprime_sum_lt :
      (∑ r ∈ P1odd, ((p : ℝ) + 1) / (2 * (r : ℝ) ^ 3)) +
        (∑ q ∈ P2odd, ((p : ℝ) + 1) * ((q : ℝ) + 1) / (2 * (q : ℝ) ^ 3)) <
      (13 / 100 : ℝ) * ((p : ℝ) + 1) := by
    have h1 : ∑ r ∈ P1odd, ((p : ℝ) + 1) / (2 * (r : ℝ) ^ 3) ≤
        ((p : ℝ) + 1) / 2 * ∑ r ∈ P1odd, ((r : ℝ) + 1) / (r : ℝ) ^ 3 := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun r hr ↦ ?_
      have hr_pos : (0 : ℝ) < r := by exact_mod_cast (hP1_props r hr).1.pos
      calc ((p : ℝ) + 1) / (2 * (r : ℝ) ^ 3)
          = ((p : ℝ) + 1) / 2 * (1 / (r : ℝ) ^ 3) := by ring
        _ ≤ ((p : ℝ) + 1) / 2 * (((r : ℝ) + 1) / (r : ℝ) ^ 3) := by
            gcongr
            linarith
    have h2' : ∑ q ∈ P2odd, ((p : ℝ) + 1) * ((q : ℝ) + 1) / (2 * (q : ℝ) ^ 3) =
        ((p : ℝ) + 1) / 2 * ∑ q ∈ P2odd, ((q : ℝ) + 1) / (q : ℝ) ^ 3 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun q _ ↦ by ring
    have hunion_lt : (∑ r ∈ P1odd, ((r : ℝ) + 1) / (r : ℝ) ^ 3) +
        (∑ q ∈ P2odd, ((q : ℝ) + 1) / (q : ℝ) ^ 3) < 13 / 50 := by
      rw [← Finset.sum_union hdisj_P12]
      exact sum_odd_primes_add_one_div_cube_lt fun ℓ hℓ ↦
        (Finset.mem_union.mp hℓ).elim (hP1_props ℓ) (hP2_props ℓ)
    nlinarith [show (0 : ℝ) < ((p : ℝ) + 1) / 2 by positivity]
  have inv_cube_le : ∀ {x : ℝ}, 3 ≤ x → 4 + x ^ (-(3 : ℤ)) ≤ 81 / 20 :=
    fun {x} hx ↦ by
    rw [show x ^ (-(3 : ℤ)) = (x ^ 3)⁻¹ by simp [zpow_neg]]
    have h27 : (27 : ℝ) ≤ x ^ 3 :=
      (by norm_num : (27 : ℝ) = 3 ^ 3) ▸ pow_le_pow_left₀ (by norm_num) hx 3
    linarith [inv_anti₀ (by norm_num) h27]
  have hP1_err : ∑ r ∈ P1odd, (4 + (r : ℝ) ^ (-(3 : ℤ))) * Real.sqrt p ≤
      (81 / 20 : ℝ) * (P1odd.card : ℝ) * Real.sqrt p := by
    calc ∑ r ∈ P1odd, (4 + (r : ℝ) ^ (-(3 : ℤ))) * Real.sqrt p
        ≤ ∑ _r ∈ P1odd, (81 / 20 : ℝ) * Real.sqrt p :=
          Finset.sum_le_sum fun r hr ↦ mul_le_mul_of_nonneg_right
            (inv_cube_le (by exact_mod_cast (hP1_props r hr).2)) (Real.sqrt_nonneg _)
      _ = (81 / 20 : ℝ) * (P1odd.card : ℝ) * Real.sqrt p := by
          rw [Finset.sum_const, nsmul_eq_mul]
          ring
  have hP2_err : ∑ q ∈ P2odd, ((B2 q).card : ℝ) ≤
      (∑ q ∈ P2odd, ((p : ℝ) + 1) * ((q : ℝ) + 1) / (2 * (q : ℝ) ^ 3)) +
        ∑ q ∈ P2odd, min ((81 / 20 : ℝ) * ((q : ℝ) + 1) * Real.sqrt p)
          (4 * (q : ℝ) ^ (-(1 : ℝ) / 3) * (Gcard : ℝ)) := by
    calc ∑ q ∈ P2odd, ((B2 q).card : ℝ)
        ≤ ∑ q ∈ P2odd, (((p : ℝ) + 1) * ((q : ℝ) + 1) / (2 * (q : ℝ) ^ 3) +
            min ((81 / 20 : ℝ) * ((q : ℝ) + 1) * Real.sqrt p)
              (4 * (q : ℝ) ^ (-(1 : ℝ) / 3) * (Gcard : ℝ))) := by
          refine Finset.sum_le_sum fun q hq ↦ ?_
          rcases le_min_iff.mp (hB2_le q hq) with ⟨hb1, hb2⟩
          have hq3_nat : 3 ≤ q := by
            have := (hP2_props q hq).2
            omega
          have hq3 : (3 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq3_nat
          have hcoef := inv_cube_le hq3
          have hnn : 0 ≤ ((q : ℝ) + 1) * Real.sqrt p :=
            mul_nonneg (by positivity) (Real.sqrt_nonneg p)
          have hsqrt_le : (4 + (q : ℝ) ^ (-(3 : ℤ))) * ((q : ℝ) + 1) * Real.sqrt p ≤
              (81 / 20 : ℝ) * ((q : ℝ) + 1) * Real.sqrt p := by
            calc (4 + (q : ℝ) ^ (-(3 : ℤ))) * ((q : ℝ) + 1) * Real.sqrt p
                = (4 + (q : ℝ) ^ (-(3 : ℤ))) * (((q : ℝ) + 1) * Real.sqrt p) := by ring
              _ ≤ (81 / 20 : ℝ) * (((q : ℝ) + 1) * Real.sqrt p) :=
                  mul_le_mul_of_nonneg_right hcoef hnn
              _ = _ := by ring
          have hm1 : ((B2 q).card : ℝ) ≤
              ((p : ℝ) + 1) * ((q : ℝ) + 1) / (2 * (q : ℝ) ^ 3) +
                (81 / 20 : ℝ) * ((q : ℝ) + 1) * Real.sqrt p := by linarith
          have hm2 : ((B2 q).card : ℝ) ≤
              ((p : ℝ) + 1) * ((q : ℝ) + 1) / (2 * (q : ℝ) ^ 3) +
                4 * (q : ℝ) ^ (-(1 : ℝ) / 3) * (Gcard : ℝ) := by
            have hq_nonneg : 0 ≤ ((p : ℝ) + 1) * ((q : ℝ) + 1) / (2 * (q : ℝ) ^ 3) := by
              positivity
            linarith [hq_nonneg]
          rw [add_min]
          exact le_min hm1 hm2
      _ = _ := Finset.sum_add_distrib
  have hP1_sum_le : ∑ r ∈ P1odd, ((B1 r).card : ℝ) ≤
      (∑ r ∈ P1odd, ((p : ℝ) + 1) / (2 * (r : ℝ) ^ 3)) +
        (81 / 20 : ℝ) * (P1odd.card : ℝ) * Real.sqrt p :=
    ((Finset.sum_le_sum hB1_le).trans_eq Finset.sum_add_distrib).trans
      (add_le_add le_rfl hP1_err)
  have hk_real : (P1odd.card : ℝ) ≤
      (Nat.floor
        (Real.log ((Gcard : ℝ) / (4 * ∏ q ∈ P2odd, (q : ℝ) ^ 2)) / Real.log 3) : ℝ) := by
    exact_mod_cast hk_le
  have hk_mul : (81 / 20 : ℝ) * (P1odd.card : ℝ) * Real.sqrt p ≤
      (81 / 20 : ℝ) *
        (Nat.floor
          (Real.log ((Gcard : ℝ) / (4 * ∏ q ∈ P2odd, (q : ℝ) ^ 2)) / Real.log 3) : ℝ) *
        Real.sqrt p := by
    have hnn : 0 ≤ (81 / 20 : ℝ) * Real.sqrt p := by positivity
    calc (81 / 20 : ℝ) * (P1odd.card : ℝ) * Real.sqrt p
        = (P1odd.card : ℝ) * ((81 / 20 : ℝ) * Real.sqrt p) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hk_real hnn
      _ = _ := by ring
  linarith

/-- **Proposition 8.10** (ZERO external typeclasses):
For every prime `p ≥ 10^10` with `p % 4 = 1` and every `d : (ZMod p)ˣ`, there exists `(t, w)`
with `t(t⁴ - 1) ≠ 0`, `w ≠ 0`, and `d w² = g(t)` such that `{rsPoint₁, rsPoint₂, rsPoint₃} ∪ G[2]`
generates all of `E_d(𝔽_p)`. -/
theorem prop_8_10
    {p : ℕ} [hp_fact : Fact p.Prime] (hp10 : 10 ^ 10 ≤ p) (hp4 : p % 4 = 1) (d : (ZMod p)ˣ) :
    ∃ (t w : ZMod p) (ht : t * (t ^ 4 - 1) ≠ 0), w ≠ 0 ∧
      ∃ (hw : (d : ZMod p) * w ^ 2 = (rubinSilverbergG.map (Int.castRingHom (ZMod p))).eval t),
        let h2 : (2 : ZMod p) ≠ 0 := two_ne_zero_zmod (by omega)
        let h3 : (3 : ZMod p) ≠ 0 := zmod_three_ne_zero (by omega)
        let _ : (cmCurve.toWeierstrassCurve (ZMod p)).IsElliptic := cmCurve_isElliptic h2
        let _ : (cmCurve.twistCurve (d : ZMod p)).IsElliptic := cmCurve_twist_isElliptic h2 d.ne_zero
        let G := (cmCurve.twistCurve (d : ZMod p)).toAffine.Point
        AddSubgroup.closure
          ({ rsPoint₁ (d : ZMod p) h2 h3 ht hw,
             rsPoint₂ (d : ZMod p) h2 h3 ht hw,
             rsPoint₃ (d : ZMod p) h2 h3 ht hw } ∪ {P : G | (2 : ℕ) • P = 0}) = ⊤ := by
  have hp7 : 7 < p := by omega
  have h2 : (2 : ZMod p) ≠ 0 := two_ne_zero_zmod (by omega)
  have h3 : (3 : ZMod p) ≠ 0 := zmod_three_ne_zero (by omega)
  have _ : (cmCurve.toWeierstrassCurve (ZMod p)).IsElliptic := cmCurve_isElliptic h2
  have _ : (cmCurve.twistCurve (d : ZMod p)).IsElliptic := cmCurve_twist_isElliptic h2 d.ne_zero
  let G := (cmCurve.twistCurve (d : ZMod p)).toAffine.Point
  have _ : Finite G := rs_finite_twistPoint d
  let gK := rubinSilverbergCurve.g.map (Int.castRingHom (ZMod p))
  let A := goodTSet gK (d : ZMod p)
  let A' := A.filter fun t ↦ t * (t ^ 4 - 1) ≠ 0
  have hA'_lb : ((p : ℝ) + 1) / 2 - 5 * Real.sqrt p - 12 ≤ (A'.card : ℝ) :=
    rs_goodTSet_filter_card_ge hp7 d
  let P1odd := (primeSetP1 G).filter fun r ↦ 2 < r
  let P2odd := (primeSetP2 G).filter fun q ↦ 2 < q
  let B₂ : Finset (ZMod p) := A' ∩ rsBadQuotSet d (by omega) 2
  let B1 (r : ℕ) : Finset (ZMod p) := rsBadQuotSet d (by omega) r
  let B2 (q : ℕ) : Finset (ZMod p) := rsBadQuotSet d (by omega) q
  have hB₂_le : (B₂.card : ℝ) ≤ ((p : ℝ) + 1) / 8 + (17 / 4 : ℝ) * Real.sqrt p :=
    rs_badQuotSet_two_card_le hp7 hp4 d
  have hB1_le : ∀ r ∈ P1odd,
      ((B1 r).card : ℝ) ≤
        ((p : ℝ) + 1) / (2 * (r : ℝ) ^ 3) + (4 + (r : ℝ) ^ (-(3 : ℤ))) * Real.sqrt p :=
    fun r hr ↦
      rs_prop_8_10_p1_bad_card_le d hp7 hp4
        (Finset.mem_filter.mp hr).2 (Finset.mem_filter.mp hr).1
  have hB2_le : ∀ q ∈ P2odd,
      ((B2 q).card : ℝ) ≤
        min (((p : ℝ) + 1) * ((q : ℝ) + 1) / (2 * (q : ℝ) ^ 3) +
              (4 + (q : ℝ) ^ (-(3 : ℤ))) * ((q : ℝ) + 1) * Real.sqrt p)
            (4 * (q : ℝ) ^ (-(1 : ℝ) / 3) * (Nat.card G : ℝ)) :=
    fun q hq ↦
      rs_badQuotSet_p2_card_le hp7 hp4 d
        (Finset.mem_filter.mp hq).2 (Finset.mem_filter.mp hq).1
  obtain ⟨_, hP2dvd_r, hk_le⟩ := rs_twist_prime_prod_dvd_card hp7 hp4 d
  have ⟨hGle, _, _⟩ := cmCurve_twist_hasse_and_not_dvd_p d hp7 hp4
  have hGpos : 0 < Nat.card G := Nat.card_pos
  have hP2_props : ∀ q ∈ P2odd, q.Prime ∧ 2 < q := fun q hq ↦
    ⟨(mem_primeSetP2_iff.mp (Finset.mem_filter.mp hq).1).1, (Finset.mem_filter.mp hq).2⟩
  have hP1_props : ∀ r ∈ P1odd, r.Prime ∧ 2 < r := fun r hr ↦
    ⟨(mem_primeSetP1_iff.mp (Finset.mem_filter.mp hr).1).1, (Finset.mem_filter.mp hr).2⟩
  have hdisj_P12 : Disjoint P1odd P2odd := Finset.disjoint_left.mpr fun ℓ h1 h2' ↦ by
    have hdim1 := (mem_primeSetP1_iff.mp (Finset.mem_filter.mp h1).1).2.2
    have hdim2 := (mem_primeSetP2_iff.mp (Finset.mem_filter.mp h2').1).2.2
    omega
  have hstrong := prop_8_10_count_pos_strong hp10 hGpos hGle hP2_props hP2dvd_r
  let Bad := B₂ ∪ P1odd.biUnion B1 ∪ P2odd.biUnion B2
  have hBad_card_r : (Bad.card : ℝ) ≤
      (B₂.card : ℝ) + (∑ r ∈ P1odd, ((B1 r).card : ℝ)) +
        (∑ q ∈ P2odd, ((B2 q).card : ℝ)) := by
    have h1 : Bad.card ≤ B₂.card + (P1odd.biUnion B1).card + (P2odd.biUnion B2).card :=
      (Finset.card_union_le _ _).trans (Nat.add_le_add_right (Finset.card_union_le _ _) _)
    exact_mod_cast h1.trans (Nat.add_le_add (Nat.add_le_add_left Finset.card_biUnion_le _)
      Finset.card_biUnion_le)
  have hsums_le := rs_bad_prime_sums_le hP1_props hP2_props hdisj_P12 hk_le hB1_le hB2_le
  have hdiff_pos : (1 : ℝ) ≤ (A'.card : ℝ) - (Bad.card : ℝ) := by linarith
  have hsdiff_pos : 0 < (A' \ Bad).card := by
    by_contra h0
    have hsub : A' ⊆ Bad :=
      Finset.sdiff_eq_empty_iff_subset.mp (Finset.card_eq_zero.mp (by omega))
    have hsub_r : (A'.card : ℝ) ≤ (Bad.card : ℝ) := by
      exact_mod_cast Finset.card_le_card hsub
    linarith
  obtain ⟨t, ht_sdiff⟩ := Finset.card_pos.mp hsdiff_pos
  obtain ⟨htA', htNotBad⟩ := Finset.mem_sdiff.mp ht_sdiff
  obtain ⟨htA, ht4⟩ := Finset.mem_filter.mp htA'
  let w := chosenW gK (d : ZMod p) htA
  have hw0 : w ≠ 0 := chosenW_ne_zero gK (d : ZMod p) htA
  have hweq : (d : ZMod p) * w ^ 2 = (rubinSilverbergG.map (Int.castRingHom (ZMod p))).eval t :=
    chosenW_eq gK (d : ZMod p) htA
  refine ⟨t, w, ht4, hw0, hweq, ?_⟩
  rw [addSubgroup_eq_top_iff_quot_eq_top]
  intro ℓ hℓ_prime hℓ_dvd
  have heval := rs_evalPointZMod_eq_rsPoint d (by omega : 3 < p) ht4 hweq
  have hcpt : chosenPoint gK (d : ZMod p) htA = ⟨t, w, hweq⟩ := rfl
  have hc_eq : ({rsEvalPt d (by omega) 0 (chosenPoint gK (d : ZMod p) htA),
      rsEvalPt d (by omega) 1 (chosenPoint gK (d : ZMod p) htA),
      rsEvalPt d (by omega) 2 (chosenPoint gK (d : ZMod p) htA)} : Set G) =
      {rsPoint₁ (d : ZMod p) h2 h3 ht4 hweq,
       rsPoint₂ (d : ZMod p) h2 h3 ht4 hweq,
       rsPoint₃ (d : ZMod p) h2 h3 ht4 hweq} := by
    rw [hcpt, heval.1, heval.2.1, heval.2.2]
  by_cases hℓ2 : ℓ = 2
  · subst hℓ2
    by_contra hnot
    refine htNotBad <| Finset.mem_union_left _ <| Finset.mem_union_left _ <|
      Finset.mem_inter.mpr ⟨htA', Finset.mem_filter.mpr ⟨htA, ?_⟩⟩
    intro ⟨_, htop⟩
    apply hnot
    dsimp only [rsGenSubgroup] at htop
    rwa [← hc_eq]
  · have hℓ_gt2 : 2 < ℓ := lt_of_le_of_ne hℓ_prime.two_le (Ne.symm hℓ2)
    have _ : Fact ℓ.Prime := ⟨hℓ_prime⟩
    obtain ⟨n₁, n₂, hn₁, hdvd₁₂, ⟨e⟩⟩ :=
      elliptic_zmod_structure (by omega : 3 ≤ p) (cmCurve.twistCurve (d : ZMod p))
    have hdim_range : 0 < Module.finrank (ZMod ℓ) (ellMulQuot G ℓ) ∧
        Module.finrank (ZMod ℓ) (ellMulQuot G ℓ) ≤ 2 := by
      by_cases hdiv1 : ℓ ∣ n₁
      · rw [(ellMulQuot_finrank_of_structure hn₁ hdvd₁₂ e hℓ_prime hℓ_dvd).2 hdiv1]
        exact ⟨by omega, le_rfl⟩
      · rw [(ellMulQuot_finrank_of_structure hn₁ hdvd₁₂ e hℓ_prime hℓ_dvd).1 hdiv1]
        exact ⟨by omega, by omega⟩
    have ⟨hdim_pos, hdim_le⟩ := hdim_range
    interval_cases hdim : Module.finrank (ZMod ℓ) (ellMulQuot G ℓ)
    · by_contra hnot
      refine htNotBad <| Finset.mem_union_left _ <| Finset.mem_union_right _ <|
        Finset.mem_biUnion.mpr ⟨ℓ, ?_, ?_⟩
      · exact Finset.mem_filter.mpr
          ⟨mem_primeSetP1_iff.mpr ⟨hℓ_prime, hℓ_dvd, hdim⟩, hℓ_gt2⟩
      · refine Finset.mem_filter.mpr ⟨htA, fun ⟨_, htop⟩ ↦ hnot ?_⟩
        dsimp only [rsGenSubgroup] at htop
        rwa [← hc_eq]
    · by_contra hnot
      refine htNotBad <| Finset.mem_union_right _ <| Finset.mem_biUnion.mpr ⟨ℓ, ?_, ?_⟩
      · exact Finset.mem_filter.mpr
          ⟨mem_primeSetP2_iff.mpr ⟨hℓ_prime, hℓ_dvd, hdim⟩, hℓ_gt2⟩
      · refine Finset.mem_filter.mpr ⟨htA, fun ⟨_, htop⟩ ↦ hnot ?_⟩
        dsimp only [rsGenSubgroup] at htop
        rwa [← hc_eq]

section Theorem14Helpers

section Theorem14PadicHelpers

variable {p : ℕ} [hp_fact : Fact p.Prime]

private lemma point_baseChange_rat_padic_some
    {W : WeierstrassCurve.Affine ℚ} {x y : ℚ} (hn : W.Nonsingular x y)
    {x' y' : ℚ_[p]} (hx : (x : ℚ_[p]) = x') (hy : (y : ℚ_[p]) = y')
    (hn' : (W ⁄ ℚ_[p]).Nonsingular x' y') :
    Point.baseChange (W' := W) ℚ ℚ_[p] (.some x y hn) = .some x' y' hn' := by
  rw [Point.baseChange, Point.map_some (W' := W) (Algebra.ofId ℚ ℚ_[p]) hn]
  have hx' : (Algebra.ofId ℚ ℚ_[p]) x = x' := (map_ratCast (algebraMap ℚ ℚ_[p]) x).trans hx
  have hy' : (Algebra.ofId ℚ ℚ_[p]) y = y' := (map_ratCast (algebraMap ℚ ℚ_[p]) y).trans hy
  simp only [hx', hy']

private lemma padic_isSquare_of_toZMod (hp2 : p ≠ 2)
    {d : ℚ_[p]} (hd : d ≠ 0) (hdv : d.valuation = 0)
    {D : ℤ} (hDp : ¬ (p : ℤ) ∣ D) (hsq : IsSquare (padicUnitMod d hd hdv / (D : ZMod p))) :
    IsSquare (d / (D : ℚ_[p])) := by
  let d₁ : ℤ_[p] := (D : ℤ_[p])
  have hd₁ : d₁.toZMod ≠ 0 := by
    rw [show d₁.toZMod = (D : ZMod p) by simp [d₁]]
    exact mt (ZMod.intCast_zmod_eq_zero_iff_dvd D p).mp hDp
  have hD_ne0 : (D : ℚ_[p]) ≠ 0 := padicInt_coe_ne_zero_of_toZMod_ne_zero hd₁
  rcases hsq with ⟨w₀, hw₀⟩
  have hw₀_ne : w₀ ≠ 0 := fun h0 ↦
    div_ne_zero (padicUnitMod_ne_zero d hd hdv) (by simpa [d₁] using hd₁) (by rw [h0, mul_zero] at hw₀; exact hw₀)
  let g_val : ℤ_[p] := padicUnitLift d hd hdv
  have hg_zmod : g_val.toZMod = d₁.toZMod * w₀ ^ 2 := by
    rw [show d₁.toZMod = (D : ZMod p) by simp [d₁]]
    change padicUnitMod d hd hdv = (D : ZMod p) * w₀ ^ 2
    rw [sq, ← hw₀, mul_div_cancel₀ _ (by simpa [d₁] using hd₁)]
  obtain ⟨w, ⟨_, hw_eq⟩, _⟩ := padicInt_hensel_sq_mul_unique hp2 d₁ hd₁ w₀ hw₀_ne g_val hg_zmod
  refine ⟨(w : ℚ_[p]), ?_⟩
  have hw_qp : (D : ℚ_[p]) * (w : ℚ_[p]) ^ 2 = d := by
    simpa [d₁, g_val, padicUnitLift] using congrArg (fun x : ℤ_[p] ↦ (x : ℚ_[p])) hw_eq
  rw [← hw_qp]; field_simp [hD_ne0]

private lemma cmCurve_twist_twoTorsion_mem_rat_image
    {d : ℚ_[p]} (hd : d ≠ 0) (D : ℚ) (hD : D ≠ 0) (u : ℚ_[p]) (hu : u ≠ 0)
    (hd_eq : d = u ^ 2 * (D : ℚ_[p]))
    (T : (cmCurve.twistCurve d).toAffine.Point) (h2T : (2 : ℕ) • T = 0) :
    let _ : (cmCurve.twistCurve d).IsElliptic := cmCurve.isElliptic_twist_of_charZero hd
    let _ : (cmCurve.twistCurve D).IsElliptic := cmCurve.isElliptic_twist_of_charZero hD
    T ∈ AddSubgroup.map
      ((twistPointContinuousAddEquiv cmCurve (by exact_mod_cast hD) hd_eq hu).toAddMonoidHom.comp
        ((pointContinuousAddEquivOfEq (twistCurve_baseChange_field_eq cmCurve ℚ ℚ_[p] D)).toAddMonoidHom.comp
          (Point.baseChange ℚ ℚ_[p]))) ⊤ := by
  have _ : (cmCurve.twistCurve d).IsElliptic := cmCurve.isElliptic_twist_of_charZero hd
  have _ : (cmCurve.twistCurve D).IsElliptic := cmCurve.isElliptic_twist_of_charZero hD
  have hD_p : (D : ℚ_[p]) ≠ 0 := by exact_mod_cast hD
  have _ : (cmCurve.twistCurve (D : ℚ_[p])).IsElliptic := cmCurve.isElliptic_twist_of_charZero hD_p
  have _ : ((cmCurve.twistCurve D) ⁄ ℚ_[p]).IsElliptic :=
    (twistCurve_baseChange_field_eq cmCurve ℚ ℚ_[p] D) ▸ ‹(cmCurve.twistCurve (D : ℚ_[p])).IsElliptic›
  let φ_eq := pointContinuousAddEquivOfEq (twistCurve_baseChange_field_eq cmCurve ℚ ℚ_[p] D)
  let φ_tw := twistPointContinuousAddEquiv cmCurve hD_p hd_eq hu
  let φHom := φ_tw.toAddMonoidHom.comp (φ_eq.toAddMonoidHom.comp
    (Point.baseChange ℚ ℚ_[p] (W' := (cmCurve.twistCurve D).toAffine)))
  have h2_q : (2 : ℚ) ≠ 0 := by norm_num
  have h2_qp : (2 : ℚ_[p]) ≠ 0 := by norm_num
  let Rpts : Fin 4 → (cmCurve.twistCurve D).toAffine.Point :=
    ![0, .some 0 0 (cmCurve_twist_nonsingular_T₀ h2_q hD),
      .some D 0 (cmCurve_twist_nonsingular_T₁ h2_q hD),
      .some (-D) 0 (cmCurve_twist_nonsingular_T₂ h2_q hD)]
  let f : Fin 4 → (cmCurve.twistCurve d).toAffine.Point := fun i ↦ φHom (Rpts i)
  have hf_2 : ∀ i : Fin 4, (2 : ℕ) • f i = 0 := fun i ↦ by
    let x : ((cmCurve.twistCurve D).toAffine ⁄ ℚ).Point := Rpts i
    change (2 : ℕ) • φHom x = 0
    rw [← map_nsmul]
    have hx2 : (2 : ℕ) • x = 0 := by
      fin_cases i
      · exact nsmul_zero 2
      all_goals
        rw [two_nsmul]
        exact Point.add_self_of_Y_eq (by
          simp [WeierstrassCurve.Affine.negY, cmCurve, EllipticModelℤ.twistCurve])
    rw [hx2, map_zero]
  have hf_inj : Function.Injective f := fun i j hij ↦
    cmCurve_twist_twoTorsion_injective h2_q hD <|
      Point.map_injective (W' := (cmCurve.twistCurve D).toAffine) (Algebra.ofId ℚ ℚ_[p])
        (φ_eq.injective (φ_tw.injective hij))
  let S_img : Finset (cmCurve.twistCurve d).toAffine.Point := Finset.univ.image f
  let S_all : Finset (cmCurve.twistCurve d).toAffine.Point :=
    {0, .some 0 0 (cmCurve_twist_nonsingular_T₀ h2_qp hd),
        .some d 0 (cmCurve_twist_nonsingular_T₁ h2_qp hd),
        .some (-d) 0 (cmCurve_twist_nonsingular_T₂ h2_qp hd)}
  have hS_sub : S_img ⊆ S_all := fun P hP ↦ by
    rcases Finset.mem_image.mp hP with ⟨i, _, rfl⟩
    rcases (cmCurve_twist_twoTorsion_iff h2_qp hd (f i)).mp (hf_2 i) with h0 | h0 | h0 | h0 <;>
      simp [S_all, h0]
  have hS_all_le : S_all.card ≤ 4 :=
    (Finset.card_insert_le _ _).trans <| Nat.succ_le_succ <|
      (Finset.card_insert_le _ _).trans <| Nat.succ_le_succ <|
        (Finset.card_insert_le _ _).trans (by simp)
  have hS_eq : S_img = S_all := Finset.eq_of_subset_of_card_le hS_sub (by
    rw [Finset.card_image_of_injective _ hf_inj, Finset.card_fin]; exact hS_all_le)
  have hT_mem_all : T ∈ S_all := by
    rcases (cmCurve_twist_twoTorsion_iff h2_qp hd T).mp h2T with h0 | h0 | h0 | h0 <;>
      simp [S_all, h0]
  rcases Finset.mem_image.mp (hS_eq ▸ hT_mem_all) with ⟨i, _, hi⟩
  exact AddSubgroup.mem_map.mpr ⟨Rpts i, trivial, hi⟩

private lemma continuousAddEquiv_map_prod_coe {A B C : Type*} [AddCommGroup A] [AddCommGroup B]
    [AddCommGroup C] [TopologicalSpace A] [TopologicalSpace B] [TopologicalSpace C]
    (e : A ≃ₜ+ B × C) (S : AddSubgroup C) :
    (AddSubgroup.map e.symm.toAddMonoidHom (AddSubgroup.prod ⊤ S) : Set A) =
      e ⁻¹' ((Set.univ : Set B) ×ˢ (S : Set C)) := by
  ext x
  simp only [SetLike.mem_coe, AddSubgroup.mem_map, AddSubgroup.mem_prod, AddSubgroup.mem_top,
    true_and, Set.mem_preimage, Set.mem_prod, Set.mem_univ]
  exact ⟨fun ⟨⟨b, c⟩, hc, hx⟩ ↦ by
      change e.symm (b, c) = x at hx; rw [← hx, e.apply_symm_apply]; exact hc,
    fun hx ↦ ⟨e x, hx, e.symm_apply_apply x⟩⟩

private noncomputable def continuousAddEquiv_prod_fst {A B C : Type*} [AddCommGroup A]
    [AddCommGroup B] [AddCommGroup C] [TopologicalSpace A] [TopologicalSpace B] [TopologicalSpace C]
    (e : A ≃ₜ+ B × C) :
    AddSubgroup.map e.symm.toAddMonoidHom (AddSubgroup.prod ⊤ (⊥ : AddSubgroup C)) ≃ₜ+ B where
  toFun x := (e x.1).1
  invFun b := ⟨e.symm (b, 0), AddSubgroup.mem_map.mpr ⟨(b, 0), ⟨trivial, rfl⟩, rfl⟩⟩
  left_inv x := by
    rcases AddSubgroup.mem_map.mp x.2 with ⟨⟨b, c⟩, ⟨_, hc⟩, hx⟩
    ext1; dsimp only at hc ⊢
    change e.symm (b, c) = x.1 at hx
    rw [← hx, e.apply_symm_apply, AddSubgroup.mem_bot.mp hc]
  right_inv b := by simp
  map_add' x y := by change (e (x.1 + y.1)).1 = (e x.1).1 + (e y.1).1; rw [map_add, Prod.fst_add]
  continuous_toFun := continuous_fst.comp (e.continuous.comp continuous_subtype_val)
  continuous_invFun := Continuous.subtype_mk
    (e.symm.continuous.comp (continuous_id.prodMk continuous_const)) _

private noncomputable def cmCurve_padic_unit_splitting (hp2 : p ≠ 2)
    (d : ℚ_[p]) (hd : d ≠ 0) (hdv : d.valuation = 0)
    (hNp : ¬ p ∣ Nat.card (cmCurve.twistCurve (padicUnitMod d hd hdv)).toAffine.Point) :
    (cmCurve.twistCurve d).toAffine.Point ≃ₜ+
      ℤ_[p] × (cmCurve.twistCurve (padicUnitMod d hd hdv)).toAffine.Point := by
  let d_int : ℤ_[p] := padicUnitLift d hd hdv
  let W_d : WeierstrassCurve ℤ_[p] := cmCurve.twistCurve d_int
  have hW_eq : (W_d ⁄ ℚ_[p]) = cmCurve.twistCurve d := twistCurve_baseChange_padicInt_eq cmCurve d_int
  have hW_red : (W_d.map PadicInt.toZMod) = cmCurve.twistCurve (padicUnitMod d hd hdv) :=
    twistCurve_map_toZMod_eq cmCurve d_int
  have h2_zp : (2 : ZMod p) ≠ 0 := two_ne_zero_zmod hp2
  have hd0_mod : padicUnitMod d hd hdv ≠ 0 := padicUnitMod_ne_zero d hd hdv
  have _ : (cmCurve.twistCurve d).IsElliptic := cmCurve.isElliptic_twist_of_charZero hd
  have _ : (W_d ⁄ ℚ_[p]).IsElliptic := hW_eq ▸ ‹(cmCurve.twistCurve d).IsElliptic›
  have _ : (cmCurve.twistCurve (padicUnitMod d hd hdv)).IsElliptic := cmCurve_twist_isElliptic h2_zp hd0_mod
  have _ : (W_d.map PadicInt.toZMod).IsElliptic := hW_red.symm ▸ ‹_›
  let G := (cmCurve.twistCurve (padicUnitMod d hd hdv)).toAffine.Point
  have : Finite G := rs_finite_twistPoint (Units.mk0 (padicUnitMod d hd hdv) hd0_mod)
  let N : ℕ := Nat.card G
  have hN_unit : IsUnit (N : ℤ_[p]) := padicInt_isUnit_natCast_of_not_dvd hNp
  let e_fg : kerReductionPadic W_d ≃ₜ+ ℤ_[p] := formalGroupAddEquivPadic hp2 W_d
  let mulN_zp : ℤ_[p] ≃ₜ+ ℤ_[p] :=
    { toFun := fun z ↦ (N : ℤ_[p]) * z
      invFun := fun z ↦ ((hN_unit.unit⁻¹ : ℤ_[p]ˣ) : ℤ_[p]) * z
      left_inv := fun z ↦ by dsimp only; rw [← mul_assoc, hN_unit.val_inv_mul, one_mul]
      right_inv := fun z ↦ by dsimp only; rw [← mul_assoc, hN_unit.mul_val_inv, one_mul]
      map_add' := fun a b ↦ mul_add _ _ _
      continuous_toFun := continuous_const.mul continuous_id
      continuous_invFun := continuous_const.mul continuous_id }
  let mulN : kerReductionPadic W_d ≃ₜ+ kerReductionPadic W_d := e_fg.trans (mulN_zp.trans e_fg.symm)
  have hmulN_apply : ∀ R : kerReductionPadic W_d, mulN R = N • R := fun R ↦ e_fg.injective <| by
    dsimp only [mulN, mulN_zp]
    simp only [ContinuousAddEquiv.trans_apply, ContinuousAddEquiv.apply_symm_apply, map_nsmul]
    rw [nsmul_eq_mul]; rfl
  let e_red : (W_d.map PadicInt.toZMod).toAffine.Point ≃ₜ+ G :=
    { toAddEquiv := AddEquiv.cast (M := fun V : WeierstrassCurve (ZMod p) ↦ V.toAffine.Point) hW_red
      continuous_toFun := continuous_of_discreteTopology
      continuous_invFun := continuous_of_discreteTopology }
  let redHom : (W_d ⁄ ℚ_[p]).toAffine.Point →+ G := e_red.toAddMonoidHom.comp (padicReductionHom W_d)
  have hredHom_cont : Continuous redHom := e_red.continuous.comp (continuous_padicReductionHom W_d)
  have hredHom_surj : Function.Surjective redHom := e_red.surjective.comp (padicReductionHom_surjective W_d)
  have hredHom_ker : ∀ P, redHom P = 0 ↔ P ∈ kerReductionPadic W_d := fun P ↦ by
    change e_red (padicReductionHom W_d P) = 0 ↔ padicReductionHom W_d P = 0
    exact e_red.toAddEquiv.map_eq_zero_iff
  have hNmem : ∀ P : (W_d ⁄ ℚ_[p]).toAffine.Point, N • P ∈ kerReductionPadic W_d := fun P ↦ by
    rw [← hredHom_ker, map_nsmul, ← addOrderOf_dvd_iff_nsmul_eq_zero]
    exact addOrderOf_dvd_natCard (redHom P)
  let proj : (W_d ⁄ ℚ_[p]).toAffine.Point →+ kerReductionPadic W_d × G :=
    { toFun := fun P ↦ (mulN.symm ⟨N • P, hNmem P⟩, redHom P)
      map_zero' := by simp
      map_add' := fun P Q ↦ by
        ext1
        · change mulN.symm ⟨N • (P + Q), hNmem (P + Q)⟩ =
            mulN.symm ⟨N • P, hNmem P⟩ + mulN.symm ⟨N • Q, hNmem Q⟩
          rw [← map_add]; congr 1; ext1; simp [nsmul_add]
        · exact map_add redHom P Q }
  have hcont_proj : Continuous proj :=
    (mulN.symm.continuous.comp (Continuous.subtype_mk (continuous_nsmul N) _)).prodMk hredHom_cont
  have hinj : Function.Injective proj := (injective_iff_map_eq_zero _).mpr fun P hP ↦ by
    have hP_ker : P ∈ kerReductionPadic W_d := (hredHom_ker P).mp (congrArg Prod.snd hP)
    have hNP : N • (⟨P, hP_ker⟩ : kerReductionPadic W_d) = 0 := by
      have h1' := congrArg mulN (congrArg Prod.fst hP)
      change mulN (mulN.symm ⟨N • P, hNmem P⟩) = mulN 0 at h1'
      rw [mulN.apply_symm_apply, map_zero] at h1'
      exact Subtype.ext (congrArg Subtype.val h1')
    exact congrArg Subtype.val (mulN.injective (show mulN ⟨P, hP_ker⟩ = mulN 0 by rw [hmulN_apply, hNP, map_zero]))
  have hsurj : Function.Surjective proj := fun ⟨R, g⟩ ↦ by
    obtain ⟨Q, hQ⟩ := hredHom_surj g
    let Q' : kerReductionPadic W_d := mulN.symm ⟨N • Q, hNmem Q⟩
    have hNQ' : N • (Q' : (W_d ⁄ ℚ_[p]).toAffine.Point) = N • Q :=
      (congrArg Subtype.val (by simpa [Q'] using hmulN_apply Q')).symm
    let P : (W_d ⁄ ℚ_[p]).toAffine.Point := (R : (W_d ⁄ ℚ_[p]).toAffine.Point) + (Q - Q')
    refine ⟨P, Prod.ext (mulN.injective <| by
      change mulN (mulN.symm ⟨N • P, hNmem P⟩) = mulN R
      rw [mulN.apply_symm_apply, hmulN_apply]; ext1
      change N • ((R : (W_d ⁄ ℚ_[p]).toAffine.Point) + (Q - Q')) = _
      rw [nsmul_add, nsmul_sub, hNQ', sub_self, add_zero, AddSubgroup.coe_nsmul]) ?_⟩
    change redHom ((R : (W_d ⁄ ℚ_[p]).toAffine.Point) + (Q - Q')) = g
    rw [map_add, map_sub, (hredHom_ker R.1).mpr R.2, (hredHom_ker Q'.1).mpr Q'.2, hQ, sub_zero, zero_add]
  let equiv_add := AddEquiv.ofBijective proj ⟨hinj, hsurj⟩
  have hcont_eq : Continuous equiv_add := hcont_proj
  have : CompactSpace (kerReductionPadic W_d) := isCompact_iff_compactSpace.mp (isCompact_kerReductionPadic W_d)
  let e_W : (W_d ⁄ ℚ_[p]).toAffine.Point ≃ₜ+ kerReductionPadic W_d × G :=
    { toAddEquiv := equiv_add
      continuous_toFun := hcont_eq
      continuous_invFun := hcont_eq.homeoOfEquivCompactToT2.symm.continuous }
  exact ((pointContinuousAddEquivOfEq hW_eq.symm).trans e_W).trans (prodContinuousAddEquiv e_fg (ContinuousAddEquiv.refl G))

end Theorem14PadicHelpers

private lemma cmCurve_dense_p2 (d : ℚ_[2]) (hd : d ≠ 0) :
    ∃ D : ℚ, D ≠ 0 ∧ IsSquare (d / (D : ℚ_[2])) ∧ IsPadicDenseTwist cmCurve 2 D := by
  have : (cmCurve.twistCurve d).IsElliptic := cmCurve.isElliptic_twist_of_charZero hd
  let e := cmCurveQ2Structure d hd
  let G₂ := torsionSubgroup (cmCurve.twistCurve d) 2
  have hG₂_fin : Finite G₂ := Set.Finite.to_subtype <|
    (Set.toFinite ({0, .some 0 0 (cmCurve_twist_nonsingular_T₀ (by norm_num) hd),
      .some d 0 (cmCurve_twist_nonsingular_T₁ (by norm_num) hd),
      .some (-d) 0 (cmCurve_twist_nonsingular_T₂ (by norm_num) hd)} :
      Set (cmCurve.twistCurve d).toAffine.Point)).subset fun T hT ↦ by
        simpa using (cmCurve_twist_twoTorsion_iff (by norm_num) hd T).mp hT
  have _ : T2Space (cmCurve.twistCurve d).toAffine.Point := t2Space_padicPoint _
  have _ : T2Space G₂ := inferInstance
  let U : AddSubgroup (cmCurve.twistCurve d).toAffine.Point :=
    AddSubgroup.map e.symm.toAddMonoidHom (AddSubgroup.prod ⊤ ⊥)
  let P₀ : (cmCurve.twistCurve d).toAffine.Point := e.symm (1, 0)
  have hP₀ : P₀ ∈ U := AddSubgroup.mem_map.mpr ⟨(1, 0), ⟨trivial, rfl⟩, rfl⟩
  let eU : U ≃ₜ+ ℤ_[2] := continuousAddEquiv_prod_fst e
  have hU_open : IsOpen (U : Set (cmCurve.twistCurve d).toAffine.Point) := by
    rw [continuousAddEquiv_map_prod_coe e ⊥]
    exact (isOpen_univ.prod (isOpen_discrete _)).preimage e.continuous
  have hU_closed : IsClosed (U : Set (cmCurve.twistCurve d).toAffine.Point) :=
    isClosed_of_isOpen_addSubgroup hU_open
  have hgen : (AddSubgroup.zmultiples P₀).topologicalClosure = U := by
    apply le_antisymm
    · rw [← SetLike.coe_subset_coe, AddSubgroup.topologicalClosure_coe]
      exact hU_closed.closure_subset_iff.mpr (AddSubgroup.zmultiples_le.mpr hP₀)
    · rintro x hx
      rcases AddSubgroup.mem_map.mp hx with ⟨⟨z, t⟩, ⟨_, ht⟩, rfl⟩
      have ht0 : t = 0 := ht
      have hz_clos : z ∈ closure (Set.range (fun n : ℤ ↦ n • (1 : ℤ_[2]))) :=
        ((dense_range_zsmul_padicInt_iff (1 : ℤ_[2])).mpr isUnit_one) z
      have hcont : Continuous (fun w : ℤ_[2] ↦ e.symm (w, 0)) :=
        e.symm.continuous.comp (continuous_id.prodMk continuous_const)
      have hpt : (fun w : ℤ_[2] ↦ e.symm (w, 0)) z = e.symm.toAddMonoidHom (z, t) := by
        rw [ht0]; rfl
      refine closure_mono ?_ (image_closure_subset_closure_image hcont ⟨z, hz_clos, hpt⟩)
      rintro _ ⟨_, ⟨n, rfl⟩, rfl⟩
      refine ⟨n, ?_⟩
      change n • e.symm (1, 0) = e.symm (n • (1 : ℤ_[2]), 0)
      rw [← map_zsmul]; congr 1; ext <;> simp
  refine lemma_2_4_dense cmCurve hd U U le_rfl hU_closed hU_open eU hP₀ hgen ?_
  intro D hD u hu hd_eq
  rw [eq_top_iff]; rintro x -
  have he_decomp : x = e.symm ((e x).1, 0) + e.symm (0, (e x).2) := by
    have := congrArg e.symm (show e x = ((e x).1, 0) + (0, (e x).2) by ext <;> simp)
    rwa [e.symm_apply_apply, map_add] at this
  rw [he_decomp]
  refine AddSubgroup.add_mem _
    (AddSubgroup.mem_sup_left (AddSubgroup.mem_map.mpr ⟨((e x).1, 0), ⟨trivial, rfl⟩, rfl⟩))
    (AddSubgroup.mem_sup_right ?_)
  refine cmCurve_twist_twoTorsion_mem_rat_image hd D hD u hu hd_eq (e.symm (0, (e x).2)) ?_
  calc (2 : ℕ) • e.symm (0, (e x).2) = e.symm ((2 : ℕ) • (0, (e x).2)) := (map_nsmul e.symm 2 _).symm
    _ = 0 := by rw [show (2 : ℕ) • ((0, (e x).2) : ℤ_[2] × G₂) = 0 from by ext <;> [simp; exact (e x).2.2], map_zero]

section CyclicModTwoTorsion

variable {p : ℕ} [hp_fact : Fact p.Prime]

private lemma cmCurve_dense_of_cyclic_mod_twoTorsion
    (hp2 : 2 < p) (d : ℚ_[p]) (hd : d ≠ 0) (hdv : d.valuation = 0)
    (hp_ndvd : ¬ p ∣ Nat.card (cmCurve.twistCurve (padicUnitMod d hd hdv)).toAffine.Point)
    (hn1 : ∃ n₁ n₂ : ℕ, 0 < n₁ ∧ n₁ ≤ 2 ∧ n₁ ∣ n₂ ∧
      let h2 : (2 : ZMod p) ≠ 0 := two_ne_zero_zmod hp2.ne'
      let _ : (cmCurve.twistCurve (padicUnitMod d hd hdv)).IsElliptic :=
        cmCurve_twist_isElliptic h2 (padicUnitMod_ne_zero d hd hdv)
      Nonempty ((cmCurve.twistCurve (padicUnitMod d hd hdv)).toAffine.Point ≃+
        ZMod n₁ × ZMod n₂)) :
    ∃ D : ℚ, D ≠ 0 ∧ IsSquare (d / (D : ℚ_[p])) ∧ IsPadicDenseTwist cmCurve p D := by
  have hp_ne2 : p ≠ 2 := by omega
  let d₀ : ZMod p := padicUnitMod d hd hdv
  have hd₀ : d₀ ≠ 0 := padicUnitMod_ne_zero d hd hdv
  have h2_zp : (2 : ZMod p) ≠ 0 := two_ne_zero_zmod hp2.ne'
  have _ : (cmCurve.twistCurve d₀).IsElliptic := cmCurve_twist_isElliptic h2_zp hd₀
  have _ : (cmCurve.twistCurve d).IsElliptic := cmCurve.isElliptic_twist_of_charZero hd
  let G := (cmCurve.twistCurve d₀).toAffine.Point
  have _ : Finite G := rs_finite_twistPoint (Units.mk0 d₀ hd₀)
  let e : (cmCurve.twistCurve d).toAffine.Point ≃ₜ+ ℤ_[p] × G :=
    cmCurve_padic_unit_splitting hp_ne2 d hd hdv hp_ndvd
  obtain ⟨n₁, n₂, hn1_pos, hn1_le2, hn1_dvd, ⟨eG⟩⟩ := hn1
  have hn2_pos : 0 < n₂ := by
    by_contra h0
    have hz : n₂ = 0 := by omega
    subst hz
    exact (inferInstance : Infinite (ZMod n₁ × ZMod 0)).not_finite (Finite.of_equiv G eG.toEquiv)
  have : NeZero n₂ := ⟨hn2_pos.ne'⟩
  let Q_gen : G := eG.symm (0, 1)
  have hgen_mod2 : AddSubgroup.zmultiples Q_gen ⊔ AddSubgroup.torsionBy G (2 : ℕ) = ⊤ := by
    rw [eq_top_iff]; rintro x -
    rcases heGx : eG x with ⟨a, b⟩
    have hsplit : x = (b.val : ℤ) • Q_gen + eG.symm (a, 0) := by
      apply eG.injective
      rw [map_add, map_zsmul, eG.apply_symm_apply, eG.apply_symm_apply, heGx]
      ext <;> simp [zsmul_eq_mul]
    rw [hsplit]
    refine AddSubgroup.add_mem _ (AddSubgroup.mem_sup_left (AddSubgroup.mem_zmultiples_iff.mpr ⟨_, rfl⟩))
      (AddSubgroup.mem_sup_right ?_)
    change (2 : ℕ) • eG.symm (a, 0) = 0
    apply eG.injective; rw [map_nsmul, eG.apply_symm_apply, map_zero]
    ext
    · rcases (show n₁ = 1 ∨ n₁ = 2 by omega) with rfl | rfl
      · exact Subsingleton.elim _ _
      · change (2 : ℕ) • a = 0; rw [nsmul_eq_mul, ZMod.natCast_self, zero_mul]
    · simp
  let U : AddSubgroup (cmCurve.twistCurve d).toAffine.Point :=
    AddSubgroup.map e.symm.toAddMonoidHom (AddSubgroup.prod ⊤ ⊥)
  let Z : AddSubgroup (cmCurve.twistCurve d).toAffine.Point :=
    AddSubgroup.map e.symm.toAddMonoidHom (AddSubgroup.prod ⊤ (AddSubgroup.zmultiples Q_gen))
  have hUZ : U ≤ Z := AddSubgroup.map_mono (AddSubgroup.prod_mono le_rfl bot_le)
  have hU_open : IsOpen (U : Set (cmCurve.twistCurve d).toAffine.Point) := by
    rw [continuousAddEquiv_map_prod_coe e ⊥]
    exact (isOpen_univ.prod (isOpen_discrete _)).preimage e.continuous
  have hZ_closed : IsClosed (Z : Set (cmCurve.twistCurve d).toAffine.Point) := by
    rw [continuousAddEquiv_map_prod_coe e (AddSubgroup.zmultiples Q_gen)]
    exact (isClosed_univ.prod (isClosed_discrete _)).preimage e.continuous
  let eU : U ≃ₜ+ ℤ_[p] := continuousAddEquiv_prod_fst e
  let P₀ : (cmCurve.twistCurve d).toAffine.Point := e.symm (1, Q_gen)
  have hP₀ : P₀ ∈ Z := AddSubgroup.mem_map.mpr ⟨(1, Q_gen), ⟨trivial, AddSubgroup.mem_zmultiples _⟩, rfl⟩
  have hgen_Z : (AddSubgroup.zmultiples P₀).topologicalClosure = Z := by
    refine topologicalClosure_eq_of_surjective_mod_smulPrime hUZ
      (AddSubgroup.zmultiples_le.mpr hP₀) hZ_closed hU_open eU fun z hz ↦ ?_
    rcases AddSubgroup.mem_map.mp hz with ⟨⟨x, g⟩, ⟨_, hg⟩, rfl⟩
    rcases AddSubgroup.mem_zmultiples_iff.mp hg with ⟨k, rfl⟩
    let m : ℕ := addOrderOf Q_gen
    have hcop_pm : Nat.Coprime p m :=
      hp_fact.out.coprime_iff_not_dvd.mpr fun hdvd ↦ hp_ndvd (hdvd.trans (addOrderOf_dvd_natCard Q_gen))
    let v_bez : ℤ := Nat.gcdB p m
    have huv_eq : (p : ℤ) * Nat.gcdA p m + (m : ℤ) * v_bez = 1 := by
      have hgcd : (Nat.gcd p m : ℤ) = 1 := by exact_mod_cast hcop_pm
      linarith [Nat.gcd_eq_gcd_ab p m, hgcd]
    let n : ℤ := k + ((x.toZMod.val : ℤ) - k) * ((m : ℤ) * v_bez)
    refine ⟨n • P₀, AddSubgroup.mem_zmultiples_iff.mpr ⟨n, rfl⟩, ?_⟩
    have hn_Q : n • Q_gen = k • Q_gen := by
      rw [← sub_eq_zero, sub_eq_add_neg, ← sub_zsmul,
        (by dsimp only [n]; ring : n - k = (((x.toZMod.val : ℤ) - k) * v_bez) * (m : ℤ)),
        mul_zsmul, natCast_zsmul, addOrderOf_nsmul_eq_zero, zsmul_zero]
    have hn_x : (x - (n : ℤ_[p])).toZMod = 0 := by
      rw [map_sub, sub_eq_zero, map_intCast]
      have hm_zp : (m : ZMod p) * (v_bez : ZMod p) = 1 := by
        simpa [ZMod.natCast_self] using congrArg (Int.cast (R := ZMod p)) huv_eq
      calc x.toZMod = (x.toZMod.val : ZMod p) := (ZMod.natCast_zmod_val x.toZMod).symm
        _ = (k : ZMod p) + ((x.toZMod.val : ZMod p) - (k : ZMod p)) * (((m : ℤ) * v_bez : ℤ) : ZMod p) := by
            rw [Int.cast_mul, Int.cast_natCast, hm_zp]; ring
        _ = (n : ZMod p) := by dsimp only [n]; push_cast; rfl
    have hmem : x - (n : ℤ_[p]) ∈ Ideal.span {(p : ℤ_[p])} := by
      rw [← _root_.PadicInt.maximalIdeal_eq_span_p, ← PadicInt.ker_toZMod, RingHom.mem_ker]
      exact hn_x
    obtain ⟨y, hy⟩ := Ideal.mem_span_singleton.mp hmem
    refine ⟨e.symm (y, 0), AddSubgroup.mem_map.mpr ⟨(y, 0), ⟨trivial, rfl⟩, rfl⟩, ?_⟩
    apply e.injective
    change e ((p : ℤ) • e.symm (y, 0)) = e (e.symm (x, k • Q_gen) - n • P₀)
    rw [map_zsmul, map_sub, e.apply_symm_apply, e.apply_symm_apply,
      show n • P₀ = e.symm ((n : ℤ_[p]), n • Q_gen) by
        change n • e.symm (1, Q_gen) = _; rw [← map_zsmul]; congr 1; ext <;> simp [zsmul_eq_mul],
      e.apply_symm_apply]
    ext
    · dsimp only [Prod.smul_fst, Prod.fst_sub]
      rw [zsmul_eq_mul, Int.cast_natCast, hy]
    · simp [hn_Q]
  refine lemma_2_4_dense cmCurve hd Z U hUZ hZ_closed hU_open eU hP₀ hgen_Z ?_
  intro D hD u hu hd_eq
  rw [eq_top_iff]; rintro x -
  have hx_dec : x = e.symm ((e x).1, 0) + e.symm (0, (e x).2) := by
    have := congrArg e.symm (show e x = ((e x).1, 0) + (0, (e x).2) by ext <;> simp)
    rwa [e.symm_apply_apply, map_add] at this
  rcases AddSubgroup.mem_sup.mp (hgen_mod2 ▸ trivial : (e x).2 ∈ AddSubgroup.zmultiples Q_gen ⊔ AddSubgroup.torsionBy G (2 : ℕ)) with
    ⟨q_part, hq_mem, t_part, ht_mem, hsum_pt⟩
  have hx_split : x = e.symm ((e x).1, q_part) + e.symm (0, t_part) := by
    apply e.injective
    rw [hx_dec, map_add, map_add, e.apply_symm_apply, e.apply_symm_apply, e.apply_symm_apply,
      e.apply_symm_apply, ← hsum_pt]
    ext <;> simp
  rw [hx_split]
  refine AddSubgroup.add_mem _
    (AddSubgroup.mem_sup_left (AddSubgroup.mem_map.mpr ⟨((e x).1, q_part), ⟨trivial, hq_mem⟩, rfl⟩))
    (AddSubgroup.mem_sup_right ?_)
  refine cmCurve_twist_twoTorsion_mem_rat_image hd D hD u hu hd_eq (e.symm (0, t_part)) ?_
  calc (2 : ℕ) • e.symm (0, t_part) = e.symm ((2 : ℕ) • (0, t_part)) := (map_nsmul e.symm 2 _).symm
    _ = 0 := by rw [show (2 : ℕ) • ((0, t_part) : ℤ_[p] × G) = 0 from by ext <;> [simp; exact ht_mem], map_zero]

end CyclicModTwoTorsion

section ZMod154Helpers

private lemma zmod_not_isSquare_of_pow_eq_neg_one {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) (a : ZMod p)
    (hpow : a ^ (p / 2) = -1) : ¬ IsSquare a := by
  have hp_half : p / 2 ≠ 0 := by have := Fact.out (p := p.Prime).two_le; omega
  have ha : a ≠ 0 := fun h0 ↦ by
    rw [h0, zero_pow hp_half] at hpow
    exact one_ne_zero (by linear_combination hpow : (1 : ZMod p) = 0)
  rw [FiniteField.isSquare_iff ((ZMod.ringChar_zmod_n p).symm ▸ hp2) ha, ZMod.card, hpow]
  intro h; exact two_ne_zero_zmod hp2 (by linear_combination -h)

private lemma zmod_not_isSquare_of_mod_pow {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) (a : ℤ)
    (hpow : (p : ℤ) ∣ a ^ (p / 2) + 1) : ¬ IsSquare (a : ZMod p) := by
  refine zmod_not_isSquare_of_pow_eq_neg_one hp2 (a : ZMod p) ?_
  rw [eq_neg_iff_add_eq_zero, ← Int.cast_pow, ← Int.cast_one, ← Int.cast_add,
    ZMod.intCast_zmod_eq_zero_iff_dvd]
  exact hpow

private lemma zmod_point_cast_some {p : ℕ} [Fact p.Prime] {V₁ V₂ : WeierstrassCurve (ZMod p)} (hV : V₁ = V₂)
    {x y : ZMod p} (h₁ : V₁.toAffine.Nonsingular x y) (h₂ : V₂.toAffine.Nonsingular x y) :
    AddEquiv.cast (M := fun V : WeierstrassCurve (ZMod p) ↦ V.toAffine.Point) hV (.some x y h₁) =
      .some x y h₂ := by cases hV; rfl

private lemma cmCurve_154_rat_points :
    have h154 : (154 : ℚ) ≠ 0 := by norm_num
    have _ : (cmCurve.twistCurve (154 : ℚ)).IsElliptic := cmCurve.isElliptic_twist_of_charZero h154
    let P_rat : (cmCurve.twistCurve (154 : ℚ)).toAffine.Point :=
      .some 242 2904 ((cmCurve_twist_nonsingular_iff (by norm_num) h154 242 2904).mpr (by norm_num))
    (2 : ℕ) • P_rat = .some (7225 / 36) (-393805 / 216)
      ((cmCurve_twist_nonsingular_iff (by norm_num) h154 _ _).mpr (by norm_num)) ∧
    (3 : ℕ) • P_rat = .some (27981736178 / 2211169) (-4680366108874632 / 3288008303)
      ((cmCurve_twist_nonsingular_iff (by norm_num) h154 _ _).mpr (by norm_num)) := by
  intro h154 hell P_rat
  have h2P : (2 : ℕ) • P_rat = .some (7225 / 36) (-393805 / 216)
      ((cmCurve_twist_nonsingular_iff (by norm_num) h154 _ _).mpr (by norm_num)) := by
    dsimp only [P_rat]
    rw [two_nsmul, Point.add_self_of_Y_ne (by simp [WeierstrassCurve.Affine.negY, cmCurve, EllipticModelℤ.twistCurve]; norm_num)]
    congr 1 <;> simp only [WeierstrassCurve.Affine.addX, WeierstrassCurve.Affine.addY,
      cmCurve, EllipticModelℤ.twistCurve] <;> norm_num
  have h3P : (3 : ℕ) • P_rat = .some (27981736178 / 2211169) (-4680366108874632 / 3288008303)
      ((cmCurve_twist_nonsingular_iff (by norm_num) h154 _ _).mpr (by norm_num)) := by
    rw [show (3 : ℕ) • P_rat = (2 : ℕ) • P_rat + P_rat by rw [succ_nsmul], h2P]
    dsimp only [P_rat]
    rw [Point.add_of_X_ne (by norm_num)]
    congr 1 <;> simp only [WeierstrassCurve.Affine.addX, WeierstrassCurve.Affine.addY,
      cmCurve, EllipticModelℤ.twistCurve] <;> norm_num
  exact ⟨h2P, h3P⟩

section ZMod154Points

variable {p : ℕ} [Fact p.Prime]

private lemma zmod_nonsing_154_int (hp2 : (2 : ZMod p) ≠ 0) (h154 : (154 : ZMod p) ≠ 0)
    {x y : ℤ} (h : y ^ 2 - (x ^ 3 - 154 ^ 2 * x) = 0) :
    (cmCurve.twistCurve (154 : ZMod p)).toAffine.Nonsingular (x : ZMod p) (y : ZMod p) :=
  (cmCurve_twist_nonsingular_iff hp2 h154 _ _).mpr (by
    have hz := congrArg (Int.cast (R := ZMod p)) h
    push_cast at hz; linear_combination hz)

private lemma zmod_nonsing_154_P (hp2 : (2 : ZMod p) ≠ 0) (h154 : (154 : ZMod p) ≠ 0) :
    (cmCurve.twistCurve (154 : ZMod p)).toAffine.Nonsingular 242 2904 := by
  simpa using zmod_nonsing_154_int hp2 h154 (x := 242) (y := 2904) (by norm_num)

private lemma zmod_nonsing_154_Q (hp2 : (2 : ZMod p) ≠ 0) (h154 : (154 : ZMod p) ≠ 0) :
    (cmCurve.twistCurve (154 : ZMod p)).toAffine.Nonsingular 350 5880 := by
  simpa using zmod_nonsing_154_int hp2 h154 (x := 350) (y := 5880) (by norm_num)

section ZMod154AddSub

private lemma zmod_nonsing_154_frac (hp2 : (2 : ZMod p) ≠ 0) (h154 : (154 : ZMod p) ≠ 0)
    (hp3 : (3 : ZMod p) ≠ 0) {nx dx ny dy : ℤ} {kx ky : ℕ}
    (hdx : dx = 3 ^ kx) (hdy : dy = 3 ^ ky)
    (h : ny ^ 2 * dx ^ 3 - (nx ^ 3 - 154 ^ 2 * nx * dx ^ 2) * dy ^ 2 = 0) :
    (cmCurve.twistCurve (154 : ZMod p)).toAffine.Nonsingular
      ((nx : ZMod p) / (dx : ZMod p)) ((ny : ZMod p) / (dy : ZMod p)) := by
  rw [cmCurve_twist_nonsingular_iff hp2 h154]
  have hdx_ne : (dx : ZMod p) ≠ 0 := by rw [hdx]; push_cast; exact pow_ne_zero kx hp3
  have hdy_ne : (dy : ZMod p) ≠ 0 := by rw [hdy]; push_cast; exact pow_ne_zero ky hp3
  field_simp [hdx_ne, hdy_ne]
  have hz := congrArg (Int.cast (R := ZMod p)) h
  push_cast at hz; linear_combination hz

private lemma zmod_nonsing_154_add (hp2 : (2 : ZMod p) ≠ 0) (h154 : (154 : ZMod p) ≠ 0)
    (hp3 : (3 : ZMod p) ≠ 0) :
    (cmCurve.twistCurve (154 : ZMod p)).toAffine.Nonsingular
      ((13552 : ZMod p) / 81) ((-616616 : ZMod p) / 729) := by
  simpa using zmod_nonsing_154_frac hp2 h154 hp3 (kx := 4) (ky := 6) rfl rfl
    (nx := 13552) (dx := 81) (ny := -616616) (dy := 729) (by norm_num)

private lemma zmod_nonsing_154_sub (hp2 : (2 : ZMod p) ≠ 0) (h154 : (154 : ZMod p) ≠ 0)
    (hp3 : (3 : ZMod p) ≠ 0) :
    (cmCurve.twistCurve (154 : ZMod p)).toAffine.Nonsingular
      ((54208 : ZMod p) / 9) ((12616912 : ZMod p) / 27) := by
  simpa using zmod_nonsing_154_frac hp2 h154 hp3 (kx := 2) (ky := 3) rfl rfl
    (nx := 54208) (dx := 9) (ny := 12616912) (dy := 27) (by norm_num)

private lemma cmCurve_154_zmod_add_sub (hp2 : (2 : ZMod p) ≠ 0) (h154 : (154 : ZMod p) ≠ 0)
    (hp3 : (3 : ZMod p) ≠ 0) :
    let P_mod : (cmCurve.twistCurve (154 : ZMod p)).toAffine.Point :=
      .some 242 2904 (zmod_nonsing_154_P hp2 h154)
    let Q_mod : (cmCurve.twistCurve (154 : ZMod p)).toAffine.Point :=
      .some 350 5880 (zmod_nonsing_154_Q hp2 h154)
    P_mod + Q_mod = .some ((13552 : ZMod p) / 81) ((-616616 : ZMod p) / 729)
      (zmod_nonsing_154_add hp2 h154 hp3) ∧
    P_mod - Q_mod = .some ((54208 : ZMod p) / 9) ((12616912 : ZMod p) / 27)
      (zmod_nonsing_154_sub hp2 h154 hp3) := by
  intro P_mod Q_mod
  have h108_ne : (108 : ZMod p) ≠ 0 := by
    rw [show (108 : ZMod p) = 2 ^ 2 * 3 ^ 3 by norm_num]
    exact mul_ne_zero (pow_ne_zero 2 hp2) (pow_ne_zero 3 hp3)
  have h108 : (242 : ZMod p) ≠ 350 := fun heq ↦ h108_ne (by linear_combination -heq)
  have h81 : (81 : ZMod p) ≠ 0 := by rw [show (81 : ZMod p) = 3 ^ 4 by norm_num]; exact pow_ne_zero 4 hp3
  have h729 : (729 : ZMod p) ≠ 0 := by rw [show (729 : ZMod p) = 3 ^ 6 by norm_num]; exact pow_ne_zero 6 hp3
  have h9 : (9 : ZMod p) ≠ 0 := by rw [show (9 : ZMod p) = 3 ^ 2 by norm_num]; exact pow_ne_zero 2 hp3
  have h27 : (27 : ZMod p) ≠ 0 := by rw [show (27 : ZMod p) = 3 ^ 3 by norm_num]; exact pow_ne_zero 3 hp3
  have h242_350 : (242 : ZMod p) - 350 ≠ 0 := sub_ne_zero.mpr h108
  refine ⟨?_, ?_⟩
  · dsimp only [P_mod, Q_mod]
    rw [Point.add_of_X_ne h108]
    congr 1 <;> simp only [WeierstrassCurve.Affine.addX, WeierstrassCurve.Affine.addY,
      WeierstrassCurve.Affine.negY, WeierstrassCurve.Affine.slope_of_X_ne h108, cmCurve,
      EllipticModelℤ.twistCurve] <;>
      (norm_num; field_simp [h108_ne, neg_ne_zero.mpr h108_ne, h242_350, h81, h729]; norm_num)
  · have hnegQ : -Q_mod = .some 350 (-5880)
        (by simpa using zmod_nonsing_154_int hp2 h154 (x := 350) (y := -5880) (by norm_num)) := by
      dsimp only [Q_mod]; rw [Point.neg_some]; congr 1
      simp only [WeierstrassCurve.Affine.negY, cmCurve, EllipticModelℤ.twistCurve]; ring
    dsimp only [P_mod]
    rw [sub_eq_add_neg, hnegQ, Point.add_of_X_ne h108]
    congr 1 <;> simp only [WeierstrassCurve.Affine.addX, WeierstrassCurve.Affine.addY,
      WeierstrassCurve.Affine.negY, WeierstrassCurve.Affine.slope_of_X_ne h108, cmCurve,
      EllipticModelℤ.twistCurve] <;>
      (norm_num; field_simp [h108_ne, neg_ne_zero.mpr h108_ne, h242_350, h9, h27]; norm_num)

private lemma cmCurve_154_zmod_two_gen (hp2 : (2 : ZMod p) ≠ 0) (h154 : (154 : ZMod p) ≠ 0)
    (hp3 : (3 : ZMod p) ≠ 0) (hp_ne2 : p ≠ 2)
    (hP : ¬ IsSquare (242 : ZMod p) ∨ ¬ IsSquare ((242 : ZMod p) - 154))
    (hQ : ¬ IsSquare (350 : ZMod p))
    (hPQ : ¬ IsSquare (13552 : ZMod p) ∨ ¬ IsSquare (26026 : ZMod p)) :
    let P_mod : (cmCurve.twistCurve (154 : ZMod p)).toAffine.Point :=
      .some 242 2904 (zmod_nonsing_154_P hp2 h154)
    let Q_mod : (cmCurve.twistCurve (154 : ZMod p)).toAffine.Point :=
      .some 350 5880 (zmod_nonsing_154_Q hp2 h154)
    (AddSubgroup.closure {P_mod, Q_mod}).map
      (ellMulQuotMk (cmCurve.twistCurve (154 : ZMod p)).toAffine.Point 2) = ⊤ := by
  intro P_mod Q_mod
  let d := Units.mk0 (154 : ZMod p) h154
  let P_mod' : (cmCurve.twistCurve (d : ZMod p)).toAffine.Point := P_mod
  let Q_mod' : (cmCurve.twistCurve (d : ZMod p)).toAffine.Point := Q_mod
  change (AddSubgroup.closure {P_mod', Q_mod'}).map
    (ellMulQuotMk (cmCurve.twistCurve (d : ZMod p)).toAffine.Point 2) = ⊤
  rw [rs_twoDescentMap_closure_iff_ellMulQuot d hp_ne2]
  have hP_td : twoDescentMap p hp_ne2 d P_mod' ≠ 0 := fun h0 ↦ by
    rw [twoDescentMap_eq_zero_iff] at h0
    change ∃ R : (cmCurve.twistCurve (154 : ZMod p)).toAffine.Point, (2 : ℕ) • R = P_mod at h0
    rw [two_descent_cmCurve hp2 h154] at h0
    rcases hP with h | h <;> [exact h h0.1; exact h h0.2.1]
  have hQ_td : twoDescentMap p hp_ne2 d Q_mod' ≠ 0 := fun h0 ↦ by
    rw [twoDescentMap_eq_zero_iff] at h0
    change ∃ R : (cmCurve.twistCurve (154 : ZMod p)).toAffine.Point, (2 : ℕ) • R = Q_mod at h0
    rw [two_descent_cmCurve hp2 h154] at h0
    exact hQ h0.1
  have hPQ_td : twoDescentMap p hp_ne2 d P_mod' ≠ twoDescentMap p hp_ne2 d Q_mod' := fun heq ↦ by
    have hdiff : twoDescentMap p hp_ne2 d (P_mod' + Q_mod') = 0 := by
      rw [map_add, heq, ← two_nsmul]; exact zmod2_prod_two_nsmul _
    rw [twoDescentMap_eq_zero_iff] at hdiff
    change ∃ R : (cmCurve.twistCurve (154 : ZMod p)).toAffine.Point, (2 : ℕ) • R = P_mod + Q_mod at hdiff
    rw [(cmCurve_154_zmod_add_sub hp2 h154 hp3).1] at hdiff
    change ∃ R : (cmCurve.twistCurve (154 : ZMod p)).toAffine.Point,
      (2 : ℕ) • R = .some ((13552 : ZMod p) / 81) ((-616616 : ZMod p) / 729) _ at hdiff
    rw [two_descent_cmCurve hp2 h154] at hdiff
    have h81 : (81 : ZMod p) ≠ 0 := by
      rw [show (81 : ZMod p) = 3 ^ 4 by norm_num]; exact pow_ne_zero 4 hp3
    rcases hPQ with h | h
    · have hsq := hdiff.1.mul (IsSquare.sq (9 : ZMod p))
      rw [show ((13552 : ZMod p) / 81) * 9 ^ 2 = 13552 by
        rw [show (9 : ZMod p) ^ 2 = 81 by norm_num, div_mul_cancel₀ _ h81]] at hsq
      exact h hsq
    · have hsq := hdiff.2.2.mul (IsSquare.sq (9 : ZMod p))
      rw [show ((13552 : ZMod p) / 81 + 154) * 9 ^ 2 = 26026 by
        rw [show (9 : ZMod p) ^ 2 = 81 by norm_num, add_mul, div_mul_cancel₀ _ h81]; norm_num] at hsq
      exact h hsq
  rw [eq_top_iff, ← zmod2_prod_closure_eq_top hP_td hQ_td hPQ_td, AddSubgroup.closure_le]
  rintro y (rfl | rfl)
  · exact AddSubgroup.mem_map.mpr ⟨P_mod', AddSubgroup.subset_closure (Or.inl rfl), rfl⟩
  · exact AddSubgroup.mem_map.mpr ⟨Q_mod', AddSubgroup.subset_closure (Or.inr rfl), rfl⟩

private lemma cmCurve_154_zmod_three_gen (hp2 : (2 : ZMod p) ≠ 0) (h154 : (154 : ZMod p) ≠ 0)
    (hp3 : (3 : ZMod p) ≠ 0)
    {n₁ n₂ : ℕ} (hn₁ : 0 < n₁) (hdvd₁₂ : n₁ ∣ n₂)
    (e : (cmCurve.twistCurve (154 : ZMod p)).toAffine.Point ≃+ ZMod n₁ × ZMod n₂)
    (hcard : Nat.card (cmCurve.twistCurve (154 : ZMod p)).toAffine.Point = 36)
    (hn1 : n₁ = 6) (hexp6 : ∀ x : (cmCurve.twistCurve (154 : ZMod p)).toAffine.Point, (6 : ℕ) • x = 0)
    (hP_y : (2904 : ZMod p) ≠ 0) (hQ_y : (5880 : ZMod p) ≠ 0)
    (hadd_y : ((-616616 : ZMod p) / 729) ≠ 0) (hsub_y : ((12616912 : ZMod p) / 27) ≠ 0) :
    let P_mod : (cmCurve.twistCurve (154 : ZMod p)).toAffine.Point :=
      .some 242 2904 (zmod_nonsing_154_P hp2 h154)
    let Q_mod : (cmCurve.twistCurve (154 : ZMod p)).toAffine.Point :=
      .some 350 5880 (zmod_nonsing_154_Q hp2 h154)
    (AddSubgroup.closure {P_mod, Q_mod}).map
      (ellMulQuotMk (cmCurve.twistCurve (154 : ZMod p)).toAffine.Point 3) = ⊤ := by
  intro P_mod Q_mod
  let G := (cmCurve.twistCurve (154 : ZMod p)).toAffine.Point
  have _ : Finite G := rs_finite_twistPoint (Units.mk0 154 h154)
  have _ : Fact (Nat.Prime 3) := ⟨by decide⟩
  let u := ellMulQuotMk G 3 P_mod
  let v := ellMulQuotMk G 3 Q_mod
  have hdim3 : Module.finrank (ZMod 3) (ellMulQuot G 3) = 2 :=
    (ellMulQuot_finrank_of_structure hn₁ hdvd₁₂ e (ℓ := 3) (by decide)
      (by rw [hcard]; norm_num)).2 (by rw [hn1]; norm_num)
  have h_ne0_of_2 : ∀ R : G, (2 : ℕ) • R ≠ 0 → ellMulQuotMk G 3 R ≠ 0 := fun R h2R h0 ↦ by
    obtain ⟨S, rfl⟩ := (ellMulQuotMk_eq_zero_iff R).mp h0
    exact h2R (by rw [← mul_nsmul, show 2 * 3 = 6 by norm_num]; exact hexp6 S)
  have h2_some_ne : ∀ {x y : ZMod p} (hn : (cmCurve.twistCurve (154 : ZMod p)).toAffine.Nonsingular x y),
      y ≠ 0 → (2 : ℕ) • (Point.some x y hn : G) ≠ 0 := fun {x y} hn hy0 h0 ↦ by
    rw [two_nsmul, Point.some_add_self_eq_zero_iff hn] at h0
    simp [WeierstrassCurve.Affine.polynomialY, cmCurve, EllipticModelℤ.twistCurve,
      mul_eq_zero, hp2, hy0] at h0
  have hu_ne : u ≠ 0 := h_ne0_of_2 P_mod (h2_some_ne _ hP_y)
  have hv_ne : v ≠ 0 := h_ne0_of_2 Q_mod (h2_some_ne _ hQ_y)
  have huv_ne : u + v ≠ 0 := by
    rw [← map_add]; refine h_ne0_of_2 (P_mod + Q_mod) ?_
    rw [(cmCurve_154_zmod_add_sub hp2 h154 hp3).1]; exact h2_some_ne _ hadd_y
  have hu_sub_v_ne : u - v ≠ 0 := by
    rw [← map_sub]; refine h_ne0_of_2 (P_mod - Q_mod) ?_
    rw [(cmCurve_154_zmod_add_sub hp2 h154 hp3).2]; exact h2_some_ne _ hsub_y
  have hz3_cases : ∀ x : ZMod 3, x = 0 ∨ x = 1 ∨ x = -1 := fun x ↦ by
    fin_cases x
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr rfl)
  have hli : LinearIndependent (ZMod 3) ![u, v] := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have h0 : c 0 • u + c 1 • v = 0 := by simpa [Fin.sum_univ_two] using hc
    have hc0 : c 0 = 0 := by
      by_contra hnz
      have hk := congrArg (fun z ↦ (c 0)⁻¹ • z) h0
      rw [smul_zero, smul_add, smul_smul, inv_mul_cancel₀ hnz, one_smul, smul_smul] at hk
      rcases hz3_cases ((c 0)⁻¹ * c 1) with hk0 | hk0 | hk0 <;> rw [hk0] at hk
      · rw [zero_smul, add_zero] at hk; exact hu_ne hk
      · rw [one_smul] at hk; exact huv_ne hk
      · rw [neg_one_smul, ← sub_eq_add_neg] at hk; exact hu_sub_v_ne hk
    rw [hc0, zero_smul, zero_add] at h0
    have hc1 : c 1 = 0 := by
      by_contra hnz
      have hk := congrArg (fun z ↦ (c 1)⁻¹ • z) h0
      rw [smul_zero, smul_smul, inv_mul_cancel₀ hnz, one_smul] at hk
      exact hv_ne hk
    intro i; fin_cases i <;> assumption
  have hspan : Submodule.span (ZMod 3) ({u, v} : Set (ellMulQuot G 3)) = ⊤ := by
    rw [← (by ext z; simp [or_comm] : Set.range ![u, v] = ({u, v} : Set (ellMulQuot G 3)))]
    exact Submodule.eq_top_of_finrank_eq (by rw [finrank_span_eq_card hli, Fintype.card_fin, hdim3])
  rw [ellMulQuot_span_eq_top_iff_zmultiples u v] at hspan
  rw [eq_top_iff, ← hspan]
  refine sup_le (AddSubgroup.zmultiples_le.mpr ?_) (AddSubgroup.zmultiples_le.mpr ?_)
  · exact AddSubgroup.mem_map.mpr ⟨P_mod, AddSubgroup.subset_closure (Or.inl rfl), rfl⟩
  · exact AddSubgroup.mem_map.mpr ⟨Q_mod, AddSubgroup.subset_closure (Or.inr rfl), rfl⟩

private lemma cmCurve_154_zmod_gen (hp2 : (2 : ZMod p) ≠ 0) (h154 : (154 : ZMod p) ≠ 0)
    (hp3 : (3 : ZMod p) ≠ 0)
    (hp : p = 17 ∨ p = 37 ∨ p = 41)
    (h3P : p = 37 → ∃ hn3,
      (3 : ℕ) • (.some 242 2904 (zmod_nonsing_154_P hp2 h154) :
        (cmCurve.twistCurve (154 : ZMod p)).toAffine.Point) =
        .some ((27981736178 : ZMod p) / 2211169) 0 hn3) :
    let P_mod : (cmCurve.twistCurve (154 : ZMod p)).toAffine.Point :=
      .some 242 2904 (zmod_nonsing_154_P hp2 h154)
    let Q_mod : (cmCurve.twistCurve (154 : ZMod p)).toAffine.Point :=
      .some 350 5880 (zmod_nonsing_154_Q hp2 h154)
    AddSubgroup.closure {P_mod, Q_mod} = ⊤ := by
  intro P_mod Q_mod
  let d := Units.mk0 (154 : ZMod p) h154
  let G := (cmCurve.twistCurve (d : ZMod p)).toAffine.Point
  have _ : Finite G := rs_finite_twistPoint d
  have h_four_dvd_of_sq : ∀ {m n₁ : ℕ} (e : G ≃+ ZMod n₁ × ZMod m),
      n₁ = 2 → 2 ∣ m → IsSquare (154 : ZMod p) → IsSquare (308 : ZMod p) → 4 ∣ m := by
    intro m n₁ e hn1 hm2 hsq1 hsq2
    let T₁ : G := .some 154 0 (cmCurve_twist_nonsingular_T₁ hp2 h154)
    have hT₁_2G : ∃ R : G, (2 : ℕ) • R = T₁ := by
      change ∃ R : (cmCurve.twistCurve (154 : ZMod p)).toAffine.Point,
        (2 : ℕ) • R = .some 154 0 (cmCurve_twist_nonsingular_T₁ hp2 h154)
      rw [two_descent_cmCurve hp2 h154]
      exact ⟨hsq1, by rw [sub_self]; exact IsSquare.zero, by
        simpa [show (154 : ZMod p) + 154 = 308 by norm_num] using hsq2⟩
    rcases hT₁_2G with ⟨R, hR⟩
    have h4_dvd : 4 ∣ addOrderOf R := by
      have hR2 : (2 : ℕ) • R ≠ 0 := fun h0 ↦ by rw [h0] at hR; dsimp only [T₁] at hR; cases hR
      have hR4 : (4 : ℕ) • R = 0 := by
        rw [show (4 : ℕ) • R = (2 : ℕ) • ((2 : ℕ) • R) by rw [← mul_nsmul], hR]
        exact (cmCurve_twist_twoTorsion_iff hp2 h154 T₁).mpr (Or.inr (Or.inr (Or.inl rfl)))
      have hdvd4 := addOrderOf_dvd_iff_nsmul_eq_zero.mpr hR4
      have hndvd2 : ¬ addOrderOf R ∣ 2 := fun h ↦ hR2 (addOrderOf_dvd_iff_nsmul_eq_zero.mp h)
      have hle := Nat.le_of_dvd (by norm_num) hdvd4
      interval_cases h : addOrderOf R <;> simp_all
    have hmR : m • R = 0 := by
      apply e.injective; rw [map_nsmul, map_zero]
      obtain ⟨u, v⟩ := e R
      ext
      · change m • u = 0
        subst hn1
        rw [nsmul_eq_mul, (ZMod.natCast_eq_zero_iff m 2).mpr hm2, zero_mul]
      · simp [nsmul_eq_mul]
    exact h4_dvd.trans (addOrderOf_dvd_iff_nsmul_eq_zero.mpr hmR)
  rcases hp with rfl | rfl | rfl
  · obtain ⟨a, b, _, hb_pos, ⟨kb, rfl⟩, hab, hstruc⟩ :=
      cmCurve_mod_4_eq_1_structure (p := 17) (by decide)
    have hkb : kb = 2 := by
      have h17 : a ^ 2 + (kb + kb) ^ 2 = 17 := by exact_mod_cast hab
      have : 0 ≤ kb := by omega
      have : kb ≤ 2 := by nlinarith
      have ha_lo : -4 ≤ a := by nlinarith
      have ha_hi : a ≤ 4 := by nlinarith
      interval_cases kb <;> interval_cases a <;> first | rfl | norm_num at h17
    have ha_sq : a = 1 ∨ a = -1 := by
      have h17 : a ^ 2 + (kb + kb) ^ 2 = 17 := by exact_mod_cast hab
      rw [hkb] at h17
      rcases mul_eq_zero.mp (show (a - 1) * (a + 1) = 0 by linear_combination h17) with h | h <;>
        [left; right] <;> omega
    obtain ⟨n₁, n₂, _, _, ⟨e17⟩, hcard17⟩ := hstruc d
    have hcard_disj : Nat.card G = 16 ∨ Nat.card G = 20 := by
      rcases hcard17 with ⟨h1, _⟩ | ⟨h1, _⟩ <;> rcases ha_sq with rfl | rfl <;>
        [left; right; right; left] <;> simpa using h1
    have hcard_16 : Nat.card G = 16 := hcard_disj.resolve_right fun h20 ↦ by
      have hn1_n2 : n₁ = 2 := by
        rcases hcard17 with ⟨h1, hn⟩ | ⟨h1, hn⟩ <;> rcases ha_sq with rfl | rfl <;> rw [hkb] at hn
        · exfalso; change Nat.card G = _ at h1; rw [h20] at h1; norm_num at h1
        · norm_num at hn; exact hn
        · norm_num at hn; exact hn
        · exfalso; change Nat.card G = _ at h1; rw [h20] at h1; norm_num at h1
      have hn2_10 : n₂ = 10 := by
        have h20' : n₁ * n₂ = 20 := by
          rw [← h20, Nat.card_congr e17.toEquiv, Nat.card_prod, Nat.card_zmod, Nat.card_zmod]
        rw [hn1_n2] at h20'; omega
      subst hn2_10
      exact absurd (h_four_dvd_of_sq e17 hn1_n2 (by decide) ⟨1, (by rfl)⟩ ⟨6, (by rfl)⟩) (by decide)
    suffices htop : AddSubgroup.closure ({P_mod, Q_mod} : Set G) = ⊤ from htop
    rw [addSubgroup_eq_top_iff_quot_eq_top]
    intro ℓ hℓ_prime hℓ_dvd
    rw [hcard_16] at hℓ_dvd
    have hℓ2 : ℓ = 2 := (Nat.dvd_prime Nat.prime_two).mp
      (hℓ_prime.dvd_of_dvd_pow (show ℓ ∣ 2 ^ 4 from hℓ_dvd)) |>.resolve_left hℓ_prime.ne_one
    subst hℓ2
    exact cmCurve_154_zmod_two_gen hp2 h154 hp3 (by decide)
      (Or.inr (by
        rw [show (242 - 154 : ZMod 17) = ((3 : ℤ) : ZMod 17) by rfl]
        exact zmod_not_isSquare_of_mod_pow (by decide) 3 (by norm_num)))
      (by
        rw [show (350 : ZMod 17) = ((10 : ℤ) : ZMod 17) by rfl]
        exact zmod_not_isSquare_of_mod_pow (by decide) 10 (by norm_num))
      (Or.inl (by
        rw [show (13552 : ZMod 17) = ((3 : ℤ) : ZMod 17) by rfl]
        exact zmod_not_isSquare_of_mod_pow (by decide) 3 (by norm_num)))
  · obtain ⟨hn3, h3P_mod⟩ := h3P rfl
    obtain ⟨a, b, _, hb_pos, ⟨kb, rfl⟩, hab, hstruc⟩ :=
      cmCurve_mod_4_eq_1_structure (p := 37) (by decide)
    have hkb : kb = 3 := by
      have h37 : a ^ 2 + (kb + kb) ^ 2 = 37 := by exact_mod_cast hab
      have : 0 ≤ kb := by omega
      have : kb ≤ 3 := by nlinarith
      have ha_lo : -6 ≤ a := by nlinarith
      have ha_hi : a ≤ 6 := by nlinarith
      interval_cases kb <;> interval_cases a <;> first | rfl | norm_num at h37
    have ha_sq : a = 1 ∨ a = -1 := by
      have h37 : a ^ 2 + (kb + kb) ^ 2 = 37 := by exact_mod_cast hab
      rw [hkb] at h37
      rcases mul_eq_zero.mp (show (a - 1) * (a + 1) = 0 by linear_combination h37) with h | h <;>
        [left; right] <;> omega
    obtain ⟨n₁, n₂, hn₁, hdvd₁₂, ⟨e37⟩, hcard37⟩ := hstruc d
    have h6_dvd : 6 ∣ Nat.card G := by
      have h3ne : (3 : ℕ) • P_mod ≠ 0 := by rw [h3P_mod]; intro h0; cases h0
      have h6eq : (6 : ℕ) • P_mod = 0 := by
        rw [show (6 : ℕ) • P_mod = (2 : ℕ) • ((3 : ℕ) • P_mod) by rw [← mul_nsmul], h3P_mod, two_nsmul]
        exact Point.add_self_of_Y_eq (by simp [WeierstrassCurve.Affine.negY, cmCurve, EllipticModelℤ.twistCurve])
      have h2ne : (2 : ℕ) • P_mod ≠ 0 := fun h0 ↦ by
        have hy0 : (2904 : ZMod 37) = 0 := by
          rcases (cmCurve_twist_twoTorsion_iff hp2 h154 P_mod).mp h0 with h | h | h | h
          · dsimp only [P_mod] at h; cases h
          · exact (Point.some.inj h).2
          · exact (Point.some.inj h).2
          · exact (Point.some.inj h).2
        exact mt (ZMod.natCast_eq_zero_iff 2904 37).mp (by norm_num) hy0
      have hd6 : addOrderOf P_mod ∣ 6 := addOrderOf_dvd_iff_nsmul_eq_zero.mpr h6eq
      have hnd2 : ¬ addOrderOf P_mod ∣ 2 := fun h ↦ h2ne (addOrderOf_dvd_iff_nsmul_eq_zero.mp h)
      have hnd3 : ¬ addOrderOf P_mod ∣ 3 := fun h ↦ h3ne (addOrderOf_dvd_iff_nsmul_eq_zero.mp h)
      have hle := Nat.le_of_dvd (by norm_num) hd6
      have hord : addOrderOf P_mod = 6 := by interval_cases h : addOrderOf P_mod <;> simp_all
      exact hord ▸ addOrderOf_dvd_natCard P_mod
    have hcard_disj : Nat.card G = 36 ∨ Nat.card G = 40 := by
      rcases hcard37 with ⟨h1, _⟩ | ⟨h1, _⟩ <;> rcases ha_sq with rfl | rfl <;>
        [left; right; right; left] <;> simpa using h1
    have hcard_36 : Nat.card G = 36 := hcard_disj.resolve_right fun h40 ↦ by
      change Nat.card G = 40 at h40; rw [h40] at h6_dvd; omega
    have hn1_6 : n₁ = 6 := by
      rcases hcard37 with ⟨h1, hn⟩ | ⟨h1, hn⟩ <;> rcases ha_sq with rfl | rfl <;> rw [hkb] at hn
      · norm_num at hn; exact hn
      · exfalso; change Nat.card G = _ at h1; rw [hcard_36] at h1; norm_num at h1
      · exfalso; change Nat.card G = _ at h1; rw [hcard_36] at h1; norm_num at h1
      · norm_num at hn; exact hn
    have hn2_6 : n₂ = 6 := by
      have h36 : n₁ * n₂ = 36 := by
        rw [← hcard_36, Nat.card_congr e37.toEquiv, Nat.card_prod, Nat.card_zmod, Nat.card_zmod]
      rw [hn1_6] at h36; omega
    have hexp6 : ∀ x : G, (6 : ℕ) • x = 0 := fun x ↦ by
      apply e37.injective; rw [map_nsmul, map_zero]
      obtain ⟨u, v⟩ := e37 x
      ext
      · change 6 • u = 0; rw [nsmul_eq_mul, ← hn1_6, ZMod.natCast_self, zero_mul]
      · change 6 • v = 0; rw [nsmul_eq_mul, ← hn2_6, ZMod.natCast_self, zero_mul]
    suffices htop : AddSubgroup.closure ({P_mod, Q_mod} : Set G) = ⊤ from htop
    rw [addSubgroup_eq_top_iff_quot_eq_top]
    intro ℓ hℓ_prime hℓ_dvd
    rw [hcard_36] at hℓ_dvd
    have hℓ_cases : ℓ = 2 ∨ ℓ = 3 := by
      rcases hℓ_prime.dvd_mul.mp (show ℓ ∣ 2 ^ 2 * 3 ^ 2 by simpa using hℓ_dvd) with h4 | h9
      · left; exact (Nat.dvd_prime Nat.prime_two).mp (hℓ_prime.dvd_of_dvd_pow h4) |>.resolve_left hℓ_prime.ne_one
      · right; exact (Nat.dvd_prime (by decide : Nat.Prime 3)).mp (hℓ_prime.dvd_of_dvd_pow h9) |>.resolve_left hℓ_prime.ne_one
    rcases hℓ_cases with rfl | rfl
    · exact cmCurve_154_zmod_two_gen hp2 h154 hp3 (by decide)
        (Or.inl (by
          rw [show (242 : ZMod 37) = ((20 : ℤ) : ZMod 37) by rfl]
          exact zmod_not_isSquare_of_mod_pow (by decide) 20 (by norm_num)))
        (by
          rw [show (350 : ZMod 37) = ((17 : ℤ) : ZMod 37) by rfl]
          exact zmod_not_isSquare_of_mod_pow (by decide) 17 (by norm_num))
        (Or.inr (by
          rw [show (26026 : ZMod 37) = ((15 : ℤ) : ZMod 37) by rfl]
          exact zmod_not_isSquare_of_mod_pow (by decide) 15 (by norm_num)))
    · exact cmCurve_154_zmod_three_gen hp2 h154 hp3 hn₁ hdvd₁₂ e37 hcard_36 hn1_6 hexp6
        (mt (ZMod.natCast_eq_zero_iff 2904 37).mp (by norm_num))
        (mt (ZMod.natCast_eq_zero_iff 5880 37).mp (by norm_num))
        (div_ne_zero (neg_ne_zero.mpr (mt (ZMod.natCast_eq_zero_iff 616616 37).mp (by norm_num)))
          (mt (ZMod.natCast_eq_zero_iff 729 37).mp (by norm_num)))
        (div_ne_zero (mt (ZMod.natCast_eq_zero_iff 12616912 37).mp (by norm_num))
          (mt (ZMod.natCast_eq_zero_iff 27 37).mp (by norm_num)))
  · obtain ⟨a, b, _, hb_pos, ⟨kb, rfl⟩, hab, hstruc⟩ :=
      cmCurve_mod_4_eq_1_structure (p := 41) (by decide)
    have hkb : kb = 2 := by
      have h41 : a ^ 2 + (kb + kb) ^ 2 = 41 := by exact_mod_cast hab
      have : 0 ≤ kb := by omega
      have : kb ≤ 3 := by nlinarith
      have ha_lo : -6 ≤ a := by nlinarith
      have ha_hi : a ≤ 6 := by nlinarith
      interval_cases kb <;> interval_cases a <;> first | rfl | norm_num at h41
    have ha_sq : a = 5 ∨ a = -5 := by
      have h41 : a ^ 2 + (kb + kb) ^ 2 = 41 := by exact_mod_cast hab
      rw [hkb] at h41
      rcases mul_eq_zero.mp (show (a - 5) * (a + 5) = 0 by linear_combination h41) with h | h <;>
        [left; right] <;> omega
    obtain ⟨n₁, n₂, _, _, ⟨e41⟩, hcard41⟩ := hstruc d
    have hcard_disj : Nat.card G = 32 ∨ Nat.card G = 52 := by
      rcases hcard41 with ⟨h1, _⟩ | ⟨h1, _⟩ <;> rcases ha_sq with rfl | rfl <;>
        [left; right; right; left] <;> simpa using h1
    have hcard_32 : Nat.card G = 32 := hcard_disj.resolve_right fun h52 ↦ by
      have hn1_n2 : n₁ = 2 := by
        rcases hcard41 with ⟨h1, hn⟩ | ⟨h1, hn⟩ <;> rcases ha_sq with rfl | rfl <;> rw [hkb] at hn
        · exfalso; change Nat.card G = _ at h1; rw [h52] at h1; norm_num at h1
        · norm_num at hn; exact hn
        · norm_num at hn; exact hn
        · exfalso; change Nat.card G = _ at h1; rw [h52] at h1; norm_num at h1
      have hn2_26 : n₂ = 26 := by
        have h52' : n₁ * n₂ = 52 := by
          rw [← h52, Nat.card_congr e41.toEquiv, Nat.card_prod, Nat.card_zmod, Nat.card_zmod]
        rw [hn1_n2] at h52'; omega
      subst hn2_26
      exact absurd (h_four_dvd_of_sq e41 hn1_n2 (by decide) ⟨20, (by rfl)⟩ ⟨12, (by rfl)⟩) (by decide)
    suffices htop : AddSubgroup.closure ({P_mod, Q_mod} : Set G) = ⊤ from htop
    rw [addSubgroup_eq_top_iff_quot_eq_top]
    intro ℓ hℓ_prime hℓ_dvd
    rw [hcard_32] at hℓ_dvd
    have hℓ2 : ℓ = 2 := (Nat.dvd_prime Nat.prime_two).mp
      (hℓ_prime.dvd_of_dvd_pow (show ℓ ∣ 2 ^ 5 from hℓ_dvd)) |>.resolve_left hℓ_prime.ne_one
    subst hℓ2
    exact cmCurve_154_zmod_two_gen hp2 h154 hp3 (by decide)
      (Or.inr (by
        rw [show (242 - 154 : ZMod 41) = ((6 : ℤ) : ZMod 41) by rfl]
        exact zmod_not_isSquare_of_mod_pow (by decide) 6 (by norm_num)))
      (by
        rw [show (350 : ZMod 41) = ((22 : ℤ) : ZMod 41) by rfl]
        exact zmod_not_isSquare_of_mod_pow (by decide) 22 (by norm_num))
      (Or.inl (by
        rw [show (13552 : ZMod 41) = ((22 : ℤ) : ZMod 41) by rfl]
        exact zmod_not_isSquare_of_mod_pow (by decide) 22 (by norm_num)))

end ZMod154AddSub

end ZMod154Points

end ZMod154Helpers

section PadicDensity154

variable {p : ℕ} [hp_fact : Fact p.Prime]

private lemma cmCurve_dense_154
    (hp_exc : p = 17 ∨ p = 37 ∨ p = 41)
    (d : ℚ_[p]) (hd : d ≠ 0) (hdv : d.valuation = 0)
    (hsq_d : (p = 17 ∧ IsSquare (padicUnitMod d hd hdv)) ∨
             (p = 37 ∧ IsSquare (padicUnitMod d hd hdv / 2)) ∨
             (p = 41 ∧ IsSquare (padicUnitMod d hd hdv))) :
    ∃ D : ℚ, D ≠ 0 ∧ IsSquare (d / (D : ℚ_[p])) ∧ IsPadicDenseTwist cmCurve p D := by
  have hp2 : p ≠ 2 := by rcases hp_exc with rfl | rfl | rfl <;> decide
  have hp_gt3 : 3 < p := by rcases hp_exc with rfl | rfl | rfl <;> decide
  have hp_ndvd_154 : ¬ (p : ℤ) ∣ 154 := by rcases hp_exc with rfl | rfl | rfl <;> decide
  have h2_zp : (2 : ZMod p) ≠ 0 := two_ne_zero_zmod (by omega)
  have h3_zp : (3 : ZMod p) ≠ 0 := zmod_three_ne_zero hp_gt3
  have h154_zp : (154 : ZMod p) ≠ 0 :=
    mt (ZMod.natCast_eq_zero_iff 154 p).mp (by exact_mod_cast hp_ndvd_154)
  have hsq_154_zmod : IsSquare (padicUnitMod d hd hdv / ((154 : ℤ) : ZMod p)) := by
    rcases hsq_d with ⟨rfl, ⟨r, hr⟩⟩ | ⟨rfl, ⟨r, hr⟩⟩ | ⟨rfl, ⟨r, hr⟩⟩
    · refine ⟨r * 1, ?_⟩
      rw [show ((154 : ℤ) : ZMod 17) = 1 by rfl, div_one, hr]; ring
    · refine ⟨r * 5, ?_⟩
      have h2_154 : (2 : ZMod 37) / ((154 : ℤ) : ZMod 37) = 5 * 5 :=
        div_eq_of_eq_mul (mt (ZMod.intCast_zmod_eq_zero_iff_dvd 154 37).mp (by norm_num)) rfl
      calc padicUnitMod d hd hdv / ((154 : ℤ) : ZMod 37)
          = (padicUnitMod d hd hdv / 2) * ((2 : ZMod 37) / ((154 : ℤ) : ZMod 37)) := by
            field_simp [h2_zp]
        _ = (r * 5) * (r * 5) := by rw [hr, h2_154]; ring
    · refine ⟨r * 2, ?_⟩
      have hinv : (((154 : ℤ) : ZMod 41))⁻¹ = 2 * 2 := inv_eq_of_mul_eq_one_right rfl
      calc padicUnitMod d hd hdv / ((154 : ℤ) : ZMod 41)
          = (r * r) * (((154 : ℤ) : ZMod 41))⁻¹ := by rw [hr, div_eq_mul_inv]
        _ = (r * 2) * (r * 2) := by rw [hinv]; ring
  refine ⟨154, by norm_num, padic_isSquare_of_toZMod hp2 hd hdv hp_ndvd_154 hsq_154_zmod, ?_⟩
  let d₁ : ℤ_[p] := ((154 : ℤ) : ℤ_[p])
  let W : WeierstrassCurve ℤ_[p] := cmCurve.twistCurve d₁
  have hgood : cmCurve.HasGoodReductionAt p := cmCurve_hasGoodReductionAt hp_fact.out (by omega)
  have hd₁_zmod : d₁.toZMod ≠ 0 := by
    rw [show d₁.toZMod = ((154 : ℤ) : ZMod p) from map_intCast _ 154]; simpa using h154_zp
  have _ : (W.map PadicInt.toZMod).IsElliptic := by
    rw [twistCurve_map_toZMod_eq]; exact cmCurve.isElliptic_twist_zmod hgood (by simpa [d₁] using hd₁_zmod)
  have _ : (W ⁄ ℚ_[p]).IsElliptic := isElliptic_padic_of_isElliptic_map_toZMod W
  have hd1_qp : (d₁ : ℚ_[p]) = 154 := by dsimp only [d₁]; rw [PadicInt.coe_intCast]; norm_num
  have hW_rat : ((cmCurve.twistCurve (154 : ℚ)) ⁄ ℚ_[p]) = (W ⁄ ℚ_[p]) := by
    ext <;> simp [cmCurve, EllipticModelℤ.twistCurve, W, hd1_qp]
  have hW_zmod : (W.map PadicInt.toZMod) = cmCurve.twistCurve (154 : ZMod p) := by
    rw [twistCurve_map_toZMod_eq]; congr 1; exact map_ofNat _ 154
  have h154_q : (154 : ℚ) ≠ 0 := by norm_num
  have _ : (cmCurve.twistCurve (154 : ℚ)).IsElliptic := cmCurve.isElliptic_twist_of_charZero h154_q
  have hns_P_Q : (cmCurve.twistCurve (154 : ℚ)).toAffine.Nonsingular 242 2904 :=
    (cmCurve_twist_nonsingular_iff (by norm_num) h154_q 242 2904).mpr (by norm_num)
  have hns_Q_Q : (cmCurve.twistCurve (154 : ℚ)).toAffine.Nonsingular 350 5880 :=
    (cmCurve_twist_nonsingular_iff (by norm_num) h154_q 350 5880).mpr (by norm_num)
  let P_rat : (cmCurve.twistCurve (154 : ℚ)).toAffine.Point := .some 242 2904 hns_P_Q
  let Q_rat : (cmCurve.twistCurve (154 : ℚ)).toAffine.Point := .some 350 5880 hns_Q_Q
  obtain ⟨h2P_rat, h3P_rat⟩ := cmCurve_154_rat_points
  let toWQp : (cmCurve.twistCurve (154 : ℚ)).toAffine.Point →+ (W ⁄ ℚ_[p]).toAffine.Point :=
    (AddEquiv.cast (M := fun V : WeierstrassCurve ℚ_[p] ↦ V.toAffine.Point) hW_rat).toAddMonoidHom.comp
      (Point.baseChange (W' := cmCurve.twistCurve (154 : ℚ)) ℚ ℚ_[p] :
        (cmCurve.twistCurve (154 : ℚ)).toAffine.Point →+
          ((cmCurve.twistCurve (154 : ℚ)) ⁄ ℚ_[p]).toAffine.Point)
  let P_Qp := toWQp P_rat
  let Q_Qp := toWQp Q_rat
  have hbc_dense_of_sub :
      Dense ((AddSubgroup.zmultiples P_Qp ⊔ AddSubgroup.zmultiples Q_Qp :
        AddSubgroup (W ⁄ ℚ_[p]).toAffine.Point) : Set (W ⁄ ℚ_[p]).toAffine.Point) →
      IsPadicDenseTwist cmCurve p 154 := fun hsub ↦ by
    have hsub_range : (AddSubgroup.zmultiples P_Qp ⊔ AddSubgroup.zmultiples Q_Qp :
        AddSubgroup (W ⁄ ℚ_[p]).toAffine.Point) ≤ AddMonoidHom.range toWQp :=
      sup_le (AddSubgroup.zmultiples_le.mpr ⟨P_rat, rfl⟩) (AddSubgroup.zmultiples_le.mpr ⟨Q_rat, rfl⟩)
    have hrange_W : Dense (Set.range toWQp) := hsub.mono (SetLike.coe_subset_coe.mpr hsub_range)
    let eCast := pointContinuousAddEquivOfEq hW_rat
    have himg : Set.range (Point.baseChange (W' := cmCurve.twistCurve (154 : ℚ)) ℚ ℚ_[p]) =
        eCast.symm '' Set.range toWQp := by
      ext x; simp only [Set.mem_range, Set.mem_image]
      constructor
      · rintro ⟨q, rfl⟩
        exact ⟨toWQp q, ⟨q, rfl⟩,
          (congrArg eCast.symm (pointContinuousAddEquivOfEq_apply hW_rat _).symm).trans
            (eCast.symm_apply_apply _)⟩
      · rintro ⟨y, ⟨q, rfl⟩, rfl⟩
        exact ⟨q,
          ((congrArg eCast.symm (pointContinuousAddEquivOfEq_apply hW_rat _).symm).trans
            (eCast.symm_apply_apply _)).symm⟩
    change Dense (Set.range (Point.baseChange (W' := cmCurve.twistCurve (154 : ℚ)) ℚ ℚ_[p]))
    rw [himg, dense_iff_inter_open]
    intro U hU hUne
    obtain ⟨_, hyU, q, rfl⟩ := dense_iff_inter_open.mp hrange_W (eCast.symm ⁻¹' U)
      (hU.preimage eCast.symm.continuous) (let ⟨u, hu⟩ := hUne; ⟨eCast u, by simpa using hu⟩)
    exact ⟨eCast.symm (toWQp q), hyU, Set.mem_image_of_mem _ ⟨q, rfl⟩⟩
  apply hbc_dense_of_sub
  let P_mod : (cmCurve.twistCurve (154 : ZMod p)).toAffine.Point :=
    .some 242 2904 (zmod_nonsing_154_P h2_zp h154_zp)
  let Q_mod : (cmCurve.twistCurve (154 : ZMod p)).toAffine.Point :=
    .some 350 5880 (zmod_nonsing_154_Q h2_zp h154_zp)
  let redTo154 : (W ⁄ ℚ_[p]).toAffine.Point →+ (cmCurve.twistCurve (154 : ZMod p)).toAffine.Point :=
    (AddEquiv.cast (M := fun V : WeierstrassCurve (ZMod p) ↦ V.toAffine.Point) hW_zmod).toAddMonoidHom.comp
      (padicReductionHom W)
  have h_red_rat : ∀ (x y : ℚ) (hn : (cmCurve.twistCurve (154 : ℚ)).toAffine.Nonsingular x y)
      (xz yz : ℤ_[p]) (hx : (xz : ℚ_[p]) = (x : ℚ_[p])) (hy : (yz : ℚ_[p]) = (y : ℚ_[p]))
      (hmod : (cmCurve.twistCurve (154 : ZMod p)).toAffine.Nonsingular xz.toZMod yz.toZMod),
      redTo154 (toWQp (.some x y hn)) = .some xz.toZMod yz.toZMod hmod := by
    intro x y hn xz yz hx hy hmod
    have hns_bc : ((cmCurve.twistCurve (154 : ℚ)) ⁄ ℚ_[p]).toAffine.Nonsingular
        (xz : ℚ_[p]) (yz : ℚ_[p]) := by
      have h2' := (WeierstrassCurve.Affine.map_nonsingular (cmCurve.twistCurve (154 : ℚ)).toAffine
        (algebraMap ℚ ℚ_[p]).injective x y).mpr hn
      have hx' : (algebraMap ℚ ℚ_[p]) x = (xz : ℚ_[p]) := (map_ratCast _ x).trans hx.symm
      have hy' : (algebraMap ℚ ℚ_[p]) y = (yz : ℚ_[p]) := (map_ratCast _ y).trans hy.symm
      rwa [hx', hy'] at h2'
    have hns_Qp : (W ⁄ ℚ_[p]).toAffine.Nonsingular (xz : ℚ_[p]) (yz : ℚ_[p]) :=
      congrArg WeierstrassCurve.toAffine hW_rat ▸ hns_bc
    have hto : toWQp (.some x y hn) = .some (xz : ℚ_[p]) (yz : ℚ_[p]) hns_Qp :=
      (congrArg (AddEquiv.cast (M := fun V : WeierstrassCurve ℚ_[p] ↦ V.toAffine.Point) hW_rat)
        (point_baseChange_rat_padic_some hn hx.symm hy.symm hns_bc)).trans
        (point_addEquiv_cast_some hW_rat hns_bc)
    dsimp only [redTo154, AddMonoidHom.comp_apply, AddEquiv.coe_toAddMonoidHom]
    rw [hto]
    change AddEquiv.cast (M := fun V : WeierstrassCurve (ZMod p) ↦ V.toAffine.Point) hW_zmod
      (padicReductionFun W (.some (xz : ℚ_[p]) (yz : ℚ_[p]) hns_Qp)) = .some xz.toZMod yz.toZMod hmod
    rw [padicReductionFun_some_integral W xz yz hns_Qp, zmod_point_cast_some hW_zmod _ hmod]
  have hP_red : redTo154 P_Qp = P_mod := by
    have h1 := h_red_rat 242 2904 hns_P_Q ((242 : ℤ) : ℤ_[p]) ((2904 : ℤ) : ℤ_[p])
      (by push_cast; rfl) (by push_cast; rfl)
      (by rw [map_intCast, map_intCast]; simpa using zmod_nonsing_154_P h2_zp h154_zp)
    rw [show P_Qp = toWQp (.some 242 2904 hns_P_Q) from rfl, h1]
    dsimp only [P_mod]; congr 1 <;> (rw [map_intCast]; simp)
  have hQ_red : redTo154 Q_Qp = Q_mod := by
    have h1 := h_red_rat 350 5880 hns_Q_Q ((350 : ℤ) : ℤ_[p]) ((5880 : ℤ) : ℤ_[p])
      (by push_cast; rfl) (by push_cast; rfl)
      (by rw [map_intCast, map_intCast]; simpa using zmod_nonsing_154_Q h2_zp h154_zp)
    rw [show Q_Qp = toWQp (.some 350 5880 hns_Q_Q) from rfl, h1]
    dsimp only [Q_mod]; congr 1 <;> (rw [map_intCast]; simp)
  have ha1_W : W.a₁ = 0 := by simp [W, cmCurve, EllipticModelℤ.twistCurve]
  have ha2_W : W.a₂ = 0 := by simp [W, cmCurve, EllipticModelℤ.twistCurve]
  have ha3_W : W.a₃ = 0 := by simp [W, cmCurve, EllipticModelℤ.twistCurve]
  have ha4_W : W.a₄ = -(154 : ℤ_[p]) ^ 2 := by simp [W, cmCurve, EllipticModelℤ.twistCurve, d₁]
  have hker_dense_helper : ∀ (x y y₁ : ℤ_[p])
      (hns : (W ⁄ ℚ_[p]).toAffine.Nonsingular (x : ℚ_[p]) (y : ℚ_[p])),
      y = (p : ℤ_[p]) * y₁ → IsUnit y₁ → IsUnit (3 * x ^ 2 + W.a₄) → ∀ {N : ℕ},
      N • P_Qp = (2 : ℕ) • (.some (x : ℚ_[p]) (y : ℚ_[p]) hns) →
      ∃ hmem : N • P_Qp ∈ kerReductionPadic W,
        Dense (Set.range (fun n : ℤ ↦ n • (⟨N • P_Qp, hmem⟩ : kerReductionPadic W))) := by
    intro x y y₁ hns hy_eq hy₁_u hdx_u N hNP
    obtain ⟨hmem2, hne0⟩ := ker_two_smul_approx_of_y_lt_one hp2 W ha1_W ha2_W ha3_W hns hy_eq hy₁_u hdx_u
    have hmem : N • P_Qp ∈ kerReductionPadic W := hNP.symm ▸ hmem2
    refine ⟨hmem, ?_⟩
    let e_fg := formalGroupAddEquivPadic hp2 W
    let u_fg : ℤ_[p] := e_fg ⟨N • P_Qp, hmem⟩
    have hu_unit : IsUnit u_fg := by
      rw [← not_not (a := IsUnit u_fg), ← padicInt_toZMod_eq_zero_iff]
      have heq : (⟨N • P_Qp, hmem⟩ : kerReductionPadic W) =
          ⟨(2 : ℕ) • (.some (x : ℚ_[p]) (y : ℚ_[p]) hns), hmem2⟩ := Subtype.ext hNP
      simpa [u_fg, e_fg, heq] using hne0
    have hd_z : Dense (Set.range (fun n : ℤ ↦ n • u_fg)) :=
      (dense_range_zsmul_padicInt_iff u_fg).mpr hu_unit
    have himg : Set.range (fun n : ℤ ↦ n • (⟨N • P_Qp, hmem⟩ : kerReductionPadic W)) =
        e_fg.symm '' Set.range (fun n : ℤ ↦ n • u_fg) := by
      ext z; simp only [Set.mem_range, Set.mem_image]
      exact ⟨fun ⟨n, hn⟩ ↦ ⟨n • u_fg, ⟨n, rfl⟩, by rw [← map_zsmul, e_fg.symm_apply_apply, hn]⟩,
        fun ⟨_, ⟨n, rfl⟩, hz⟩ ↦ ⟨n, by rw [← map_zsmul, e_fg.symm_apply_apply] at hz; exact hz⟩⟩
    rw [himg, dense_iff_inter_open]
    intro U hU hUne
    obtain ⟨_, hyU, n, rfl⟩ := dense_iff_inter_open.mp hd_z (e_fg.symm ⁻¹' U)
      (hU.preimage e_fg.symm.continuous) (let ⟨u, hu⟩ := hUne; ⟨e_fg u, by simpa using hu⟩)
    exact ⟨e_fg.symm (n • u_fg), hyU, Set.mem_image_of_mem _ ⟨n, rfl⟩⟩
  have hlift : ∀ (k : ℕ) {x_q y_q : ℚ}
      {hns_q : (cmCurve.twistCurve (154 : ℚ)).toAffine.Nonsingular x_q y_q},
      k • P_rat = .some x_q y_q hns_q →
      ∀ (ax bx ay₁ by_ : ℤ), ¬ (p : ℤ) ∣ bx → ¬ (p : ℤ) ∣ by_ → ¬ (p : ℤ) ∣ ay₁ →
      x_q = (ax : ℚ) / bx → y_q = ((p : ℤ) * ay₁ : ℤ) / by_ →
      ¬ (p : ℤ) ∣ 3 * ax ^ 2 - 154 ^ 2 * bx ^ 2 →
      ∃ hmem : (2 * k) • P_Qp ∈ kerReductionPadic W,
        Dense (Set.range (fun n : ℤ ↦ n • (⟨(2 * k) • P_Qp, hmem⟩ : kerReductionPadic W))) ∧
        ∃ hn_mod, k • P_mod = .some ((ax : ZMod p) / bx) 0 hn_mod := by
    intro k x_q y_q hns_q hk_rat ax bx ay₁ by_ hbx hby hay1 hx_eq hy_eq hdx
    have hbx_u : IsUnit (bx : ℤ_[p]) := PadicInt.isUnit_intCast_iff.mpr hbx
    have hby_u : IsUnit (by_ : ℤ_[p]) := PadicInt.isUnit_intCast_iff.mpr hby
    have hay1_u : IsUnit (ay₁ : ℤ_[p]) := PadicInt.isUnit_intCast_iff.mpr hay1
    let xℤ : ℤ_[p] := (ax : ℤ_[p]) * (hbx_u.unit⁻¹ : ℤ_[p]ˣ)
    let y₁ℤ : ℤ_[p] := (ay₁ : ℤ_[p]) * (hby_u.unit⁻¹ : ℤ_[p]ˣ)
    let yℤ : ℤ_[p] := (p : ℤ_[p]) * y₁ℤ
    have hdiv_coe : ∀ (a b : ℤ) (hb_u : IsUnit (b : ℤ_[p])),
        (((a : ℤ_[p]) * (hb_u.unit⁻¹ : ℤ_[p]ˣ) : ℤ_[p]) : ℚ_[p]) = (a : ℚ_[p]) / (b : ℚ_[p]) := by
      intro a b hb_u
      have hb_qp : (b : ℚ_[p]) ≠ 0 := fun h0 ↦ hb_u.ne_zero (Subtype.ext (by simpa using h0))
      have hmul : (b : ℤ_[p]) * ((hb_u.unit⁻¹ : ℤ_[p]ˣ) : ℤ_[p]) = 1 := hb_u.mul_val_inv
      have hmul_qp : (b : ℚ_[p]) * ((hb_u.unit⁻¹ : ℤ_[p]ˣ) : ℚ_[p]) = 1 := by
        simpa only [PadicInt.coe_mul, PadicInt.coe_intCast, PadicInt.coe_one] using
          congrArg (fun z : ℤ_[p] ↦ (z : ℚ_[p])) hmul
      rw [PadicInt.coe_mul, PadicInt.coe_intCast, ← inv_eq_of_mul_eq_one_right hmul_qp,
        div_eq_mul_inv]
    have hx_qp : (xℤ : ℚ_[p]) = (x_q : ℚ_[p]) := by
      rw [hdiv_coe ax bx hbx_u, hx_eq]; push_cast; rfl
    have hy_qp : (yℤ : ℚ_[p]) = (y_q : ℚ_[p]) := by
      dsimp only [yℤ]
      rw [PadicInt.coe_mul, PadicInt.coe_natCast, hdiv_coe ay₁ by_ hby_u, hy_eq]
      push_cast; ring
    have hns_bc : ((cmCurve.twistCurve (154 : ℚ)) ⁄ ℚ_[p]).toAffine.Nonsingular
        (xℤ : ℚ_[p]) (yℤ : ℚ_[p]) := by
      have h2' := (WeierstrassCurve.Affine.map_nonsingular (cmCurve.twistCurve (154 : ℚ)).toAffine
        (algebraMap ℚ ℚ_[p]).injective x_q y_q).mpr hns_q
      have hx' : (algebraMap ℚ ℚ_[p]) x_q = (xℤ : ℚ_[p]) := (map_ratCast _ x_q).trans hx_qp.symm
      have hy' : (algebraMap ℚ ℚ_[p]) y_q = (yℤ : ℚ_[p]) := (map_ratCast _ y_q).trans hy_qp.symm
      rwa [hx', hy'] at h2'
    have hns : (W ⁄ ℚ_[p]).toAffine.Nonsingular (xℤ : ℚ_[p]) (yℤ : ℚ_[p]) :=
      congrArg WeierstrassCurve.toAffine hW_rat ▸ hns_bc
    have hkP_Qp : k • P_Qp = .some (xℤ : ℚ_[p]) (yℤ : ℚ_[p]) hns := by
      rw [← toWQp.map_nsmul, hk_rat]
      exact (congrArg (AddEquiv.cast (M := fun V : WeierstrassCurve ℚ_[p] ↦ V.toAffine.Point) hW_rat)
        (point_baseChange_rat_padic_some hns_q hx_qp.symm hy_qp.symm hns_bc)).trans
        (point_addEquiv_cast_some hW_rat hns_bc)
    have h2kP : (2 * k) • P_Qp = (2 : ℕ) • (.some (xℤ : ℚ_[p]) (yℤ : ℚ_[p]) hns) := by
      rw [mul_comm 2 k, mul_nsmul, hkP_Qp]
    have hmul_zmod : (bx : ZMod p) * ((hbx_u.unit⁻¹ : ℤ_[p]ˣ) : ℤ_[p]).toZMod = 1 := by
      have h1 := congrArg PadicInt.toZMod hbx_u.mul_val_inv
      rwa [map_mul, map_one, map_intCast] at h1
    have hx_zmod : xℤ.toZMod = (ax : ZMod p) * (bx : ZMod p)⁻¹ := by
      simp only [xℤ, map_mul, map_intCast, inv_eq_of_mul_eq_one_right hmul_zmod]
    have hbx_nz : (bx : ZMod p) ≠ 0 := mt (ZMod.intCast_zmod_eq_zero_iff_dvd bx p).mp hbx
    have hdx_u : IsUnit (3 * xℤ ^ 2 + W.a₄) := by
      rw [← not_not (a := IsUnit _), ← padicInt_toZMod_eq_zero_iff]
      simp only [ha4_W, map_add, map_mul, map_ofNat, map_pow, map_neg, hx_zmod]
      intro h0
      have heq : ((3 * ax ^ 2 - 154 ^ 2 * bx ^ 2 : ℤ) : ZMod p) = 0 := by
        push_cast
        rw [show (23716 : ZMod p) = (154 : ZMod p) ^ 2 by norm_num]
        calc (3 : ZMod p) * (ax : ZMod p) ^ 2 - (154 : ZMod p) ^ 2 * (bx : ZMod p) ^ 2
            = (3 * ((ax : ZMod p) * (bx : ZMod p)⁻¹) ^ 2 + -(154 : ZMod p) ^ 2) * (bx : ZMod p) ^ 2 := by
              field_simp [hbx_nz]; ring
          _ = 0 := by rw [h0, zero_mul]
      exact hdx ((ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp heq)
    obtain ⟨hmem, hdense⟩ := hker_dense_helper xℤ yℤ y₁ℤ hns rfl (hay1_u.mul (Units.isUnit _)) hdx_u h2kP
    have heq := congrArg redTo154 hkP_Qp
    rw [map_nsmul, hP_red] at heq
    dsimp only [redTo154, AddMonoidHom.comp_apply, AddEquiv.coe_toAddMonoidHom] at heq
    change _ = AddEquiv.cast (M := fun V : WeierstrassCurve (ZMod p) ↦ V.toAffine.Point)
      hW_zmod (padicReductionFun W (.some (xℤ : ℚ_[p]) (yℤ : ℚ_[p]) hns)) at heq
    have hx_div : xℤ.toZMod = (ax : ZMod p) / (bx : ZMod p) := by
      rw [hx_zmod, div_eq_mul_inv]
    have hy_zero : yℤ.toZMod = 0 := by
      simp [yℤ, map_mul, map_natCast]
    obtain ⟨hnW, hred_pt⟩ : ∃ hnW,
        padicReductionFun W (.some (xℤ : ℚ_[p]) (yℤ : ℚ_[p]) hns) = .some xℤ.toZMod yℤ.toZMod hnW :=
      ⟨_, padicReductionFun_some_integral W xℤ yℤ hns⟩
    have hn0 : (cmCurve.twistCurve (154 : ZMod p)).toAffine.Nonsingular xℤ.toZMod yℤ.toZMod :=
      hW_zmod ▸ hnW
    rw [hred_pt, zmod_point_cast_some hW_zmod hnW hn0] at heq
    have hn_mod : (cmCurve.twistCurve (154 : ZMod p)).toAffine.Nonsingular ((ax : ZMod p) / bx) 0 := by
      rwa [← hx_div, ← hy_zero]
    refine ⟨hmem, hdense, hn_mod, ?_⟩
    rw [heq]; congr 1
  have hmain_cases : ∃ (N : ℕ) (hmem : N • P_Qp ∈ kerReductionPadic W),
      Dense (Set.range (fun n : ℤ ↦ n • (⟨N • P_Qp, hmem⟩ : kerReductionPadic W))) ∧
      AddSubgroup.zmultiples (padicReductionHom W P_Qp) ⊔
        (AddSubgroup.zmultiples Q_Qp).map (padicReductionHom W) = ⊤ := by
    have hred_eq_top_iff :
        (AddSubgroup.zmultiples (padicReductionHom W P_Qp) ⊔
          (AddSubgroup.zmultiples Q_Qp).map (padicReductionHom W) = ⊤) ↔
        AddSubgroup.closure {P_mod, Q_mod} = ⊤ := by
      let eW := AddEquiv.cast (M := fun V : WeierstrassCurve (ZMod p) ↦ V.toAffine.Point) hW_zmod
      have hmap_zm : ∀ {A B : Type} [AddCommGroup A] [AddCommGroup B] (f : A →+ B) (x : A),
          (AddSubgroup.zmultiples x).map f = AddSubgroup.zmultiples (f x) :=
        fun f x ↦ SetLike.ext fun y ↦ by
          simp only [AddSubgroup.mem_map, AddSubgroup.mem_zmultiples_iff]
          exact ⟨fun ⟨_, ⟨k, hk⟩, ha⟩ ↦ ⟨k, by rw [← ha, ← hk, map_zsmul]⟩,
            fun ⟨k, hk⟩ ↦ ⟨k • x, ⟨k, rfl⟩, by rw [map_zsmul, hk]⟩⟩
      have hmap_sup : (AddSubgroup.zmultiples (padicReductionHom W P_Qp) ⊔
            (AddSubgroup.zmultiples Q_Qp).map (padicReductionHom W)).map eW.toAddMonoidHom =
          AddSubgroup.closure {P_mod, Q_mod} := by
        rw [AddSubgroup.map_sup, hmap_zm eW.toAddMonoidHom, AddSubgroup.map_map,
          hmap_zm (eW.toAddMonoidHom.comp (padicReductionHom W))]
        change AddSubgroup.zmultiples (redTo154 P_Qp) ⊔ AddSubgroup.zmultiples (redTo154 Q_Qp) = _
        rw [hP_red, hQ_red, AddSubgroup.zmultiples_eq_closure, AddSubgroup.zmultiples_eq_closure,
          ← AddSubgroup.closure_union, Set.singleton_union]
      refine ⟨fun h ↦ by rw [← hmap_sup, h]; exact AddSubgroup.map_top_of_surjective _ eW.surjective,
        fun h ↦ by
          have h1 := congrArg (AddSubgroup.comap eW.toAddMonoidHom) h
          rwa [← hmap_sup, AddSubgroup.comap_map_eq_self_of_injective eW.injective,
            AddSubgroup.comap_top] at h1⟩
    rw [hred_eq_top_iff]
    rcases hp_exc with rfl | rfl | rfl
    · obtain ⟨hmem, hdense, _⟩ := hlift 2 h2P_rat 7225 36 (-23165) 216
        (by decide) (by decide) (by decide) rfl (by norm_num) (by decide)
      exact ⟨4, hmem, hdense, cmCurve_154_zmod_gen h2_zp h154_zp h3_zp (Or.inl rfl)
        (fun h ↦ by cases h)⟩
    · obtain ⟨hmem, hdense, h3P_mod⟩ := hlift 3 h3P_rat 27981736178 2211169 (-126496381320936) 3288008303
        (by decide) (by decide) (by decide) rfl (by norm_num) (by decide)
      exact ⟨6, hmem, hdense, cmCurve_154_zmod_gen h2_zp h154_zp h3_zp (Or.inr (Or.inl rfl))
        (fun _ ↦ h3P_mod)⟩
    · obtain ⟨hmem, hdense, _⟩ := hlift 2 h2P_rat 7225 36 (-9605) 216
        (by decide) (by decide) (by decide) rfl (by norm_num) (by decide)
      exact ⟨4, hmem, hdense, cmCurve_154_zmod_gen h2_zp h154_zp h3_zp (Or.inr (Or.inr rfl))
        (fun h ↦ by cases h)⟩
  rcases hmain_cases with ⟨N, hmem, hdense, hred⟩
  exact dense_of_nsmul_ker_dense_and_reduction_sup W hmem hdense (AddSubgroup.zmultiples Q_Qp) hred

private lemma normalizedFrac_one_div_36X3_eval_ne_zero
    (t : ZMod p) {rp rq : Polynomial ℤ} (hrp : rp = 1) (hrq : rq = 36 * X ^ 3)
    (R : NormalizedFrac rp rq) :
    (R.num.map (Int.castRingHom (ZMod p))).eval t ≠ 0 := by
  subst hrp; subst hrq
  have heq : C R.m * R.a₀ * (36 * X ^ 3) = C (R.n : ℤ) * R.b₀ := by simpa [one_mul] using R.heq
  have ha0_div : R.a₀.map (Int.castRingHom ℚ) ∣ R.b₀.map (Int.castRingHom ℚ) := by
    have hn_ne : (R.n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr R.hn_pos.ne'
    have hq := congrArg (Polynomial.map (Int.castRingHom ℚ)) heq
    simp only [Polynomial.map_mul, Polynomial.map_C, Polynomial.map_ofNat, Polynomial.map_pow,
      Polynomial.map_X] at hq
    exact (isUnit_C.mpr hn_ne.isUnit).dvd_mul_left.mp ⟨C (R.m : ℚ) * (36 * X ^ 3), by linear_combination hq.symm⟩
  have ha0_deg : R.a₀.natDegree = 0 := by
    rw [← Polynomial.natDegree_map_eq_of_injective (f := Int.castRingHom ℚ) Int.cast_injective R.a₀]
    exact Polynomial.natDegree_eq_zero_of_isUnit (R.hcop_ab.isUnit_of_dvd' dvd_rfl ha0_div)
  have ha0_C : R.a₀ = C (R.a₀.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero ha0_deg
  have ha0_pm1 : R.a₀.coeff 0 = 1 ∨ R.a₀.coeff 0 = -1 :=
    Int.isUnit_eq_one_or (R.ha₀_prim (R.a₀.coeff 0) ⟨1, by rw [mul_one, ← ha0_C]⟩)
  have hm_ne : R.m ≠ 0 := fun hm0 ↦ by
    rw [hm0, map_zero, zero_mul, zero_mul] at heq
    exact R.hb₀_ne ((mul_eq_zero.mp heq.symm).resolve_left (by simp [R.hn_pos.ne']))
  have hm_dvd_n : R.m.natAbs ∣ R.n := by
    have h36 : C (36 * R.m * R.a₀.coeff 0) * X ^ 3 = C (R.n : ℤ) * R.b₀ := by
      calc C (36 * R.m * R.a₀.coeff 0) * X ^ 3 = C R.m * C (R.a₀.coeff 0) * (36 * X ^ 3) := by
            simp only [map_mul, map_ofNat]; ring
        _ = C (R.n : ℤ) * R.b₀ := by rw [← ha0_C, heq]
    have hX3_dvd_b0 : X ^ 3 ∣ R.b₀ := by
      rw [Polynomial.X_pow_dvd_iff]; intro i hi
      have hc := congrArg (fun q : Polynomial ℤ ↦ q.coeff i) h36
      have h0 : (C (36 * R.m * R.a₀.coeff 0) * X ^ 3 : Polynomial ℤ).coeff i = 0 := by
        rw [coeff_C_mul, coeff_X_pow]; simp [show i ≠ 3 by omega]
      rw [h0, coeff_C_mul] at hc
      exact (mul_eq_zero.mp hc.symm).resolve_left (by exact_mod_cast R.hn_pos.ne')
    rcases hX3_dvd_b0 with ⟨q, hq⟩
    have heq_cancel : C (36 * R.m * R.a₀.coeff 0) = C (R.n : ℤ) * q :=
      sub_eq_zero.mp ((mul_eq_zero.mp (by
        calc (C (36 * R.m * R.a₀.coeff 0) - C (R.n : ℤ) * q) * X ^ 3
            = C (36 * R.m * R.a₀.coeff 0) * X ^ 3 - C (R.n : ℤ) * (X ^ 3 * q) := by ring
          _ = 0 := by rw [← hq, h36, sub_self])).resolve_right (pow_ne_zero 3 X_ne_zero))
    have hcoeff0 := congrArg (fun p : Polynomial ℤ ↦ p.coeff 0) heq_cancel
    simp only [coeff_C_zero, coeff_C_mul] at hcoeff0
    have hq_ne : q ≠ 0 := fun h0 ↦ by
      rw [h0, mul_zero] at heq_cancel
      have h00 := congrArg (fun p : Polynomial ℤ ↦ p.coeff 0) heq_cancel
      simp only [coeff_C_zero, coeff_zero] at h00
      rcases ha0_pm1 with ha | ha <;> rw [ha] at h00 <;> exact hm_ne (by omega)
    have hq_C : q = C (q.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero <| by
      have hd := congrArg Polynomial.natDegree heq_cancel
      rw [natDegree_C, natDegree_C_mul (by exact_mod_cast R.hn_pos.ne')] at hd; exact hd.symm
    have hq_pm1 : q.coeff 0 = 1 ∨ q.coeff 0 = -1 :=
      Int.isUnit_eq_one_or (R.hb₀_prim (q.coeff 0) ⟨X ^ 3, by rw [hq, mul_comm, ← hq_C]⟩)
    have habs := congrArg Int.natAbs hcoeff0
    simp only [Int.natAbs_mul, Int.natAbs_natCast] at habs
    have hnat : R.n = 36 * R.m.natAbs := by
      rcases hq_pm1 with hq1 | hq1 <;> rcases ha0_pm1 with ha1 | ha1 <;>
        rw [hq1, ha1] at habs <;> simp at habs <;> omega
    exact ⟨36, by rw [hnat, mul_comm]⟩
  have hm_abs1 : R.m.natAbs = 1 := Nat.eq_one_of_dvd_coprimes R.hcop_mn dvd_rfl hm_dvd_n
  have hnum_eq : R.num = C (R.m * R.a₀.coeff 0) := by
    dsimp only [NormalizedFrac.num]; rw [ha0_C, ← map_mul, coeff_C_zero]
  rw [hnum_eq, Polynomial.map_C, Polynomial.eval_C, eq_intCast]
  rcases Int.natAbs_eq_iff.mp hm_abs1 with hm | hm <;>
    rcases ha0_pm1 with ha | ha <;> rw [hm, ha] <;> simp

private lemma rsMorphism₃_isUnramifiedAt (hp7 : 7 < p) (d₀ : ZMod p) (hd₀ : d₀ ≠ 0)
    (pt₀ : HyperellipticAffinePoint (rubinSilverbergCurve.g.map (Int.castRingHom (ZMod p))) d₀)
    (hw₀ : pt₀.w ≠ 0) (ht4 : pt₀.t * (pt₀.t ^ 4 - 1) ≠ 0) :
    (rsMorphism 2).IsUnramifiedAt (rsMorphism_hasGoodReductionAt 2 hp_fact.out (by omega)) hd₀ pt₀ := by
  have h2 : (2 : ZMod p) ≠ 0 := two_ne_zero_zmod (by omega)
  have h3 : (3 : ZMod p) ≠ 0 := zmod_three_ne_zero (by omega)
  have h6 : (6 : ZMod p) ≠ 0 := by rw [show (6 : ZMod p) = 2 * 3 by norm_num]; exact mul_ne_zero h2 h3
  have h12 : (12 : ZMod p) ≠ 0 := by rw [show (12 : ZMod p) = 2 * 6 by norm_num]; exact mul_ne_zero h2 h6
  have hxd : ((rsMorphism 2).xDenK (ZMod p)).eval pt₀.t ≠ 0 := by
    simp only [OddMorphismData.xDenK, rsMorphism, rsMorphism₃, Polynomial.map_mul, Polynomial.map_ofNat,
      Polynomial.map_pow, Polynomial.map_X, Polynomial.eval_mul, Polynomial.eval_ofNat,
      Polynomial.eval_pow, Polynomial.eval_X]
    exact mul_ne_zero h6 (pow_ne_zero 2 (left_ne_zero_of_mul ht4))
  have hrn : ((rNormFrac (rsMorphism 2)).num.map (Int.castRingHom (ZMod p))).eval pt₀.t ≠ 0 :=
    normalizedFrac_one_div_36X3_eval_ne_zero pt₀.t rfl rfl (rNormFrac (rsMorphism 2))
  rw [isUnramifiedAt_iff_case1 (rsMorphism 2) (rsMorphism_hasGoodReductionAt 2 hp_fact.out (by omega))
    hd₀ pt₀ hw₀ hxd hrn]
  have hwronsk : ((rsMorphism 2).xNumK (ZMod p)).derivative * ((rsMorphism 2).xDenK (ZMod p)) -
      ((rsMorphism 2).xNumK (ZMod p)) * ((rsMorphism 2).xDenK (ZMod p)).derivative =
      12 * X * (X ^ 4 - 1) := by
    simp only [OddMorphismData.xNumK, OddMorphismData.xDenK, rsMorphism, rsMorphism₃,
      Polynomial.map_mul, Polynomial.map_ofNat, Polynomial.map_pow, Polynomial.map_X]
    simp [rsA1, Polynomial.C_ofNat]; ring
  rw [← eval_mul, ← eval_mul, ← eval_sub, hwronsk]
  simp only [eval_mul, eval_sub, eval_pow, eval_X, eval_one, eval_ofNat]
  simpa [mul_assoc] using mul_ne_zero h12 ht4

private lemma cmCurve_dense_of_rs_gen (hp7 : 7 < p) (hp4 : p % 4 = 1)
    (d : ℚ_[p]) (hd : d ≠ 0) (hdv : d.valuation = 0)
    (t w : ZMod p) (ht4 : t * (t ^ 4 - 1) ≠ 0) (hw0 : w ≠ 0)
    (hcurve : (padicUnitMod d hd hdv) * w ^ 2 =
      (rubinSilverbergG.map (Int.castRingHom (ZMod p))).eval t)
    (hgen :
      let h2 : (2 : ZMod p) ≠ 0 := two_ne_zero_zmod (by omega)
      let h3 : (3 : ZMod p) ≠ 0 := zmod_three_ne_zero (by omega)
      let _ : (cmCurve.toWeierstrassCurve (ZMod p)).IsElliptic := cmCurve_isElliptic h2
      let _ : (cmCurve.twistCurve (padicUnitMod d hd hdv)).IsElliptic :=
        cmCurve_twist_isElliptic h2 (padicUnitMod_ne_zero d hd hdv)
      let G := (cmCurve.twistCurve (padicUnitMod d hd hdv)).toAffine.Point
      AddSubgroup.closure
        ({ rsPoint₁ (padicUnitMod d hd hdv) h2 h3 ht4 hcurve,
           rsPoint₂ (padicUnitMod d hd hdv) h2 h3 ht4 hcurve,
           rsPoint₃ (padicUnitMod d hd hdv) h2 h3 ht4 hcurve } ∪
          {P : G | (2 : ℕ) • P = 0}) = ⊤) :
    ∃ D : ℚ, D ≠ 0 ∧ IsSquare (d / (D : ℚ_[p])) ∧ IsPadicDenseTwist cmCurve p D := by
  let d₀ := padicUnitMod d hd hdv
  have hd₀ : d₀ ≠ 0 := padicUnitMod_ne_zero d hd hdv
  let d_u : (ZMod p)ˣ := Units.mk0 d₀ hd₀
  have h2 : (2 : ZMod p) ≠ 0 := two_ne_zero_zmod (by omega)
  have h3 : (3 : ZMod p) ≠ 0 := zmod_three_ne_zero (by omega)
  have _ : (cmCurve.toWeierstrassCurve (ZMod p)).IsElliptic := cmCurve_isElliptic h2
  have _ : (cmCurve.twistCurve d₀).IsElliptic := cmCurve_twist_isElliptic h2 hd₀
  have hp_ndvd : ¬ p ∣ Nat.card (cmCurve.twistCurve d₀).toAffine.Point :=
    (cmCurve_twist_hasse_and_not_dvd_p d_u hp7 hp4).2.1
  let pt₀ : HyperellipticAffinePoint (rubinSilverbergCurve.g.map (Int.castRingHom (ZMod p))) d₀ :=
    ⟨t, w, hcurve⟩
  have hp₁ := rsMorphism_hasGoodReductionAt 0 hp_fact.out (by omega)
  have hp₂ := rsMorphism_hasGoodReductionAt 1 hp_fact.out (by omega)
  have hp₃ := rsMorphism_hasGoodReductionAt 2 hp_fact.out (by omega)
  obtain ⟨s₀, hs₀, hs⟩ := prop_3_4 (rsMorphism 2) hp₃ hd₀ pt₀ hw0
    (rsMorphism₃_isUnramifiedAt hp7 d₀ hd₀ pt₀ hw0 ht4) hp_ndvd
  let d_int : ℤ_[p] := padicUnitLift d hd hdv
  obtain ⟨hD0_q, hDp_neZ, hsq_inv, w', hw'_z, hw'_eq, hred_all⟩ :=
    hs s₀ (by rw [sub_self]; exact dvd_zero _) d_int rfl
  let Dq : ℚ := ((rubinSilverbergCurve.g.eval s₀ : ℤ) : ℚ)
  have hsq_d : IsSquare (d / (Dq : ℚ_[p])) := by
    rcases hsq_inv with ⟨u, hu⟩
    refine ⟨u⁻¹, ?_⟩
    rw [← inv_div (Dq : ℚ_[p]) d, show (Dq : ℚ_[p]) / d = u * u from hu, mul_inv_rev]
  refine ⟨Dq, hD0_q, hsq_d, ?_⟩
  let Dp : ℤ_[p] := ((rubinSilverbergCurve.g.eval s₀ : ℤ) : ℤ_[p])
  have hpt3 := lemma_3_3_point hp₃.elliptic_good hd₀ d_int rfl pt₀ hw0 s₀ hs₀
  have _ : (cmCurve.toWeierstrassCurve ℚ).IsElliptic := cmCurve.isElliptic_of_charZero
  have _ : (cmCurve.toWeierstrassCurve ℚ_[p]).IsElliptic := cmCurve.isElliptic_of_charZero
  have _ : (cmCurve.twistCurve Dq).IsElliptic := isElliptic_twist_of_isElliptic cmCurve hD0_q
  have _ : (cmCurve.twistCurve Dp.toZMod).IsElliptic := isElliptic_twist_of_isElliptic cmCurve hDp_neZ
  have _ : ((cmCurve.twistCurve Dp).map PadicInt.toZMod).IsElliptic :=
    (twistCurve_map_toZMod_eq cmCurve Dp).symm ▸ ‹(cmCurve.twistCurve Dp.toZMod).IsElliptic›
  let c' : HyperellipticAffinePoint (rubinSilverbergCurve.g.map (Int.castRingHom ℚ)) Dq :=
    ⟨(s₀ : ℚ), 1, by rw [one_pow, mul_one, eval_map_intCast]⟩
  let T₀_q : (cmCurve.twistCurve Dq).toAffine.Point := .some 0 0 (cmCurve_twist_nonsingular_T₀ (by norm_num) hD0_q)
  let T₁_q : (cmCurve.twistCurve Dq).toAffine.Point := .some Dq 0 (cmCurve_twist_nonsingular_T₁ (by norm_num) hD0_q)
  let T₂_q : (cmCurve.twistCurve Dq).toAffine.Point := .some (-Dq) 0 (cmCurve_twist_nonsingular_T₂ (by norm_num) hD0_q)
  let H_rat : AddSubgroup (cmCurve.twistCurve Dq).toAffine.Point :=
    AddSubgroup.closure { evalPointRat (rsMorphism 0) hp₁ hD0_q c',
      evalPointRat (rsMorphism 1) hp₂ hD0_q c', T₀_q, T₁_q, T₂_q }
  refine lemma_3_3_with_subgroup (rsMorphism 2) hp₃ hd₀ d_int rfl pt₀ hw0 s₀ hs₀ w' hw'_z hw'_eq
    ⟨hred_all.choose, hred_all.choose_spec.2.1⟩ H_rat ?_
  let lam₀ : (ZMod p)ˣ := Units.mk0 pt₀.w hw0
  have hD_zmod_scale : Dp.toZMod = d₀ * (lam₀ : ZMod p) ^ 2 := hpt3.2.1
  let ψ_Dp := (twistCurveBaseChangeContinuousAddEquiv cmCurve (p := p) Dq).toAddEquiv.trans
    (AddEquiv.cast (M := fun V : WeierstrassCurve ℚ_[p] ↦ V.toAffine.Point)
      (twistCurve_rat_baseChange_eq_padicInt cmCurve (D := Dq) (d₁ := Dp) (by simp [Dq, Dp])))
  let φ_d0 : (cmCurve.twistCurve Dq).toAffine.Point →+ (cmCurve.twistCurve d₀).toAffine.Point :=
    (twistScaleEllipticPoint cmCurve d₀ lam₀).toAddMonoidHom.comp
      ((AddEquiv.cast (M := fun V : WeierstrassCurve (ZMod p) ↦ V.toAffine.Point)
          (congrArg cmCurve.twistCurve hD_zmod_scale)).toAddMonoidHom.comp
        ((AddEquiv.cast (M := fun V : WeierstrassCurve (ZMod p) ↦ V.toAffine.Point)
            (twistCurve_map_toZMod_eq cmCurve Dp)).toAddMonoidHom.comp
          ((padicReductionHom (cmCurve.twistCurve Dp)).comp
            (ψ_Dp.toAddMonoidHom.comp
              (Point.baseChange (W' := cmCurve.twistCurve Dq) ℚ ℚ_[p] :
                (cmCurve.twistCurve Dq).toAffine.Point →+
                  ((cmCurve.twistCurve Dq) ⁄ ℚ_[p]).toAffine.Point)))))
  have heval := rs_evalPointZMod_eq_rsPoint d_u (by omega : 3 < p) ht4 hcurve
  have hp3_img : evalPointZMod (rsMorphism 2) hp₃ hd₀ pt₀ = rsPoint₃ d₀ h2 h3 ht4 hcurve := heval.2.2
  have _ : (cmCurve.twistCurve ((algebraMap ℚ ℚ_[p]) Dq)).IsElliptic :=
    isElliptic_twist_of_isElliptic cmCurve ((map_ne_zero (algebraMap ℚ ℚ_[p])).mpr hD0_q)
  have _ : (cmCurve.twistCurve (Dp : ℚ_[p])).IsElliptic :=
    isElliptic_twist_of_isElliptic cmCurve (padicInt_coe_ne_zero_of_toZMod_ne_zero hDp_neZ)
  have _ : ((cmCurve.twistCurve Dp) ⁄ ℚ_[p]).IsElliptic :=
    (twistCurve_baseChange_padicInt_eq cmCurve Dp).symm ▸ ‹(cmCurve.twistCurve (Dp : ℚ_[p])).IsElliptic›
  have _ : ((cmCurve.twistCurve Dq) ⁄ ℚ_[p]).IsElliptic :=
    (twistCurve_baseChange_field_eq cmCurve ℚ ℚ_[p] Dq) ▸
      isElliptic_twist_of_isElliptic cmCurve ((map_ne_zero (algebraMap ℚ ℚ_[p])).mpr hD0_q)
  have _ : (cmCurve.twistCurve (d₀ * (lam₀ : ZMod p) ^ 2)).IsElliptic :=
    hD_zmod_scale ▸ ‹(cmCurve.twistCurve Dp.toZMod).IsElliptic›
  have hcast2 : ∀ {V₁ V₂ V₂' V₃ : WeierstrassCurve ℚ_[p]} [V₁.IsElliptic] [V₂.IsElliptic]
      [V₂'.IsElliptic] [V₃.IsElliptic] (e₁₂ : V₁ = V₂) (e₂₃ : V₂ = V₃)
      (e₁₂' : V₁ = V₂') (e₂₃' : V₂' = V₃) (x : V₁.toAffine.Point),
      AddEquiv.cast (M := fun V : WeierstrassCurve ℚ_[p] ↦ V.toAffine.Point) e₂₃
        (AddEquiv.cast (M := fun V : WeierstrassCurve ℚ_[p] ↦ V.toAffine.Point) e₁₂ x) =
      AddEquiv.cast (M := fun V : WeierstrassCurve ℚ_[p] ↦ V.toAffine.Point) e₂₃'
        (AddEquiv.cast (M := fun V : WeierstrassCurve ℚ_[p] ↦ V.toAffine.Point) e₁₂' x) := by
    intro _ _ _ _ _ _ _ _ e₁₂ e₂₃ e₁₂' e₂₃' _; cases e₁₂; cases e₂₃; cases e₁₂'; cases e₂₃'; rfl
  have hp_img_compat : ∀ (i : Fin 3) (hpi : (rsMorphism i).HasGoodReductionAt p),
      φ_d0 (evalPointRat (rsMorphism i) hpi hD0_q c') = evalPointZMod (rsMorphism i) hpi hd₀ pt₀ := by
    intro i hpi
    have hcompat := lemma_3_3_morphism_compat (rsMorphism i) hpi hd₀ d_int rfl pt₀ hw0 s₀ hs₀ w' hw'_z hw'_eq
    refine (?_ : _ = _).trans hcompat.2
    dsimp only [φ_d0, ψ_Dp, twistCurveBaseChangeContinuousAddEquiv, twistCurveBaseChangeAddEquiv,
      c', lam₀]
    exact congrArg (fun q ↦ (twistScaleEllipticPoint cmCurve d₀ (Units.mk0 pt₀.w hw0))
      ((AddEquiv.cast (M := fun V : WeierstrassCurve (ZMod p) ↦ V.toAffine.Point)
          (congrArg cmCurve.twistCurve hD_zmod_scale))
        ((AddEquiv.cast (M := fun V : WeierstrassCurve (ZMod p) ↦ V.toAffine.Point)
            (twistCurve_map_toZMod_eq cmCurve Dp))
          ((padicReductionHom (cmCurve.twistCurve Dp)) q))))
      (hcast2 (cmCurve.twistCurve_baseChange ℚ ℚ_[p] Dq)
        (twistCurve_rat_baseChange_eq_padicInt cmCurve (D := Dq) (d₁ := Dp) (by simp [Dq, Dp]))
        (twistCurve_baseChange_rat_eq_padic cmCurve Dq (Dp : ℚ_[p]) (by simp [Dq, Dp]))
        (twistCurve_baseChange_padicInt_eq cmCurve Dp).symm
        (Point.baseChange (W' := (cmCurve.twistCurve Dq).toAffine) ℚ ℚ_[p]
          (evalPointRat (rsMorphism i) hpi hD0_q _)))
  have hp1_img : φ_d0 (evalPointRat (rsMorphism 0) hp₁ hD0_q c') = rsPoint₁ d₀ h2 h3 ht4 hcurve :=
    (hp_img_compat 0 hp₁).trans heval.1
  have hp2_img : φ_d0 (evalPointRat (rsMorphism 1) hp₂ hD0_q c') = rsPoint₂ d₀ h2 h3 ht4 hcurve :=
    (hp_img_compat 1 hp₂).trans heval.2.1
  have h2T_surj : ∀ T : (cmCurve.twistCurve d₀).toAffine.Point, (2 : ℕ) • T = 0 → T ∈ H_rat.map φ_d0 := by
    intro T hT
    have hcast_symm : ∀ {V₁ V₂ : WeierstrassCurve (ZMod p)} (e : V₁ = V₂) {x_pt y_pt : ZMod p}
        (hQ : V₂.toAffine.Nonsingular x_pt y_pt),
        (AddEquiv.cast (M := fun V : WeierstrassCurve (ZMod p) ↦ V.toAffine.Point) e).symm
            (.some x_pt y_pt hQ) = .some x_pt y_pt (by subst e; exact hQ) := by
      intro _ _ e _ _ _; subst e; rfl
    have heq_aff : ((cmCurve.twistCurve Dq).toAffine ⁄ ℚ_[p]) =
        ((cmCurve.twistCurve Dp) ⁄ ℚ_[p]).toAffine := by
      ext <;> simp [cmCurve, EllipticModelℤ.twistCurve, Dq, Dp]
    have hT_map_some : ∀ {x_q : ℚ} (hn_q : (cmCurve.twistCurve Dq).toAffine.Nonsingular x_q 0)
        (x_z : ℤ_[p]) (hx_eq : (x_q : ℚ_[p]) = (x_z : ℚ_[p]))
        (x_mod : ZMod p) (hx_mod : x_z.toZMod = (lam₀ : ZMod p) ^ 2 * x_mod)
        (hn_mod : (cmCurve.twistCurve d₀).toAffine.Nonsingular x_mod 0),
        φ_d0 (.some x_q 0 hn_q) = .some x_mod 0 hn_mod := by
      intro x_q hn_q x_z hx_eq x_mod hx_mod hn_mod
      have hns_bc : ((cmCurve.twistCurve Dq).toAffine ⁄ ℚ_[p]).Nonsingular
          (x_z : ℚ_[p]) ((0 : ℤ_[p]) : ℚ_[p]) := by
        have hn_q_p := (WeierstrassCurve.Affine.map_nonsingular (cmCurve.twistCurve Dq).toAffine
          (algebraMap ℚ ℚ_[p]).injective x_q 0).mpr hn_q
        rw [show (algebraMap ℚ ℚ_[p]) x_q = (x_z : ℚ_[p]) from (map_ratCast _ x_q).trans hx_eq,
          map_zero, ← PadicInt.coe_zero] at hn_q_p
        exact hn_q_p
      have hns_dp : ((cmCurve.twistCurve Dp) ⁄ ℚ_[p]).toAffine.Nonsingular
          (x_z : ℚ_[p]) ((0 : ℤ_[p]) : ℚ_[p]) := heq_aff ▸ hns_bc
      have hpsi : ψ_Dp (Point.baseChange (W' := cmCurve.twistCurve Dq) ℚ ℚ_[p] (.some x_q 0 hn_q)) =
          .some (x_z : ℚ_[p]) ((0 : ℤ_[p]) : ℚ_[p]) hns_dp := by
        have h1 : ψ_Dp (Point.baseChange (W' := (cmCurve.twistCurve Dq).toAffine) ℚ ℚ_[p]
            (.some x_q 0 hn_q)) =
          AddEquiv.cast (M := fun V : WeierstrassCurve ℚ_[p] ↦ V.toAffine.Point)
            (twistCurve_rat_baseChange_eq_padicInt cmCurve (D := Dq) (d₁ := Dp) (by simp [Dq, Dp]))
            (AddEquiv.cast (M := fun V : WeierstrassCurve ℚ_[p] ↦ V.toAffine.Point)
              (cmCurve.twistCurve_baseChange ℚ ℚ_[p] Dq)
              (Point.baseChange (W' := (cmCurve.twistCurve Dq).toAffine) ℚ ℚ_[p] (.some x_q 0 hn_q))) := rfl
        rw [h1, point_baseChange_rat_padic_some hn_q hx_eq (by norm_num) hns_bc]
        exact (congrArg (AddEquiv.cast (M := fun V : WeierstrassCurve ℚ_[p] ↦ V.toAffine.Point) _)
          (point_addEquiv_cast_some _ hns_bc)).trans (point_addEquiv_cast_some _ _)
      change twistScaleEllipticPoint cmCurve d₀ lam₀
        (AddEquiv.cast (M := fun V : WeierstrassCurve (ZMod p) ↦ V.toAffine.Point)
            (congrArg cmCurve.twistCurve hD_zmod_scale)
          (AddEquiv.cast (M := fun V : WeierstrassCurve (ZMod p) ↦ V.toAffine.Point)
              (twistCurve_map_toZMod_eq cmCurve Dp)
            (padicReductionFun (cmCurve.twistCurve Dp)
              (ψ_Dp (Point.baseChange (W' := cmCurve.twistCurve Dq) ℚ ℚ_[p] (.some x_q 0 hn_q)))))) =
        .some x_mod 0 hn_mod
      obtain ⟨hn_dp, hred_dp⟩ : ∃ hn_dp,
          padicReductionFun (cmCurve.twistCurve Dp) (.some (x_z : ℚ_[p]) ((0 : ℤ_[p]) : ℚ_[p]) hns_dp) =
            .some x_z.toZMod (0 : ℤ_[p]).toZMod hn_dp :=
        ⟨_, padicReductionFun_some_integral (cmCurve.twistCurve Dp) x_z (0 : ℤ_[p]) hns_dp⟩
      have hn_dpm : (cmCurve.twistCurve Dp.toZMod).toAffine.Nonsingular x_z.toZMod (0 : ℤ_[p]).toZMod :=
        (twistCurve_map_toZMod_eq cmCurve Dp) ▸ hn_dp
      have hn_scale : (cmCurve.twistCurve (d₀ * (lam₀ : ZMod p) ^ 2)).toAffine.Nonsingular
          x_z.toZMod (0 : ℤ_[p]).toZMod :=
        (congrArg cmCurve.twistCurve hD_zmod_scale) ▸ hn_dpm
      rw [hpsi, hred_dp,
        zmod_point_cast_some (twistCurve_map_toZMod_eq cmCurve Dp) hn_dp hn_dpm,
        zmod_point_cast_some (congrArg cmCurve.twistCurve hD_zmod_scale) hn_dpm hn_scale]
      apply (twistScaleEllipticPoint cmCurve d₀ lam₀).eq_symm_apply.mp
      dsimp only [twistScaleEllipticPoint, AddEquiv.symm_trans_apply, AddEquiv.symm_symm]
      rw [hcast_symm, Point.coe_addEquivVariableChange, Point.equivVariableChange_some]
      congr 1 <;> simp [hx_mod]
    rcases (cmCurve_twist_twoTorsion_iff h2 hd₀ T).mp hT with rfl | rfl | rfl | rfl
    · exact ⟨0, H_rat.zero_mem, map_zero φ_d0⟩
    · exact ⟨T₀_q, AddSubgroup.subset_closure (Or.inr (Or.inr (Or.inl rfl))),
        hT_map_some _ 0 (by norm_num) 0 (by simp) _⟩
    · exact ⟨T₁_q, AddSubgroup.subset_closure (Or.inr (Or.inr (Or.inr (Or.inl rfl)))),
        hT_map_some _ Dp (by simp [Dq, Dp]) d₀ (by rw [hD_zmod_scale, mul_comm]) _⟩
    · exact ⟨T₂_q, AddSubgroup.subset_closure (Or.inr (Or.inr (Or.inr (Or.inr rfl)))),
        hT_map_some _ (-Dp) (by simp [Dq, Dp]) (-d₀) (by rw [map_neg, hD_zmod_scale]; ring) _⟩
  rw [eq_top_iff, ← hgen, AddSubgroup.closure_le]
  rintro x (hx | hx)
  · rcases hx with rfl | rfl | rfl
    · exact AddSubgroup.mem_sup_right (hp1_img ▸ AddSubgroup.mem_map.mpr
        ⟨_, AddSubgroup.subset_closure (Or.inl rfl), rfl⟩)
    · exact AddSubgroup.mem_sup_right (hp2_img ▸ AddSubgroup.mem_map.mpr
        ⟨_, AddSubgroup.subset_closure (Or.inr (Or.inl rfl)), rfl⟩)
    · exact AddSubgroup.mem_sup_left (hp3_img ▸ AddSubgroup.mem_zmultiples _)
  · exact AddSubgroup.mem_sup_right (h2T_surj x hx)

end PadicDensity154

private lemma elliptic_zmod_card_div_exponent {G : Type*} [AddCommGroup G] [Finite G]
    {n₁ n₂ : ℕ} (_hn1 : 0 < n₁) (hdvd : n₁ ∣ n₂) (eG : G ≃+ ZMod n₁ × ZMod n₂) :
    Nat.card G / AddMonoid.exponent G = n₁ := by
  have hn2_pos : 0 < n₂ := by
    by_contra h0
    have hz : n₂ = 0 := by omega
    subst hz
    exact (inferInstance : Infinite (ZMod n₁ × ZMod 0)).not_finite (Finite.of_equiv G eG.toEquiv)
  have hexp_eq : AddMonoid.exponent G = n₂ := by
    apply Nat.dvd_antisymm
    · rw [AddMonoid.exponent_dvd_iff_forall_nsmul_eq_zero]
      intro x; apply eG.injective; rw [map_nsmul, map_zero]
      obtain ⟨u, v⟩ := eG x
      obtain ⟨k, hk⟩ := hdvd
      ext
      · change n₂ • u = 0; rw [nsmul_eq_mul, hk, Nat.cast_mul, ZMod.natCast_self, zero_mul, zero_mul]
      · change n₂ • v = 0; rw [nsmul_eq_mul, ZMod.natCast_self, zero_mul]
    · have hord : addOrderOf (eG.symm (0, 1)) = n₂ := by
        rw [addOrderOf_eq_iff hn2_pos]
        refine ⟨eG.injective (by rw [map_nsmul, eG.apply_symm_apply, map_zero]; ext <;> simp [nsmul_eq_mul]),
          fun m hm hpos hm0 ↦ ?_⟩
        have h1 := congrArg (fun p ↦ (eG p).2) hm0
        rw [map_nsmul, eG.apply_symm_apply, map_zero] at h1
        change (m : ℕ) • (1 : ZMod n₂) = 0 at h1
        rw [nsmul_eq_mul, mul_one, ZMod.natCast_eq_zero_iff] at h1
        exact absurd (Nat.le_of_dvd hpos h1) (not_le_of_gt hm)
      exact hord ▸ AddMonoid.addOrder_dvd_exponent _
  rw [Nat.card_congr eG.toEquiv, Nat.card_prod, Nat.card_zmod, Nat.card_zmod,
    hexp_eq, Nat.mul_div_cancel _ hn2_pos]

end Theorem14Helpers

-- `[MagmaCMFiniteCheck]` is a nullary concrete `Prop`-class parameter carrying the external assumption.
set_option linter.concreteInstances false in
/-- **Theorem 1.4** (`[MagmaCMFiniteCheck]` ONLY):
For every prime `p`, the image of `KumPoint cmCurve ℚ` in `KumPoint cmCurve ℚ_[p]` is dense. -/
theorem theorem_1_4 [MagmaCMFiniteCheck] :
    ∀ (p : ℕ) [Fact p.Prime],
      Dense (Set.range (KumPoint.map (E := cmCurve) (algebraMap ℚ ℚ_[p]))) := by
  intro p hp_prime
  refine thm_1_6_single cmCurve p fun d hd hval ↦ ?_
  rcases hval with hdv0 | hdv1
  · change d.valuation = 0 at hdv0
    by_cases hp2 : p = 2
    · subst hp2; exact cmCurve_dense_p2 d hd
    · have hp_gt2 : 2 < p := lt_of_le_of_ne hp_prime.out.two_le (Ne.symm hp2)
      let d₀ := padicUnitMod d hd hdv0
      have hd₀ : d₀ ≠ 0 := padicUnitMod_ne_zero d hd hdv0
      let d_u : (ZMod p)ˣ := Units.mk0 d₀ hd₀
      have h2_zp : (2 : ZMod p) ≠ 0 := two_ne_zero_zmod hp_gt2.ne'
      have _ : (cmCurve.twistCurve d₀).IsElliptic := cmCurve_twist_isElliptic h2_zp hd₀
      let G := (cmCurve.twistCurve d₀).toAffine.Point
      have _ : Finite G := rs_finite_twistPoint d_u
      by_cases hp_mod4 : p % 4 = 3
      · obtain ⟨hcard, _⟩ := cmCurve_mod_4_eq_3_card_and_exponent hp_mod4 d_u
        have hp_ndvd : ¬ p ∣ Nat.card G := fun hdvd ↦ by
          change p ∣ Nat.card (cmCurve.twistCurve (d_u : ZMod p)).toAffine.Point at hdvd
          rw [hcard] at hdvd
          exact absurd (Nat.le_of_dvd Nat.one_pos ((Nat.dvd_add_right dvd_rfl).mp hdvd)) (by omega)
        obtain ⟨n₁, n₂, hn1_pos, hn1_dvd, ⟨eG⟩⟩ :=
          elliptic_zmod_structure (by omega : 3 ≤ p) (cmCurve.twistCurve d₀)
        have hn1_le2 : n₁ ≤ 2 := by rwa [← elliptic_zmod_card_div_exponent hn1_pos hn1_dvd eG]
        exact cmCurve_dense_of_cyclic_mod_twoTorsion hp_gt2 d hd hdv0 hp_ndvd
          ⟨n₁, n₂, hn1_pos, hn1_le2, hn1_dvd, ⟨eG⟩⟩
      · have hp_mod4_1 : p % 4 = 1 := by
          have := hp_prime.out.eq_two_or_odd.resolve_left hp2; omega
        by_cases hp5 : p = 5
        · subst hp5
          obtain ⟨a, b, _, _, ⟨k, rfl⟩, hab, hstruc⟩ := cmCurve_mod_4_eq_1_structure (p := 5) (by decide)
          have h5 : a ^ 2 + (k + k) ^ 2 = 5 := by exact_mod_cast hab
          have hk1 : k = 1 := by nlinarith
          have ha1 : a = 1 ∨ a = -1 := by
            rw [hk1] at h5
            rcases mul_eq_zero.mp (show (a - 1) * (a + 1) = 0 by linear_combination h5) with h | h <;>
              [left; right] <;> omega
          obtain ⟨n₁, n₂, hn1_pos, hn1_dvd, ⟨e5⟩, hcard5⟩ := hstruc d_u
          have hn1_le2 : n₁ ≤ 2 := by
            rcases hcard5 with ⟨_, hn⟩ | ⟨_, hn⟩ <;> rcases ha1 with rfl | rfl <;> rw [hk1] at hn <;>
              norm_num at hn <;> omega
          have hp_ndvd : ¬ 5 ∣ Nat.card G := by
            change ¬ 5 ∣ Nat.card (cmCurve.twistCurve (d_u : ZMod 5)).toAffine.Point
            rcases hcard5 with ⟨h1, _⟩ | ⟨h1, _⟩ <;> rcases ha1 with rfl | rfl <;> rw [h1] <;> decide
          exact cmCurve_dense_of_cyclic_mod_twoTorsion hp_gt2 d hd hdv0 hp_ndvd
            ⟨n₁, n₂, hn1_pos, hn1_le2, hn1_dvd, ⟨e5⟩⟩
        · have hp7 : 7 < p := by
            have := hp_prime.out.two_le; omega
          obtain ⟨_, hp_ndvd, _⟩ := cmCurve_twist_hasse_and_not_dvd_p d_u hp7 hp_mod4_1
          obtain ⟨n₁, n₂, hn1_pos, hn1_dvd, ⟨eG⟩⟩ :=
            elliptic_zmod_structure (by omega : 3 ≤ p) (cmCurve.twistCurve d₀)
          by_cases hn1_le2 : n₁ ≤ 2
          · exact cmCurve_dense_of_cyclic_mod_twoTorsion hp_gt2 d hd hdv0 hp_ndvd
              ⟨n₁, n₂, hn1_pos, hn1_le2, hn1_dvd, ⟨eG⟩⟩
          · have hn1_gt2 : 2 < n₁ := by omega
            by_cases hex17 : p = 17 ∧ IsSquare d₀
            · exact cmCurve_dense_154 (Or.inl hex17.1) d hd hdv0 (Or.inl hex17)
            · by_cases hex37 : p = 37 ∧ IsSquare (d₀ / 2)
              · exact cmCurve_dense_154 (Or.inr (Or.inl hex37.1)) d hd hdv0 (Or.inr (Or.inl hex37))
              · by_cases hex41 : p = 41 ∧ IsSquare d₀
                · exact cmCurve_dense_154 (Or.inr (Or.inr hex41.1)) d hd hdv0 (Or.inr (Or.inr hex41))
                · by_cases hp10 : p < 10 ^ 10
                  · have hexp_ratio : 2 < Nat.card G / AddMonoid.exponent G := by
                      rwa [elliptic_zmod_card_div_exponent hn1_pos hn1_dvd eG]
                    obtain ⟨t, w, ht4, hweq, hgen⟩ :=
                      MagmaCMFiniteCheck.cm_finite_range_generation p hp7 hp10 hp_mod4_1 d_u
                        hexp_ratio hex17 hex37 hex41
                    have hw0 : w ≠ 0 := fun hwz ↦ by
                      have _ : (cmCurve.twistCurve (d_u : ZMod p)).IsElliptic := ‹(cmCurve.twistCurve d₀).IsElliptic›
                      have hall2 : AddSubgroup.closure
                          ({ rsPoint₁ (d_u : ZMod p) h2_zp (zmod_three_ne_zero (by omega)) ht4 hweq,
                             rsPoint₂ (d_u : ZMod p) h2_zp (zmod_three_ne_zero (by omega)) ht4 hweq,
                             rsPoint₃ (d_u : ZMod p) h2_zp (zmod_three_ne_zero (by omega)) ht4 hweq } ∪
                            {P : (cmCurve.twistCurve (d_u : ZMod p)).toAffine.Point | (2 : ℕ) • P = 0}) ≤
                          AddSubgroup.torsionBy G (2 : ℕ) := by
                        refine (AddSubgroup.closure_le _).mpr ?_
                        rintro x ((rfl | rfl | rfl) | hx)
                        · have h2p : (2 : ℕ) •
                              (rsPoint₁ (d_u : ZMod p) h2_zp (zmod_three_ne_zero (by omega)) ht4 hweq : G) = 0 := by
                            dsimp only [rsPoint₁]
                            rw [two_nsmul]; exact Point.add_self_of_Y_eq
                              (by simp [hwz, WeierstrassCurve.Affine.negY, cmCurve, EllipticModelℤ.twistCurve])
                          exact h2p
                        · have h2p : (2 : ℕ) •
                              (rsPoint₂ (d_u : ZMod p) h2_zp (zmod_three_ne_zero (by omega)) ht4 hweq : G) = 0 := by
                            dsimp only [rsPoint₂]
                            rw [two_nsmul]; exact Point.add_self_of_Y_eq
                              (by simp [hwz, WeierstrassCurve.Affine.negY, cmCurve, EllipticModelℤ.twistCurve])
                          exact h2p
                        · have h2p : (2 : ℕ) •
                              (rsPoint₃ (d_u : ZMod p) h2_zp (zmod_three_ne_zero (by omega)) ht4 hweq : G) = 0 := by
                            dsimp only [rsPoint₃]
                            rw [two_nsmul]; exact Point.add_self_of_Y_eq
                              (by simp [hwz, WeierstrassCurve.Affine.negY, cmCurve, EllipticModelℤ.twistCurve])
                          exact h2p
                        · exact hx
                      have h2_eq0 : (2 : ℕ) • eG.symm (1, 0) = 0 := hall2 (hgen ▸ trivial)
                      have h1 := congrArg (fun q ↦ (eG q).1) h2_eq0
                      rw [map_nsmul, eG.apply_symm_apply, map_zero] at h1
                      change (2 : ℕ) • (1 : ZMod n₁) = 0 at h1
                      rw [nsmul_eq_mul, mul_one, ZMod.natCast_eq_zero_iff] at h1
                      exact absurd (Nat.le_of_dvd (by decide) h1) (by omega)
                    exact cmCurve_dense_of_rs_gen hp7 hp_mod4_1 d hd hdv0 t w ht4 hw0 hweq hgen
                  · obtain ⟨t, w, ht4, hw0, hweq, hgen⟩ := prop_8_10 (by omega) hp_mod4_1 d_u
                    exact cmCurve_dense_of_rs_gen hp7 hp_mod4_1 d hd hdv0 t w ht4 hw0 hweq hgen
  · have hns_T0 : (cmCurve.toWeierstrassCurve ℚ).toAffine.Nonsingular 0 0 := by
      rw [WeierstrassCurve.Affine.nonsingular_iff']
      exact ⟨by simp [cmCurve, EllipticModelℤ.toWeierstrassCurve, WeierstrassCurve.Affine.equation_iff],
        Or.inl (by simp [cmCurve, EllipticModelℤ.toWeierstrassCurve])⟩
    have h2T : ∃ T : (cmCurve.toWeierstrassCurve ℚ).toAffine.Point, T ≠ 0 ∧ (2 : ℕ) • T = 0 :=
      ⟨.some 0 0 hns_T0, (fun h0 ↦ by cases h0), (by
        rw [two_nsmul]; exact Point.add_self_of_Y_eq
          (by simp [WeierstrassCurve.Affine.negY, cmCurve, EllipticModelℤ.toWeierstrassCurve]))⟩
    exact prop_2_5_of_twoTorsion cmCurve h2T (Or.inr rfl) d hd hdv1

end Kummer
