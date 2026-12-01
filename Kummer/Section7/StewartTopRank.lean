/-
Copyright (c) 2026 Kummer Formalisation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Kummer.Section7.MestreForm
import Mathlib.LinearAlgebra.LinearIndependent.Basic
import Mathlib.NumberTheory.Height.MvPolynomial
import Mathlib.NumberTheory.Height.NumberField
import TauCeti.AlgebraicGeometry.EllipticCurve.CanonicalHeight.Basic

/-!
# Section 7 (part 3): Generic rank `≥ 2` in Mestre's quadratic twist family

This file proves `Kummer.mestre_rank_at_least_two_off_finite` (`[27, Lem. 1 & Thm. 3]`):
for any short-Weierstrass elliptic curve `E : y² = x³ + a x + b` over `ℤ` with `a ≠ 0` and
`b ≠ 0`, there is a finite set `badS : Finset ℚ` such that for every `s ∉ badS` with
`D := g(s) ≠ 0`, the quadratic twist `E_D(ℚ)` has Mordell–Weil rank at least `2`.

## Proof outline
1. **Rational-map height theorem over `ℚ`**: For coprime polynomials `A, B ∈ ℚ[X]` of maximum
   degree `d`, `|h(A(s)/B(s)) - d · h(s)| ≤ C` uniformly in `s ∈ ℚ`, proved via homogenization
   and Mathlib's `Height.logHeight_eval_le'` / `Height.logHeight_eval_ge'`.
2. **Uniform canonical-vs-normalized-naive height bound**: Defining
   `normNaiveHeight E D (X, Y) := h(X / D)` on `E_D(ℚ)`, the duplication formula in `x = X / D`
   is independent of `D`, yielding a constant `C_unif(E)` independent of `D ≠ 0` with
   `|ĥ(P) - normNaiveHeight E D P| ≤ C_unif(E)` for all `P ∈ E_D(ℚ)`.
3. **Specialization and parity cancellation**: For Mestre's two sections `P₁(s), P₂(s) ∈ E_{g(s)}(ℚ)`,
   we have `ĥ(P₁(s)), ĥ(P₂(s)) ≥ 4 h(s) - O_E(1)`. Since `g(-s) = g(s)`, `P₁(-s) = -P₁(s)`, and
   `P₂(-s) = P₂(s)`, we get `ĥ(P₁(s) - P₂(s)) = ĥ(P₁(-s) + P₂(-s))`, so the leading `d_+ h(s)` terms
   of `ĥ(P₁(s) + P₂(s))` and `ĥ(P₁(s) - P₂(s))` cancel and `|⟨P₁(s), P₂(s)⟩| ≤ O_E(1)`.
4. **Positive definiteness and Northcott finiteness**: For `h(s)` above an explicit threshold `B₀(E)`
   (excluding only a finite set by Northcott's theorem on `ℚ`), the height quadratic form on
   `ℤ P₁(s) + ℤ P₂(s)` is strictly positive definite, so `P₁(s)` and `P₂(s)` are `ℤ`-linearly
   independent.
-/

open Filter Height Polynomial Topology WeierstrassCurve WeierstrassCurve.Affine
open scoped Classical

namespace Kummer

/-! ## Part 1: Rational-map height theorem over `ℚ` -/

section RationalMapHeight

section HomPoly

variable (d : ℕ) (P : ℚ[X])

/-- Homogenization of `P ∈ ℚ[X]` to degree `d` in two variables `(X₀, X₁)`. -/
private noncomputable def homPoly : MvPolynomial (Fin 2) ℚ :=
  ∑ i ∈ Finset.range (d + 1),
    MvPolynomial.C (P.coeff i) * (MvPolynomial.X 0 ^ i * MvPolynomial.X 1 ^ (d - i))

private lemma homPoly_isHomogeneous : (homPoly d P).IsHomogeneous d := by
  apply MvPolynomial.IsHomogeneous.sum; intro i hi; rw [Finset.mem_range] at hi
  have hterm : (MvPolynomial.C (P.coeff i) * (MvPolynomial.X (0 : Fin 2) ^ i *
      MvPolynomial.X (1 : Fin 2) ^ (d - i))).IsHomogeneous (1 * i + 1 * (d - i)) :=
    (((MvPolynomial.isHomogeneous_X ℚ (0 : Fin 2)).pow i).mul
      ((MvPolynomial.isHomogeneous_X ℚ (1 : Fin 2)).pow (d - i))).C_mul (P.coeff i)
  have hdeg : 1 * i + 1 * (d - i) = d := by omega
  rwa [hdeg] at hterm

private lemma eval_homPoly (hdeg : P.natDegree ≤ d) (s : ℚ) :
    MvPolynomial.eval ![s, 1] (homPoly d P) = P.eval s := by
  simp only [homPoly, map_sum, map_mul, map_pow, MvPolynomial.eval_C, MvPolynomial.eval_X,
    Matrix.cons_val_zero, Matrix.cons_val_one, one_pow, mul_one]
  exact (Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hdeg) s).symm

end HomPoly

section BezoutAux

variable {A B : ℚ[X]} (hcop : IsCoprime A B)
  (hd : 0 < max A.natDegree B.natDegree) (hA : A.natDegree = max A.natDegree B.natDegree)
include hcop hd hA

private lemma exists_bezout_X_pow :
    ∃ M : ℕ, ∃ U V U₀ V₀ : ℚ[X],
      U.natDegree ≤ M ∧ V.natDegree ≤ M ∧ U₀.natDegree ≤ M ∧ V₀.natDegree ≤ M ∧
      U * A + V * B = 1 ∧ U₀ * A + V₀ * B = X ^ (M + max A.natDegree B.natDegree) := by
  set d := max A.natDegree B.natDegree
  have hA_ne : A ≠ 0 := fun h0 ↦ by rw [h0, natDegree_zero] at hA; omega
  obtain ⟨U, V, hUV⟩ := hcop
  let M : ℕ := max (max U.natDegree V.natDegree) d
  let Q : ℚ[X] := (X ^ (M + d) * V) / A
  let V₀ : ℚ[X] := (X ^ (M + d) * V) % A
  have hdiv : A * Q + V₀ = X ^ (M + d) * V := EuclideanDomain.div_add_mod _ _
  let U₀ : ℚ[X] := X ^ (M + d) * U + Q * B
  have hV₀_lt : V₀.natDegree < d := by
    by_cases hR0 : V₀ = 0
    · simpa [hR0] using hd
    · have hlt : V₀.degree < A.degree := Polynomial.degree_mod_lt _ hA_ne
      rw [degree_eq_natDegree hR0, degree_eq_natDegree hA_ne] at hlt
      simpa [hA] using WithBot.coe_lt_coe.mp hlt
  have hbez₀ : U₀ * A + V₀ * B = X ^ (M + d) := by
    dsimp only [U₀]; linear_combination X ^ (M + d) * hUV + B * hdiv
  have hU₀M : U₀.natDegree ≤ M := by
    by_cases hU₀ : U₀ = 0
    · simp [hU₀]
    · have h1 : (U₀ * A).natDegree = U₀.natDegree + d := by rw [natDegree_mul hU₀ hA_ne, hA]
      have h2 : (X ^ (M + d) - V₀ * B).natDegree ≤ M + d :=
        (natDegree_sub_le _ _).trans (max_le (by simp) (natDegree_mul_le.trans (by omega)))
      rw [show U₀ * A = X ^ (M + d) - V₀ * B by linear_combination hbez₀] at h1; omega
  exact ⟨M, U, V, U₀, V₀, (le_max_left _ _).trans (le_max_left _ _),
    (le_max_right _ _).trans (le_max_left _ _), hU₀M, by omega, hUV, hbez₀⟩

/-- Auxiliary case of `abs_logHeight₁_eval_div_sub_le` when `0 < max (deg A) (deg B) = deg A`. -/
private theorem abs_logHeight₁_eval_div_sub_le_of_eq :
    ∃ C : ℝ, ∀ s : ℚ,
      |Height.logHeight₁ (A.eval s / B.eval s) -
        ((max A.natDegree B.natDegree : ℕ) : ℝ) * Height.logHeight₁ s| ≤ C := by
  set d := max A.natDegree B.natDegree
  obtain ⟨M, U, V, U₀, V₀, hUM, hVM, hU₀M, hV₀M, hUV, hbez₀⟩ := exists_bezout_X_pow hcop hd hA
  let p : Fin 2 → MvPolynomial (Fin 2) ℚ := ![homPoly d A, homPoly d B]
  let q : Fin 2 × Fin 2 → MvPolynomial (Fin 2) ℚ
    | (0, 0) => homPoly M U₀ | (0, 1) => homPoly M V₀ | (1, 0) => homPoly M U | (1, 1) => homPoly M V
  have hp : ∀ j : Fin 2, (p j).IsHomogeneous d := fun j ↦ by fin_cases j <;> exact homPoly_isHomogeneous d _
  have hq : ∀ a : Fin 2 × Fin 2, (q a).IsHomogeneous M := fun ⟨i, j⟩ ↦ by
    fin_cases i <;> fin_cases j <;> exact homPoly_isHomogeneous M _
  obtain ⟨C₁, hC₁⟩ := Height.logHeight_eval_le' hp
  obtain ⟨C₂, hC₂⟩ := Height.logHeight_eval_ge' (N := d) hq
  refine ⟨max C₁ (-C₂), fun s ↦ ?_⟩
  let x : Fin 2 → ℚ := ![s, 1]
  have hp_eval : (fun j : Fin 2 ↦ MvPolynomial.eval x (p j)) = ![A.eval s, B.eval s] := by
    ext j; fin_cases j <;> [exact eval_homPoly d A (le_max_left _ _) s; exact eval_homPoly d B (le_max_right _ _) s]
  have hsum : ∀ k : Fin 2, ∑ j : Fin 2, MvPolynomial.eval x (q (k, j)) * MvPolynomial.eval x (p j) =
      (x k) ^ (M + d) := fun k ↦ by
    fin_cases k <;>
      simp only [Fin.sum_univ_two, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, p, q, x]
    · rw [eval_homPoly M U₀ hU₀M s, eval_homPoly d A (le_max_left _ _) s, eval_homPoly M V₀ hV₀M s,
        eval_homPoly d B (le_max_right _ _) s, ← eval_mul, ← eval_mul, ← eval_add, hbez₀]; simp [d]
    · rw [eval_homPoly M U hUM s, eval_homPoly d A (le_max_left _ _) s, eval_homPoly M V hVM s,
        eval_homPoly d B (le_max_right _ _) s, ← eval_mul, ← eval_mul, ← eval_add, hUV]; simp
  have hup := hC₁ x; have hlo := hC₂ p hsum
  rw [hp_eval, ← Height.logHeight₁_eq_logHeight, ← Height.logHeight₁_div_eq_logHeight] at hup hlo
  rw [abs_sub_le_iff]; constructor <;> linarith [le_max_left C₁ (-C₂), le_max_right C₁ (-C₂)]

end BezoutAux

/-- **Rational-map height theorem over `ℚ`**: For any two coprime polynomials `A, B ∈ ℚ[X]` of
maximum degree `d`, `|h(A(s)/B(s)) - d · h(s)|` is bounded uniformly for all `s ∈ ℚ`. -/
private theorem abs_logHeight₁_eval_div_sub_le (A B : ℚ[X]) (hcop : IsCoprime A B) :
    ∃ C : ℝ, ∀ s : ℚ,
      |Height.logHeight₁ (A.eval s / B.eval s) -
        ((max A.natDegree B.natDegree : ℕ) : ℝ) * Height.logHeight₁ s| ≤ C := by
  by_cases hd0 : max A.natDegree B.natDegree = 0
  · refine ⟨Height.logHeight₁ (A.coeff 0 / B.coeff 0), fun s ↦ ?_⟩
    have hA0 := Polynomial.eq_C_of_natDegree_eq_zero (by omega : A.natDegree = 0)
    have hB0 := Polynomial.eq_C_of_natDegree_eq_zero (by omega : B.natDegree = 0)
    rw [hd0]; conv_lhs => rw [hA0, hB0]
    simp [abs_of_nonneg (Height.zero_le_logHeight₁ _)]
  · have hd : 0 < max A.natDegree B.natDegree := Nat.pos_of_ne_zero hd0
    rcases le_total B.natDegree A.natDegree with hle | hle
    · exact abs_logHeight₁_eval_div_sub_le_of_eq hcop hd (max_eq_left hle).symm
    · obtain ⟨C, hC⟩ := abs_logHeight₁_eval_div_sub_le_of_eq hcop.symm (by rwa [max_comm]) (max_eq_left hle).symm
      refine ⟨C, fun s ↦ ?_⟩
      have hswap : Height.logHeight₁ (A.eval s / B.eval s) = Height.logHeight₁ (B.eval s / A.eval s) := by
        rw [Height.logHeight₁_div_eq_logHeight, Height.logHeight_swap, ← Height.logHeight₁_div_eq_logHeight]
      simpa [hswap, max_comm] using hC s

end RationalMapHeight

/-! ## Part 2: Uniform canonical-vs-normalized-naive height bound on `E.twistCurve D` -/

section UniformCanonicalHeight

variable (E : EllipticModelℤ)

/-- Normalized naive height `h(X / D)` on the quadratic twist `E_D : Y² = X³ + a D² X + b D³`. -/
private noncomputable def normNaiveHeight (D : ℚ) : (E.twistCurve D).toAffine.Point → ℝ
  | 0 => 0
  | .some X _ _ => Height.logHeight₁ (X / D)

@[simp] private lemma normNaiveHeight_zero (D : ℚ) : normNaiveHeight E D 0 = 0 := rfl

@[simp] private lemma normNaiveHeight_some (D : ℚ) {X Y : ℚ}
    (h : (E.twistCurve D).toAffine.Nonsingular X Y) :
    normNaiveHeight E D (.some X Y h) = Height.logHeight₁ (X / D) := rfl

section TwistNeZero

variable {D : ℚ} (hD : D ≠ 0)
include hD

/-- For fixed `D ≠ 0`, `normNaiveHeight E D P` differs from `P.naiveHeight` by at most `h(D)`. -/
private lemma abs_naiveHeight_sub_normNaiveHeight_le (P : (E.twistCurve D).toAffine.Point) :
    |P.naiveHeight - normNaiveHeight E D P| ≤ Height.logHeight₁ D := by
  cases P with
  | zero => rw [← Point.zero_def, Point.naiveHeight_zero, normNaiveHeight_zero, sub_self, abs_zero]; exact Height.zero_le_logHeight₁ D
  | some X Y h =>
    have hnh : (Point.some X Y h).naiveHeight = Height.logHeight₁ X := by simp [Point.naiveHeight_eq_logHeight₁]
    have h1 := Height.logHeight₁_mul_le (X / D) D; have h2 := Height.logHeight₁_mul_le X D⁻¹
    rw [div_mul_cancel₀ X hD] at h1; rw [Height.logHeight₁_inv, ← div_eq_mul_inv] at h2
    rw [hnh, normNaiveHeight_some, abs_sub_le_iff]; constructor <;> linarith

/-- Consequently, `normNaiveHeight E D (2ⁿ • P) / 4ⁿ → P.canonicalHeight` for any `D ≠ 0`. -/
private lemma tendsto_normNaiveHeight_two_pow_nsmul_div_four_pow (P : (E.twistCurve D).toAffine.Point) :
    Tendsto (fun n : ℕ ↦ normNaiveHeight E D ((2 ^ n) • P) / 4 ^ n) atTop (𝓝 P.canonicalHeight) := by
  have : (E.twistCurve D).toAffine.IsElliptic := E.isElliptic_twist_of_charZero hD
  have hdiff : Tendsto (fun n : ℕ ↦ normNaiveHeight E D ((2 ^ n) • P) / 4 ^ n -
      ((2 ^ n) • P).naiveHeight / 4 ^ n) atTop (𝓝 0) := by
    refine squeeze_zero_norm (a := fun n : ℕ ↦ Height.logHeight₁ D / 4 ^ n) (fun n ↦ ?_) ?_
    · rw [Real.norm_eq_abs, ← sub_div, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 4 ^ n), abs_sub_comm]
      exact div_le_div_of_nonneg_right (abs_naiveHeight_sub_normNaiveHeight_le E hD ((2 ^ n) • P)) (by positivity)
    · simpa using (tendsto_const_nhds (x := Height.logHeight₁ D)).div_atTop
        (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 4))
  simpa using hdiff.add P.tendsto_naiveHeight_two_pow_nsmul_div_four_pow

end TwistNeZero

/-- Numerator of the `x`-coordinate duplication map on `E : y² = x³ + a x + b`. -/
private noncomputable def dupNum : ℚ[X] :=
  X ^ 4 - C (2 * (E.a : ℚ)) * X ^ 2 - C (8 * (E.b : ℚ)) * X + C ((E.a : ℚ) ^ 2)

/-- Denominator of the `x`-coordinate duplication map on `E : y² = x³ + a x + b`. -/
private noncomputable def dupDen : ℚ[X] := C 4 * (X ^ 3 + C (E.a : ℚ) * X + C (E.b : ℚ))

private lemma dupNum_natDegree : (dupNum E).natDegree = 4 := by
  refine natDegree_eq_of_le_of_coeff_ne_zero (by dsimp only [dupNum]; compute_degree!) ?_
  dsimp only [dupNum]; simp only [coeff_add, coeff_sub, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C]; norm_num

private lemma dupDen_natDegree : (dupDen E).natDegree = 3 := by
  dsimp only [dupDen]; rw [natDegree_C_mul (by norm_num : (4 : ℚ) ≠ 0)]
  refine natDegree_eq_of_le_of_coeff_ne_zero (by compute_degree!) ?_
  simp only [coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C]; norm_num

private lemma isCoprime_dupNum_dupDen : IsCoprime (dupNum E) (dupDen E) := by
  let g : ℚ[X] := X ^ 3 + C (E.a : ℚ) * X + C (E.b : ℚ)
  let g' : ℚ[X] := C 3 * X ^ 2 + C (E.a : ℚ)
  let Δ₀ : ℚ := 4 * (E.a : ℚ) ^ 3 + 27 * (E.b : ℚ) ^ 2
  have hΔ₀ : Δ₀ ≠ 0 := by dsimp only [Δ₀]; exact_mod_cast E.discr_ne_zero
  have hcop_g'g : IsCoprime g' g := by
    let p₁ : ℚ[X] := C (6 * (E.a : ℚ)) * X ^ 2 - C (9 * (E.b : ℚ)) * X + C (4 * (E.a : ℚ) ^ 2)
    let p₂ : ℚ[X] := C (27 * (E.b : ℚ)) - C (18 * (E.a : ℚ)) * X
    refine ⟨C Δ₀⁻¹ * p₁, C Δ₀⁻¹ * p₂, ?_⟩
    have hid : p₁ * g' + p₂ * g = C Δ₀ := by
      dsimp only [p₁, p₂, g, g', Δ₀]; simp only [map_add, map_mul, map_pow, map_ofNat]; ring
    calc C Δ₀⁻¹ * p₁ * g' + C Δ₀⁻¹ * p₂ * g = C Δ₀⁻¹ * (p₁ * g' + p₂ * g) := by ring
      _ = 1 := by rw [hid, ← map_mul, inv_mul_cancel₀ hΔ₀, map_one]
  have hdup_eq : dupNum E = g' ^ 2 - C 8 * X * g := by
    dsimp only [dupNum, g, g']; simp only [map_mul, map_pow, map_ofNat]; ring
  obtain ⟨U, V, hUV⟩ := (hcop_g'g.pow_left : IsCoprime (g' ^ 2) g)
  refine ⟨U, C (4 : ℚ)⁻¹ * (V + C 8 * X * U), ?_⟩
  rw [hdup_eq, dupDen]
  have h4 : C (4 : ℚ)⁻¹ * C (4 : ℚ) = 1 := by rw [← map_mul]; norm_num
  calc U * (g' ^ 2 - C 8 * X * g) + C (4 : ℚ)⁻¹ * (V + C 8 * X * U) * (C 4 * g)
      = U * g' ^ 2 - U * (C 8 * X * g) + (C (4 : ℚ)⁻¹ * C 4) * ((V + C 8 * X * U) * g) := by ring
    _ = 1 := by rw [h4, one_mul]; linear_combination hUV

/-- On `E.twistCurve D`, `normNaiveHeight` of `2 • (X, Y)` equals the `logHeight₁` of the
`D`-independent duplication rational function evaluated at `X / D` (including at 2-torsion). -/
private lemma normNaiveHeight_two_nsmul_some {D : ℚ} (hD : D ≠ 0)
    {X Y : ℚ} (h : (E.twistCurve D).toAffine.Nonsingular X Y) :
    normNaiveHeight E D (2 • (Point.some X Y h)) =
      Height.logHeight₁ ((dupNum E).eval (X / D) / (dupDen E).eval (X / D)) := by
  rw [two_nsmul]
  by_cases hy : Y = (E.twistCurve D).toAffine.negY X Y
  · rw [Point.add_self_of_Y_eq hy, normNaiveHeight_zero]
    have hY0 : Y = 0 := by
      simp only [WeierstrassCurve.Affine.negY, EllipticModelℤ.twistCurve, zero_mul, sub_zero] at hy; linarith
    have heq := (WeierstrassCurve.Affine.equation_iff _ _).mp h.left
    simp only [EllipticModelℤ.twistCurve, hY0, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, zero_mul, add_zero] at heq
    have hden0 : (dupDen E).eval (X / D) = 0 := by
      simp only [dupDen, eval_mul, eval_add, eval_pow, eval_C, eval_X]; field_simp [hD]; linear_combination -4 * heq
    rw [hden0, div_zero, Height.logHeight₁_zero]
  · rw [Point.add_self_of_Y_ne hy, normNaiveHeight_some, WeierstrassCurve.Affine.addX_self_of_Y_ne h.left hy]
    congr 1
    have hnum_id : X ^ 4 - (E.twistCurve D).toAffine.b₄ * X ^ 2 - 2 * (E.twistCurve D).toAffine.b₆ * X -
        (E.twistCurve D).toAffine.b₈ = D ^ 4 * (dupNum E).eval (X / D) := by
      simp only [EllipticModelℤ.twistCurve, WeierstrassCurve.b₄, WeierstrassCurve.b₆, WeierstrassCurve.b₈,
        dupNum, eval_add, eval_sub, eval_mul, eval_pow, eval_C, eval_X]; field_simp [hD]; ring
    have hden_id : 4 * X ^ 3 + (E.twistCurve D).toAffine.b₂ * X ^ 2 + 2 * (E.twistCurve D).toAffine.b₄ * X +
        (E.twistCurve D).toAffine.b₆ = D ^ 3 * (dupDen E).eval (X / D) := by
      simp only [EllipticModelℤ.twistCurve, WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆,
        dupDen, eval_add, eval_mul, eval_pow, eval_C, eval_X]; field_simp [hD]; ring
    have hden_ne : (dupDen E).eval (X / D) ≠ 0 := fun h0 ↦
      (WeierstrassCurve.Affine.den_duplication_eq_zero_iff h.left).not.mpr hy (by rw [hden_id, h0, mul_zero])
    rw [hnum_id, hden_id]; field_simp [hD, hden_ne]

/-- **Uniform doubling bound** for `normNaiveHeight` across all quadratic twists `E_D` (`D ≠ 0`). -/
private theorem exists_uniform_dup_bound :
    ∃ C_dup : ℝ, 0 ≤ C_dup ∧ ∀ (D : ℚ), D ≠ 0 → ∀ P : (E.twistCurve D).toAffine.Point,
      |normNaiveHeight E D (2 • P) - 4 * normNaiveHeight E D P| ≤ C_dup := by
  obtain ⟨C₀, hC₀⟩ := abs_logHeight₁_eval_div_sub_le (dupNum E) (dupDen E) (isCoprime_dupNum_dupDen E)
  have hmax : max (dupNum E).natDegree (dupDen E).natDegree = 4 := by rw [dupNum_natDegree, dupDen_natDegree]; rfl
  refine ⟨max C₀ 0, le_max_right _ _, fun D hD P ↦ ?_⟩
  cases P with
  | zero => simp [← Point.zero_def]
  | some X Y h =>
    rw [normNaiveHeight_two_nsmul_some E hD h, normNaiveHeight_some]
    have h1 := hC₀ (X / D); rw [hmax] at h1; norm_num at h1; exact h1.trans (le_max_left _ _)

/-- **Uniform canonical-vs-normalized-naive height bound**, independent of the twist `D ≠ 0`. -/
private theorem exists_uniform_canonicalHeight_sub_normNaiveHeight_le :
    ∃ C_unif : ℝ, 0 ≤ C_unif ∧ ∀ (D : ℚ), D ≠ 0 → ∀ P : (E.twistCurve D).toAffine.Point,
      |P.canonicalHeight - normNaiveHeight E D P| ≤ C_unif := by
  obtain ⟨C_dup, _, hC_dup⟩ := exists_uniform_dup_bound E
  refine ⟨C_dup / 4 / (1 - 1 / 4), by positivity, fun D hD P ↦ ?_⟩
  have hstep : ∀ n : ℕ, dist (normNaiveHeight E D ((2 ^ n) • P) / 4 ^ n)
      (normNaiveHeight E D ((2 ^ (n + 1)) • P) / 4 ^ (n + 1)) ≤ C_dup / 4 * (1 / 4 : ℝ) ^ n := fun n ↦ by
    have key : ((2 : ℕ) ^ (n + 1)) • P = 2 • (((2 : ℕ) ^ n) • P) := by rw [smul_smul]; congr 1; ring
    have e : normNaiveHeight E D ((2 ^ n) • P) / 4 ^ n - normNaiveHeight E D ((2 ^ (n + 1)) • P) / 4 ^ (n + 1) =
        (4 * normNaiveHeight E D ((2 ^ n) • P) - normNaiveHeight E D (2 • ((2 ^ n) • P))) / 4 ^ (n + 1) := by
      rw [key]; field_simp [pow_succ]; ring
    rw [Real.dist_eq, e, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 4 ^ (n + 1)),
      div_le_iff₀ (by positivity : (0 : ℝ) < 4 ^ (n + 1))]
    have h1 : ((1 : ℝ) / 4) ^ n * 4 ^ n = 1 := by rw [← mul_pow]; norm_num
    calc |4 * normNaiveHeight E D ((2 ^ n) • P) - normNaiveHeight E D (2 • ((2 ^ n) • P))|
        ≤ C_dup := by rw [abs_sub_comm]; exact hC_dup D hD ((2 ^ n) • P)
      _ = C_dup / 4 * (1 / 4 : ℝ) ^ n * 4 ^ (n + 1) := by linear_combination (-C_dup) * h1
  simpa [Real.dist_eq, abs_sub_comm] using
    dist_le_of_le_geometric_of_tendsto₀ (1 / 4) (C_dup / 4) (by norm_num)
      hstep (tendsto_normNaiveHeight_two_pow_nsmul_div_four_pow E hD P)

end UniformCanonicalHeight

/-! ## Part 3: Specialization of Mestre's two points and parity cancellation of the pairing -/

section MestrePoints

variable (E : EllipticModelℤ)

section WithS

variable (s : ℚ)

/-- Specialization `D(s) = g(s) ∈ ℚ` of Mestre's degree-14 polynomial. -/
private noncomputable def mestreD : ℚ := (mestreG E).eval₂ (Int.castRingHom ℚ) s

private lemma mestreD_eq : mestreD E s = -(E.a : ℚ) * (E.b : ℚ) * (s ^ 2 + 1) *
    ((E.b : ℚ) ^ 2 * (s ^ 4 + s ^ 2 + 1) ^ 3 + (E.a : ℚ) ^ 3 * s ^ 4 * (s ^ 2 + 1) ^ 2) := by
  simp only [mestreD, mestreG, mestreH, mestreN, eval₂_mul, eval₂_add, eval₂_pow, eval₂_C, eval₂_X, eval₂_one]
  simp only [eq_intCast, Int.cast_mul, Int.cast_neg, Int.cast_pow]

private lemma mestreD_neg : mestreD E (-s) = mestreD E s := by simp only [mestreD_eq]; ring

private def mestreX₁ : ℚ := -(E.b : ℚ) * (s ^ 4 + s ^ 2 + 1) / ((E.a : ℚ) * s ^ 2 * (s ^ 2 + 1))
private def mestreR₁ : ℚ := 1 / ((E.a : ℚ) ^ 2 * s ^ 3 * (s ^ 2 + 1) ^ 2)
private def mestreX₂ : ℚ := -(E.b : ℚ) * (s ^ 4 + s ^ 2 + 1) / ((E.a : ℚ) * (s ^ 2 + 1))
private def mestreR₂ : ℚ := 1 / ((E.a : ℚ) ^ 2 * (s ^ 2 + 1) ^ 2)

private lemma mestreX₁_neg : mestreX₁ E (-s) = mestreX₁ E s := by dsimp only [mestreX₁]; ring
private lemma mestreR₁_neg : mestreR₁ E (-s) = -mestreR₁ E s := by dsimp only [mestreR₁]; rw [← div_neg]; congr 1; ring
private lemma mestreX₂_neg : mestreX₂ E (-s) = mestreX₂ E s := by dsimp only [mestreX₂]; ring
private lemma mestreR₂_neg : mestreR₂ E (-s) = mestreR₂ E s := by dsimp only [mestreR₂]; ring

private lemma mestreX₁_eq_eval_div : mestreX₁ E s =
    ((mestreXNum₁ E).map (Int.castRingHom ℚ)).eval s / ((mestreXDen₁ E).map (Int.castRingHom ℚ)).eval s := by
  simp [mestreX₁, mestreXNum₁, mestreXDen₁, mestreN, mestreH]

private lemma mestreX₂_eq_eval_div : mestreX₂ E s =
    ((mestreXNum₂ E).map (Int.castRingHom ℚ)).eval s / ((mestreXDen₂ E).map (Int.castRingHom ℚ)).eval s := by
  simp [mestreX₂, mestreXNum₂, mestreXDen₂, mestreN, mestreH]

end WithS

section WithA

variable (ha : E.a ≠ 0)
include ha

private lemma mestre₁_alg_eq {s : ℚ} (hs : s ≠ 0) :
    mestreD E s * (mestreR₁ E s) ^ 2 = (mestreX₁ E s) ^ 3 + (E.a : ℚ) * mestreX₁ E s + (E.b : ℚ) := by
  have haq : (E.a : ℚ) ≠ 0 := Int.cast_ne_zero.mpr ha
  rw [mestreD_eq]; dsimp only [mestreX₁, mestreR₁]; field_simp [haq, hs, (by positivity : s ^ 2 + 1 ≠ 0)]; ring

private lemma mestre₂_alg_eq (s : ℚ) :
    mestreD E s * (mestreR₂ E s) ^ 2 = (mestreX₂ E s) ^ 3 + (E.a : ℚ) * mestreX₂ E s + (E.b : ℚ) := by
  have haq : (E.a : ℚ) ≠ 0 := Int.cast_ne_zero.mpr ha
  rw [mestreD_eq]; dsimp only [mestreX₂, mestreR₂]; field_simp [haq, (by positivity : s ^ 2 + 1 ≠ 0)]; ring

private lemma mestrePt₁_eq {D s : ℚ} (hs : s ≠ 0) (hDeq : D = mestreD E s) :
    (E.twistCurve D).toAffine.Equation (D * mestreX₁ E s) (D ^ 2 * mestreR₁ E s) := by
  rw [WeierstrassCurve.Affine.equation_iff]; simp only [EllipticModelℤ.twistCurve, zero_mul, add_zero]
  have hid := mestre₁_alg_eq E ha hs; rw [← hDeq] at hid; linear_combination D ^ 3 * hid

private lemma mestrePt₂_eq {D s : ℚ} (hDeq : D = mestreD E s) :
    (E.twistCurve D).toAffine.Equation (D * mestreX₂ E s) (D ^ 2 * mestreR₂ E s) := by
  rw [WeierstrassCurve.Affine.equation_iff]; simp only [EllipticModelℤ.twistCurve, zero_mul, add_zero]
  have hid := mestre₂_alg_eq E ha s; rw [← hDeq] at hid; linear_combination D ^ 3 * hid

/-- First specialized Mestre point `P₁(s)` on `E.twistCurve D` (for `D = g(s) ≠ 0`, `s ≠ 0`). -/
private def mestrePt₁ {D s : ℚ} (hs : s ≠ 0) (hD : D ≠ 0) (hDeq : D = mestreD E s) :
    (E.twistCurve D).toAffine.Point :=
  haveI : (E.twistCurve D).toAffine.IsElliptic := E.isElliptic_twist_of_charZero hD
  Point.mk (mestrePt₁_eq E ha hs hDeq)

/-- Second specialized Mestre point `P₂(s)` on `E.twistCurve D` (for `D = g(s) ≠ 0`). -/
private def mestrePt₂ {D s : ℚ} (hD : D ≠ 0) (hDeq : D = mestreD E s) :
    (E.twistCurve D).toAffine.Point :=
  haveI : (E.twistCurve D).toAffine.IsElliptic := E.isElliptic_twist_of_charZero hD
  Point.mk (mestrePt₂_eq E ha hDeq)

private lemma mestrePt₁_neg_param {D s : ℚ} (hs : s ≠ 0) (hD : D ≠ 0) (hDeq : D = mestreD E s) :
    mestrePt₁ E ha (neg_ne_zero.mpr hs) hD (hDeq.trans (mestreD_neg E s).symm) = -(mestrePt₁ E ha hs hD hDeq) := by
  dsimp only [mestrePt₁, Point.mk]; rw [Point.neg_some]
  simp only [WeierstrassCurve.Affine.negY, EllipticModelℤ.twistCurve, zero_mul, sub_zero,
    mestreX₁_neg, mestreR₁_neg, mul_neg]

private lemma mestrePt₂_neg_param {D s : ℚ} (hD : D ≠ 0) (hDeq : D = mestreD E s) :
    mestrePt₂ E ha hD (hDeq.trans (mestreD_neg E s).symm) = mestrePt₂ E ha hD hDeq := by
  simp only [mestrePt₂, Point.mk, mestreX₂_neg, mestreR₂_neg]

private lemma normNaiveHeight_mestrePt₁ {D s : ℚ} (hs : s ≠ 0) (hD : D ≠ 0) (hDeq : D = mestreD E s) :
    normNaiveHeight E D (mestrePt₁ E ha hs hD hDeq) = Height.logHeight₁ (mestreX₁ E s) := by
  simp [mestrePt₁, Point.mk, mul_div_cancel_left₀ _ hD]

private lemma normNaiveHeight_mestrePt₂ {D s : ℚ} (hD : D ≠ 0) (hDeq : D = mestreD E s) :
    normNaiveHeight E D (mestrePt₂ E ha hD hDeq) = Height.logHeight₁ (mestreX₂ E s) := by
  simp [mestrePt₂, Point.mk, mul_div_cancel_left₀ _ hD]

end WithA

/-- Raw numerator of `X(P₁(s) + P₂(s)) / D` as a polynomial in `s`. -/
private noncomputable def mestreSumNum : ℚ[X] :=
  -(mestreQ E).map (Int.castRingHom ℚ) * (1 - X ^ 3) ^ 2 +
    C ((E.b : ℚ) ^ 2) * mestreH.map (Int.castRingHom ℚ) *
      (mestreN.map (Int.castRingHom ℚ)) ^ 3 * (X ^ 2 - 1) ^ 2

/-- Raw denominator of `X(P₁(s) + P₂(s)) / D` as a polynomial in `s`. -/
private noncomputable def mestreSumDen : ℚ[X] :=
  C ((E.a : ℚ) * (E.b : ℚ)) * X ^ 2 * mestreH.map (Int.castRingHom ℚ) *
    (mestreN.map (Int.castRingHom ℚ)) ^ 2 * (X ^ 2 - 1) ^ 2

private lemma mestreX₁_sub_mestreX₂ (ha : E.a ≠ 0) {s : ℚ} (hs0 : s ≠ 0) :
    mestreX₁ E s - mestreX₂ E s =
      (E.b : ℚ) * (s ^ 4 + s ^ 2 + 1) * (s ^ 2 - 1) / ((E.a : ℚ) * s ^ 2 * (s ^ 2 + 1)) := by
  have haq : (E.a : ℚ) ≠ 0 := Int.cast_ne_zero.mpr ha
  have hh : s ^ 2 + 1 ≠ 0 := by positivity
  dsimp only [mestreX₁, mestreX₂]; field_simp [haq, hs0, hh]; ring

private lemma sq_sub_one_ne_zero {s : ℚ} (hs1 : s ≠ 1) (hsm1 : s ≠ -1) : s ^ 2 - 1 ≠ 0 :=
  fun h ↦ by rcases sq_eq_one_iff.mp (sub_eq_zero.mp h) with rfl | rfl <;> [exact hs1 rfl; exact hsm1 rfl]

section WithAB

variable (ha : E.a ≠ 0) (hb : E.b ≠ 0)
include ha hb

private lemma mestreSumDen_eval_ne_zero {s : ℚ} (hs0 : s ≠ 0) (hs1 : s ≠ 1) (hsm1 : s ≠ -1) :
    (mestreSumDen E).eval s ≠ 0 := by
  simp only [mestreSumDen, mestreH, mestreN, Polynomial.map_add, Polynomial.map_pow,
    Polynomial.map_X, Polynomial.map_one, eval_mul, eval_add, eval_sub, eval_pow, eval_C, eval_X, eval_one]
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (Int.cast_ne_zero.mpr ha)
    (Int.cast_ne_zero.mpr hb)) (pow_ne_zero 2 hs0)) (by positivity)) (pow_ne_zero 2 (by positivity)))
    (pow_ne_zero 2 (sq_sub_one_ne_zero hs1 hsm1))

private lemma mestreX₁_ne_mestreX₂ {s : ℚ} (hs0 : s ≠ 0) (hs1 : s ≠ 1) (hsm1 : s ≠ -1) :
    mestreX₁ E s ≠ mestreX₂ E s := fun heq ↦ by
  have hsub : mestreX₁ E s - mestreX₂ E s = 0 := sub_eq_zero.mpr heq
  rw [mestreX₁_sub_mestreX₂ E ha hs0, div_eq_zero_iff] at hsub
  rcases hsub with hnum0 | hden
  · exact mul_ne_zero (mul_ne_zero (Int.cast_ne_zero.mpr hb) (by positivity)) (sq_sub_one_ne_zero hs1 hsm1) hnum0
  · exact mul_ne_zero (mul_ne_zero (Int.cast_ne_zero.mpr ha) (pow_ne_zero 2 hs0)) (by positivity) hden

/-- Explicit rational-function formula for `normNaiveHeight E D (P₁(s) + P₂(s))` away from `s ∈ {0, 1, -1}`. -/
private lemma normNaiveHeight_mestrePt₁_add_mestrePt₂ {D s : ℚ}
    (hs0 : s ≠ 0) (hs1 : s ≠ 1) (hsm1 : s ≠ -1) (hD : D ≠ 0) (hDeq : D = mestreD E s) :
    normNaiveHeight E D (mestrePt₁ E ha hs0 hD hDeq + mestrePt₂ E ha hD hDeq) =
      Height.logHeight₁ ((mestreSumNum E).eval s / (mestreSumDen E).eval s) := by
  have hxne : D * mestreX₁ E s ≠ D * mestreX₂ E s :=
    fun h ↦ mestreX₁_ne_mestreX₂ E ha hb hs0 hs1 hsm1 (mul_left_cancel₀ hD h)
  have : (E.twistCurve D).toAffine.IsElliptic := E.isElliptic_twist_of_charZero hD
  have hadd : mestrePt₁ E ha hs0 hD hDeq + mestrePt₂ E ha hD hDeq =
      Point.some _ _ (WeierstrassCurve.Affine.nonsingular_add
        (WeierstrassCurve.Affine.equation_iff_nonsingular.mp (mestrePt₁_eq E ha hs0 hDeq))
        (WeierstrassCurve.Affine.equation_iff_nonsingular.mp (mestrePt₂_eq E ha hDeq))
        (fun hxy ↦ hxne hxy.1)) := Point.add_of_X_ne hxne
  rw [hadd, normNaiveHeight_some, WeierstrassCurve.Affine.addX_of_X_ne hxne]
  congr 1; simp only [EllipticModelℤ.twistCurve, zero_mul, add_zero, zero_add]
  have haq : (E.a : ℚ) ≠ 0 := Int.cast_ne_zero.mpr ha
  have hbq : (E.b : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hb
  have hh : s ^ 2 + 1 ≠ 0 := by positivity
  have hN : s ^ 4 + s ^ 2 + 1 ≠ 0 := by positivity
  have hs2 := sq_sub_one_ne_zero hs1 hsm1
  have hstep1 :
      ((D ^ 2 * mestreR₁ E s - D ^ 2 * mestreR₂ E s) ^ 2 -
        (D * mestreX₁ E s + D * mestreX₂ E s) * (D * mestreX₁ E s - D * mestreX₂ E s) ^ 2) /
          (D * mestreX₁ E s - D * mestreX₂ E s) ^ 2 / D =
      D * ((mestreR₁ E s - mestreR₂ E s) / (mestreX₁ E s - mestreX₂ E s)) ^ 2 -
        (mestreX₁ E s + mestreX₂ E s) := by
    field_simp [hD, sub_ne_zero.mpr hxne, sub_ne_zero.mpr (mestreX₁_ne_mestreX₂ E ha hb hs0 hs1 hsm1)]
  have hrdiff : mestreR₁ E s - mestreR₂ E s = (1 - s ^ 3) / ((E.a : ℚ) ^ 2 * s ^ 3 * (s ^ 2 + 1) ^ 2) := by
    dsimp only [mestreR₁, mestreR₂]; field_simp [haq, hs0, hh]
  have hxsum : mestreX₁ E s + mestreX₂ E s = -(E.b : ℚ) * (s ^ 4 + s ^ 2 + 1) / ((E.a : ℚ) * s ^ 2) := by
    dsimp only [mestreX₁, mestreX₂]; field_simp [haq, hs0, hh]; ring
  rw [hstep1, mestreX₁_sub_mestreX₂ E ha hs0, hrdiff, hxsum, hDeq, mestreD_eq]
  simp only [mestreSumNum, mestreSumDen, mestreQ, mestreH, mestreN, Polynomial.map_add,
    Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_C, Polynomial.map_X,
    Polynomial.map_one, eval_add, eval_sub, eval_neg, eval_mul, eval_pow, eval_C, eval_X, eval_one]
  simp only [eq_intCast, Int.cast_pow]; field_simp [haq, hbq, hs0, hh, hN, hs2]; ring

/-- Uniform bound on `|ĥ(P₁(s) + P₂(s)) - ĥ(P₁(s) - P₂(s))|` via parity cancellation `s ↦ -s`. -/
private theorem exists_mestre_pairing_diff_bound :
    ∃ C_pair : ℝ, 0 ≤ C_pair ∧ ∀ (s : ℚ) (hs0 : s ≠ 0), s ≠ 1 → s ≠ -1 →
      ∀ (hD : mestreD E s ≠ 0),
        |(mestrePt₁ E ha (D := mestreD E s) hs0 hD rfl + mestrePt₂ E ha (D := mestreD E s) hD rfl).canonicalHeight -
          (mestrePt₁ E ha (D := mestreD E s) hs0 hD rfl - mestrePt₂ E ha (D := mestreD E s) hD rfl).canonicalHeight| ≤ C_pair := by
  set A_raw := mestreSumNum E
  set B_raw := mestreSumDen E
  have hB_raw_ne : B_raw ≠ 0 := fun h0 ↦ by
    have hev := mestreSumDen_eval_ne_zero E ha hb (s := 2) (by norm_num) (by norm_num) (by norm_num)
    simp [B_raw, h0] at hev
  set G := EuclideanDomain.gcd A_raw B_raw
  obtain ⟨A_red, hA_fac⟩ : G ∣ A_raw := EuclideanDomain.gcd_dvd_left A_raw B_raw
  obtain ⟨B_red, hB_fac⟩ : G ∣ B_raw := EuclideanDomain.gcd_dvd_right A_raw B_raw
  have hG_ne : G ≠ 0 := fun h0 ↦ hB_raw_ne (by rwa [h0, zero_mul] at hB_fac)
  have hcop_red : IsCoprime A_red B_red := by
    let u := EuclideanDomain.gcdA A_raw B_raw
    let v := EuclideanDomain.gcdB A_raw B_raw
    have hgcd : G = A_raw * u + B_raw * v := EuclideanDomain.gcd_eq_gcd_ab A_raw B_raw
    rw [hA_fac, hB_fac] at hgcd
    exact ⟨u, v, mul_left_cancel₀ hG_ne (by linear_combination -hgcd)⟩
  obtain ⟨C₃, hC₃⟩ := abs_logHeight₁_eval_div_sub_le A_red B_red hcop_red
  obtain ⟨C_unif, _, hC_unif⟩ := exists_uniform_canonicalHeight_sub_normNaiveHeight_le E
  let d_sum : ℕ := max A_red.natDegree B_red.natDegree
  have hsum_approx : ∀ (t : ℚ) (ht0 : t ≠ 0) (ht1 : t ≠ 1) (htm1 : t ≠ -1)
      {D : ℚ} (hD : D ≠ 0) (hDeq : D = mestreD E t),
      |(mestrePt₁ E ha ht0 hD hDeq + mestrePt₂ E ha hD hDeq).canonicalHeight -
          (d_sum : ℝ) * Height.logHeight₁ t| ≤ max C₃ 0 + C_unif := fun t ht0 ht1 htm1 D hD hDeq ↦ by
    have hG_ev_ne : G.eval t ≠ 0 := fun h0 ↦ mestreSumDen_eval_ne_zero E ha hb ht0 ht1 htm1
      (by rw [show mestreSumDen E = G * B_red from hB_fac, eval_mul, h0, zero_mul])
    have hrat : (mestreSumNum E).eval t / (mestreSumDen E).eval t = A_red.eval t / B_red.eval t := by
      rw [show mestreSumNum E = G * A_red from hA_fac, show mestreSumDen E = G * B_red from hB_fac,
        eval_mul, eval_mul, mul_div_mul_left _ _ hG_ev_ne]
    have h1 := hC_unif D hD (mestrePt₁ E ha ht0 hD hDeq + mestrePt₂ E ha hD hDeq)
    have h2 := (hC₃ t).trans (le_max_left C₃ 0)
    rw [normNaiveHeight_mestrePt₁_add_mestrePt₂ E ha hb ht0 ht1 htm1 hD hDeq, hrat] at h1
    rw [abs_sub_le_iff] at h1 h2 ⊢; constructor <;> linarith
  refine ⟨2 * (max C₃ 0 + C_unif), by positivity, fun s hs0 hs1 hsm1 hD ↦ ?_⟩
  set D := mestreD E s
  have hpos := hsum_approx s hs0 hs1 hsm1 hD rfl
  have hDeq_neg : D = mestreD E (-s) := (mestreD_neg E s).symm
  have hneg := hsum_approx (-s) (neg_ne_zero.mpr hs0) (fun h ↦ hsm1 (by linarith))
    (fun h ↦ hs1 (by linarith)) hD hDeq_neg
  rw [Height.logHeight₁_neg] at hneg
  have hsub_eq : (mestrePt₁ E ha hs0 hD rfl - mestrePt₂ E ha hD rfl).canonicalHeight =
      (mestrePt₁ E ha (neg_ne_zero.mpr hs0) hD hDeq_neg + mestrePt₂ E ha hD hDeq_neg).canonicalHeight := by
    rw [mestrePt₁_neg_param E ha hs0 hD rfl, mestrePt₂_neg_param E ha hD rfl,
      show -(mestrePt₁ E ha hs0 hD rfl) + mestrePt₂ E ha hD rfl =
        -(mestrePt₁ E ha hs0 hD rfl - mestrePt₂ E ha hD rfl) by abel, Point.canonicalHeight_neg]
  rw [hsub_eq]; rw [abs_sub_le_iff] at hpos hneg ⊢; constructor <;> linarith

end WithAB

end MestrePoints

/-! ## Part 4: Positive-definite quadratic form and linear independence -/

section RankLowerBound

variable {W : WeierstrassCurve ℚ} [W.toAffine.IsElliptic]

/-- Expansion of the canonical height of a `ℤ`-linear combination `m₁ • P + m₂ • Q`. -/
private lemma canonicalHeight_zsmul_add_zsmul (P Q : W.toAffine.Point) (m₁ m₂ : ℤ) :
    (m₁ • P + m₂ • Q).canonicalHeight = (m₁ : ℝ) ^ 2 * P.canonicalHeight +
      2 * (m₁ : ℝ) * (m₂ : ℝ) * neronTatePairing W.toAffine P Q + (m₂ : ℝ) ^ 2 * Q.canonicalHeight := by
  rw [← neronTatePairing_self (W := W.toAffine)]
  simp only [map_add, LinearMap.add_apply, map_zsmul, LinearMap.smul_apply, zsmul_eq_mul,
    neronTatePairing_self, neronTatePairing_comm (W := W.toAffine) Q P]; ring

private lemma four_mul_neronTatePairing (P Q : W.toAffine.Point) :
    4 * neronTatePairing W.toAffine P Q = (P + Q).canonicalHeight - (P - Q).canonicalHeight := by
  linarith [neronTatePairing_apply (W := W.toAffine) P Q, Point.canonicalHeight_parallelogram_law P Q]

/-- If `ĥ(P), ĥ(Q) > |⟨P, Q⟩|` (in particular `ĥ(P), ĥ(Q) > C / 4` where
`|ĥ(P + Q) - ĥ(P - Q)| ≤ C`), then `P` and `Q` are `ℤ`-linearly independent. -/
private lemma linearIndependent_of_canonicalHeight_bounds {P Q : W.toAffine.Point} {C : ℝ}
    (hP : C / 4 < P.canonicalHeight) (hQ : C / 4 < Q.canonicalHeight)
    (hpair : |(P + Q).canonicalHeight - (P - Q).canonicalHeight| ≤ C) :
    LinearIndependent ℤ ![P, Q] := by
  rw [Fintype.linearIndependent_iff]; intro g hg
  simp only [Fin.sum_univ_two, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one] at hg
  have h0 : (g 0 • P + g 1 • Q).canonicalHeight = 0 := by rw [hg, Point.canonicalHeight_zero]
  rw [canonicalHeight_zsmul_add_zsmul] at h0
  have hnt : |neronTatePairing W.toAffine P Q| ≤ C / 4 := by
    rw [← four_mul_neronTatePairing P Q, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4)] at hpair; linarith
  have hcross : 2 * (g 0 : ℝ) * (g 1 : ℝ) * neronTatePairing W.toAffine P Q ≥
      -((g 0 : ℝ) ^ 2 + (g 1 : ℝ) ^ 2) * (C / 4) := by
    have habs_le : |2 * (g 0 : ℝ) * (g 1 : ℝ)| ≤ (g 0 : ℝ) ^ 2 + (g 1 : ℝ) ^ 2 := abs_le.mpr
      ⟨by nlinarith [sq_nonneg ((g 0 : ℝ) + (g 1 : ℝ))], by nlinarith [sq_nonneg ((g 0 : ℝ) - (g 1 : ℝ))]⟩
    have hprod : |2 * (g 0 : ℝ) * (g 1 : ℝ) * neronTatePairing W.toAffine P Q| ≤
        ((g 0 : ℝ) ^ 2 + (g 1 : ℝ) ^ 2) * (C / 4) := by
      rw [abs_mul]; exact mul_le_mul habs_le hnt (abs_nonneg _) (by positivity)
    linarith [(abs_le.mp hprod).1]
  have hsq_zero : (g 0 : ℝ) ^ 2 + (g 1 : ℝ) ^ 2 = 0 := by
    by_contra hne
    have hpos : 0 < (g 0 : ℝ) ^ 2 + (g 1 : ℝ) ^ 2 := lt_of_le_of_ne (by positivity) (Ne.symm hne)
    set δ := min (P.canonicalHeight - C / 4) (Q.canonicalHeight - C / 4)
    have hlb : δ * ((g 0 : ℝ) ^ 2 + (g 1 : ℝ) ^ 2) ≤ (g 0 : ℝ) ^ 2 * P.canonicalHeight +
        2 * (g 0 : ℝ) * (g 1 : ℝ) * neronTatePairing W.toAffine P Q + (g 1 : ℝ) ^ 2 * Q.canonicalHeight := by
      nlinarith [min_le_left (P.canonicalHeight - C / 4) (Q.canonicalHeight - C / 4),
        min_le_right (P.canonicalHeight - C / 4) (Q.canonicalHeight - C / 4),
        sq_nonneg (g 0 : ℝ), sq_nonneg (g 1 : ℝ)]
    linarith [mul_pos (lt_min (by linarith) (by linarith) : 0 < δ) hpos]
  intro i; fin_cases i
  · exact_mod_cast (by nlinarith [sq_nonneg (g 0 : ℝ), sq_nonneg (g 1 : ℝ)] : (g 0 : ℝ) = 0)
  · exact_mod_cast (by nlinarith [sq_nonneg (g 0 : ℝ), sq_nonneg (g 1 : ℝ)] : (g 1 : ℝ) = 0)

end RankLowerBound

public section

/-- **Stewart–Top (`[27, Lem. 1 & Thm. 3]`)**: For any short-Weierstrass elliptic curve
`E : y² = x³ + a x + b` over `ℤ` with `a ≠ 0` and `b ≠ 0`, Mestre's quadratic twist family
`E_{g(s)}/ℚ` has Mordell–Weil rank at least `2` for all `s ∈ ℚ` outside a finite set `badS`
(whenever `g(s) ≠ 0`). -/
theorem mestre_rank_at_least_two_off_finite
    (E : EllipticModelℤ) (ha : E.a ≠ 0) (hb : E.b ≠ 0) :
    ∃ badS : Finset ℚ, ∀ s : ℚ, s ∉ badS →
      let D := (mestreG E).eval₂ (Int.castRingHom ℚ) s
      D ≠ 0 → HasRankAtLeastTwo (E.twistCurve D) := by
  have haq : (E.a : ℚ) ≠ 0 := Int.cast_ne_zero.mpr ha
  have hbq : (E.b : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hb
  obtain ⟨C_unif, _, hC_unif⟩ := exists_uniform_canonicalHeight_sub_normNaiveHeight_le E
  obtain ⟨C₁, hC₁⟩ := abs_logHeight₁_eval_div_sub_le ((mestreXNum₁ E).map (Int.castRingHom ℚ))
    ((mestreXDen₁ E).map (Int.castRingHom ℚ)) (mestre_isCoprime_one E haq hbq)
  obtain ⟨C₂, hC₂⟩ := abs_logHeight₁_eval_div_sub_le ((mestreXNum₂ E).map (Int.castRingHom ℚ))
    ((mestreXDen₂ E).map (Int.castRingHom ℚ)) (mestre_isCoprime_two E haq hbq)
  have hdeg₁ : max ((mestreXNum₁ E).map (Int.castRingHom ℚ)).natDegree
      ((mestreXDen₁ E).map (Int.castRingHom ℚ)).natDegree = 4 := by
    rw [(mestreXNum_map_natDegree_and_lc (R := ℚ) E hbq).1, (mestreXDen₁_map_natDegree_and_lc (R := ℚ) E haq).1]; rfl
  have hdeg₂ : max ((mestreXNum₂ E).map (Int.castRingHom ℚ)).natDegree
      ((mestreXDen₂ E).map (Int.castRingHom ℚ)).natDegree = 4 := by
    rw [show ((mestreXNum₂ E).map (Int.castRingHom ℚ)).natDegree = 4 from
        (mestreXNum_map_natDegree_and_lc (R := ℚ) E hbq).1,
      (mestreXDen₂_map_natDegree_and_lc (R := ℚ) E haq).1]; rfl
  obtain ⟨C_pair, _, hC_pair⟩ := exists_mestre_pairing_diff_bound E ha hb
  let B₀ : ℝ := (max C₁ C₂ + C_unif + C_pair / 4 + 1) / 4
  let finLow : Finset ℚ := (NumberField.finite_setOfPred_logHeight₁_le ℚ B₀).toFinset
  refine ⟨({0, 1, -1} : Finset ℚ) ∪ finLow, fun s hs hD ↦ ?_⟩
  set D : ℚ := mestreD E s
  have hs0 : s ≠ 0 := fun h ↦ hs (by simp [h])
  have hs1 : s ≠ 1 := fun h ↦ hs (by simp [h])
  have hsm1 : s ≠ -1 := fun h ↦ hs (by simp [h])
  have hs_height : B₀ < Height.logHeight₁ s := by
    by_contra hle; exact hs (Finset.mem_union_right _ (by simpa [finLow] using not_lt.mp hle))
  have : (E.twistCurve D).toAffine.IsElliptic := E.isElliptic_twist_of_charZero hD
  let P₁ := mestrePt₁ E ha (D := D) hs0 hD rfl
  let P₂ := mestrePt₂ E ha (D := D) hD rfl
  have h_can : ∀ {P : (E.twistCurve D).toAffine.Point} {x C : ℝ},
      |P.canonicalHeight - normNaiveHeight E D P| ≤ C_unif → |x - 4 * Height.logHeight₁ s| ≤ C →
      normNaiveHeight E D P = x → C ≤ max C₁ C₂ → C_pair / 4 < P.canonicalHeight := by
    intro P x C h1 h2 hnh hmax
    rw [← hnh, abs_sub_le_iff] at h2; rw [abs_sub_le_iff] at h1; dsimp only [B₀] at hs_height; linarith
  exact ⟨P₁, P₂, linearIndependent_of_canonicalHeight_bounds
    (h_can (hC_unif D hD P₁) (by simpa [hdeg₁, mestreX₁_eq_eval_div] using hC₁ s)
      (normNaiveHeight_mestrePt₁ E ha hs0 hD rfl) (le_max_left _ _))
    (h_can (hC_unif D hD P₂) (by simpa [hdeg₂, mestreX₂_eq_eval_div] using hC₂ s)
      (normNaiveHeight_mestrePt₂ E ha hD rfl) (le_max_right _ _))
    (hC_pair s hs0 hs1 hsm1 hD)⟩

end

end Kummer
