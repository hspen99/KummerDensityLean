/-
Copyright (c) 2026 Kummer Formalisation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Kummer.Section7.MestreForm
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Nat.Squarefree
import Mathlib.NumberTheory.SumTwoSquares
import TauCeti.NumberTheory.Chebotarev.PrimeCounting.PrimesCongruent
import TauCeti.NumberTheory.NumberField.Ideal.IntegersRat

/-!
# Section 7 (part 4): Squarefree values of Mestre's binary form in congruence classes

This file proves `Kummer.mestre_squarefree_values_congruence` (eliminating
`StewartTopTwistCount.squarefree_values_congruence`, `[27, Thm. 2]`): for any short-Weierstrass
elliptic curve `E : y² = x³ + a x + b` over `ℤ` with `a ≠ 0` and `b ≠ 0`, any odd prime `p`
with `p ∤ a b (4 a³ + 27 b²)`, and any `s₀ ∈ ℤ` with `p ∤ g(s₀)`, the binary degree-`14` form
`F(u, v) = mestreBinaryForm E u v` hits `≫_{E,p} T^{1/7} / (log T)²` distinct squarefree values
`D` with `0 < |D| < T` at pairs `(u, v) ≡ (s₀, 1) (mod p²)`.

## Proof outline
1. **Factorization and polynomial bound**: `F(u, v) = -a b (u² + v²) Q_hom(u, v)` satisfies
   `(u² + v²) ∣ (Q_hom(u, v) - b² v¹²)` and `|F(u, v)| ≤ M_E B¹⁴` for `|u|, |v| ≤ B`.
2. **Pair-of-primes construction**: For distinct sufficiently large primes `q₁ < q₂` with
   `q₁ ≡ q₂ ≡ 1 (mod 4)` in `(η B, 2 η B]`, Fermat's sum-of-two-squares theorem represents
   `q₁ q₂ = A² + B_im²`. Choosing `(c, d) ∈ [0, p²)²` appropriately via `(q₁ q₂)⁻¹ mod p²`
   produces `(u, v) = (c A - d B_im, c B_im + d A) ≡ (s₀, 1) (mod p²)` with
   `u² + v² = (c² + d²) q₁ q₂`, `|u|, |v| ≤ B`, and exact first-power divisibility
   `qᵢ ∥ F(u, v)` for both `i = 1, 2`. Hence the squarefree kernel `D` of `F(u, v)` is divisible
   by both `q₁` and `q₂`, with `0 < |D| < T`.
3. **Prime counting in `1 mod 4` and fiber bound**: Using TauCeti's prime number theorem in
   arithmetic progressions (`tendsto_primeCount_primesCongruent 4 1`), there are
   `≫ η B / log(η B)` primes `q ≡ 1 (mod 4)` in `(η B, 2 η B]`, giving `≫ T^{1/7} / (log T)²`
   ordered pairs `(q₁, q₂)`. Since `|D| < T ≤ (η B)¹⁵`, each `D` is divisible by at most `14`
   primes from `(η B, 2 η B]`, so each fiber has size `≤ 196`, yielding the desired lower bound.
-/

open Filter Polynomial
open scoped Classical NumberField Topology

namespace Kummer

/-! ## Part 1: Factorization, divisibility, and polynomial bound for `mestreBinaryForm` -/

section BinaryFormAlgebra

section UV

variable (E : EllipticModelℤ) (u v : ℤ)

/-- The homogeneous degree-12 factor `Q_hom(u, v)` of `mestreBinaryForm E u v`. -/
private def mestreQHom : ℤ :=
  E.b ^ 2 * (u ^ 4 + u ^ 2 * v ^ 2 + v ^ 4) ^ 3 +
    E.a ^ 3 * u ^ 4 * v ^ 4 * (u ^ 2 + v ^ 2) ^ 2

private lemma mestreBinaryForm_eq_mul_QHom :
    mestreBinaryForm E u v = -E.a * E.b * (u ^ 2 + v ^ 2) * mestreQHom E u v := rfl

private lemma sq_add_sq_dvd_mestreQHom_sub :
    (u ^ 2 + v ^ 2) ∣ (mestreQHom E u v - E.b ^ 2 * v ^ 12) := by
  refine ⟨E.b ^ 2 * u ^ 2 * (3 * v ^ 8 + 3 * v ^ 4 * u ^ 2 * (u ^ 2 + v ^ 2) +
      u ^ 4 * (u ^ 2 + v ^ 2) ^ 2) + E.a ^ 3 * u ^ 4 * v ^ 4 * (u ^ 2 + v ^ 2), ?_⟩
  dsimp only [mestreQHom]; ring

end UV

private lemma not_dvd_sq_add_one_of_not_dvd_mestreG {E : EllipticModelℤ} {p : ℕ} {s₀ : ℤ}
    (hns : ¬ ((p : ℤ) ∣ (mestreG E).eval s₀)) : ¬ ((p : ℤ) ∣ s₀ ^ 2 + 1) := by
  intro h; apply hns
  rw [show (mestreG E).eval s₀ = (-E.a * E.b) * (s₀ ^ 2 + 1) * (mestreQ E).eval s₀ by
    rw [mestreG_eq]; simp [mestreH]]
  exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right h _) _

section BoundConst

variable (E : EllipticModelℤ)

/-- An explicit positive constant bounding `|mestreBinaryForm E u v| / max(|u|, |v|)^14`. -/
private noncomputable def mestreBoundConst : ℝ :=
  2 * |(-E.a * E.b : ℝ)| * (|(E.b : ℝ) ^ 2| * 27 + |(E.a : ℝ) ^ 3| * 4) + 1

private lemma one_le_mestreBoundConst : 1 ≤ mestreBoundConst E := by
  have : 0 ≤ 2 * |(-E.a * E.b : ℝ)| * (|(E.b : ℝ) ^ 2| * 27 + |(E.a : ℝ) ^ 3| * 4) := by positivity
  dsimp only [mestreBoundConst]; linarith

private lemma abs_mestreBinaryForm_le {B : ℝ} (hB : 0 ≤ B)
    {u v : ℤ} (hu : |(u : ℝ)| ≤ B) (hv : |(v : ℝ)| ≤ B) :
    |(mestreBinaryForm E u v : ℝ)| ≤ mestreBoundConst E * B ^ 14 := by
  have hu2 : (u : ℝ) ^ 2 ≤ B ^ 2 := by rw [← sq_abs]; gcongr
  have hv2 : (v : ℝ) ^ 2 ≤ B ^ 2 := by rw [← sq_abs]; gcongr
  have hu4 : (u : ℝ) ^ 4 ≤ B ^ 4 := by
    calc (u : ℝ) ^ 4 = ((u : ℝ) ^ 2) ^ 2 := by ring
      _ ≤ (B ^ 2) ^ 2 := by gcongr
      _ = B ^ 4 := by ring
  have hv4 : (v : ℝ) ^ 4 ≤ B ^ 4 := by
    calc (v : ℝ) ^ 4 = ((v : ℝ) ^ 2) ^ 2 := by ring
      _ ≤ (B ^ 2) ^ 2 := by gcongr
      _ = B ^ 4 := by ring
  have hsum2 : (u : ℝ) ^ 2 + (v : ℝ) ^ 2 ≤ 2 * B ^ 2 := by linarith
  have hN3 : ((u : ℝ) ^ 4 + (u : ℝ) ^ 2 * (v : ℝ) ^ 2 + (v : ℝ) ^ 4) ^ 3 ≤ 27 * B ^ 12 := by
    have huv2 : (u : ℝ) ^ 2 * (v : ℝ) ^ 2 ≤ B ^ 4 := by nlinarith
    calc ((u : ℝ) ^ 4 + (u : ℝ) ^ 2 * (v : ℝ) ^ 2 + (v : ℝ) ^ 4) ^ 3
        ≤ (3 * B ^ 4) ^ 3 := by gcongr; linarith
      _ = 27 * B ^ 12 := by ring
  have hterm2 : (u : ℝ) ^ 4 * (v : ℝ) ^ 4 * ((u : ℝ) ^ 2 + (v : ℝ) ^ 2) ^ 2 ≤ 4 * B ^ 12 := by
    calc (u : ℝ) ^ 4 * (v : ℝ) ^ 4 * ((u : ℝ) ^ 2 + (v : ℝ) ^ 2) ^ 2
        ≤ (B ^ 4 * B ^ 4) * (2 * B ^ 2) ^ 2 := by gcongr
      _ = 4 * B ^ 12 := by ring
  have hQ : |(mestreQHom E u v : ℝ)| ≤ (|(E.b : ℝ) ^ 2| * 27 + |(E.a : ℝ) ^ 3| * 4) * B ^ 12 := by
    dsimp only [mestreQHom]; push_cast
    rw [show (E.a : ℝ) ^ 3 * (u : ℝ) ^ 4 * (v : ℝ) ^ 4 * ((u : ℝ) ^ 2 + (v : ℝ) ^ 2) ^ 2 =
      (E.a : ℝ) ^ 3 * ((u : ℝ) ^ 4 * (v : ℝ) ^ 4 * ((u : ℝ) ^ 2 + (v : ℝ) ^ 2) ^ 2) by ring]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_nonneg (by positivity :
      0 ≤ ((u : ℝ) ^ 4 + (u : ℝ) ^ 2 * (v : ℝ) ^ 2 + (v : ℝ) ^ 4) ^ 3),
      abs_of_nonneg (by positivity :
        0 ≤ (u : ℝ) ^ 4 * (v : ℝ) ^ 4 * ((u : ℝ) ^ 2 + (v : ℝ) ^ 2) ^ 2)]
    calc |(E.b : ℝ) ^ 2| * ((u : ℝ) ^ 4 + (u : ℝ) ^ 2 * (v : ℝ) ^ 2 + (v : ℝ) ^ 4) ^ 3 +
          |(E.a : ℝ) ^ 3| * ((u : ℝ) ^ 4 * (v : ℝ) ^ 4 * ((u : ℝ) ^ 2 + (v : ℝ) ^ 2) ^ 2)
        ≤ |(E.b : ℝ) ^ 2| * (27 * B ^ 12) + |(E.a : ℝ) ^ 3| * (4 * B ^ 12) := by gcongr
      _ = (|(E.b : ℝ) ^ 2| * 27 + |(E.a : ℝ) ^ 3| * 4) * B ^ 12 := by ring
  rw [mestreBinaryForm_eq_mul_QHom]; push_cast
  calc |-((E.a : ℝ)) * (E.b : ℝ) * ((u : ℝ) ^ 2 + (v : ℝ) ^ 2) * (mestreQHom E u v : ℝ)|
      = |(-E.a * E.b : ℝ)| * ((u : ℝ) ^ 2 + (v : ℝ) ^ 2) * |(mestreQHom E u v : ℝ)| := by
        rw [abs_mul, abs_mul, abs_of_nonneg (by positivity : 0 ≤ (u : ℝ) ^ 2 + (v : ℝ) ^ 2)]
    _ ≤ |(-E.a * E.b : ℝ)| * (2 * B ^ 2) *
          ((|(E.b : ℝ) ^ 2| * 27 + |(E.a : ℝ) ^ 3| * 4) * B ^ 12) := by gcongr
    _ ≤ mestreBoundConst E * B ^ 14 := by
        dsimp only [mestreBoundConst]; nlinarith [pow_nonneg hB 14]

end BoundConst

/-- If `q` is a prime not dividing `E.a` or `E.b` with `q ∥ (u² + v²)`, then `q ∥ F(u, v)`. -/
private lemma exact_dvd_mestreBinaryForm {E : EllipticModelℤ} {u v : ℤ} {q : ℕ}
    (hq : q.Prime) (hqa : ¬ ((q : ℤ) ∣ E.a)) (hqb : ¬ ((q : ℤ) ∣ E.b))
    (hdvd1 : (q : ℤ) ∣ u ^ 2 + v ^ 2) (hndvd2 : ¬ ((q : ℤ) ^ 2 ∣ u ^ 2 + v ^ 2)) :
    (q : ℤ) ∣ mestreBinaryForm E u v ∧ ¬ ((q : ℤ) ^ 2 ∣ mestreBinaryForm E u v) := by
  have hqp : Prime (q : ℤ) := Nat.prime_iff_prime_int.mp hq
  have hq0 : (q : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr hq.ne_zero
  refine ⟨by rw [mestreBinaryForm_eq_mul_QHom]; exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hdvd1 _) _,
    ?_⟩
  have hnv : ¬ ((q : ℤ) ∣ v) := fun hv ↦ by
    have hu : (q : ℤ) ∣ u := hqp.dvd_of_dvd_pow ((dvd_add_left (dvd_pow hv two_ne_zero)).mp hdvd1)
    exact hndvd2 (dvd_add (pow_dvd_pow_of_dvd hu 2) (pow_dvd_pow_of_dvd hv 2))
  have hnQ : ¬ ((q : ℤ) ∣ mestreQHom E u v) := fun hQ ↦ by
    have hbv : (q : ℤ) ∣ E.b ^ 2 * v ^ 12 := by
      convert dvd_sub hQ (hdvd1.trans (sq_add_sq_dvd_mestreQHom_sub E u v)) using 1; ring
    rcases hqp.dvd_or_dvd hbv with hb2 | hv12
    · exact hqb (hqp.dvd_of_dvd_pow hb2)
    · exact hnv (hqp.dvd_of_dvd_pow hv12)
  intro h2
  rcases hdvd1 with ⟨t, ht⟩
  have hnt : ¬ ((q : ℤ) ∣ t) := fun hqt ↦ hndvd2 (by rw [ht, sq]; exact mul_dvd_mul_left _ hqt)
  have heq : -E.a * E.b * ((q : ℤ) * t) * mestreQHom E u v =
      (q : ℤ) * ((-E.a * E.b * mestreQHom E u v) * t) := by ring
  rw [mestreBinaryForm_eq_mul_QHom, ht, heq, sq] at h2
  rcases hqp.dvd_or_dvd ((mul_dvd_mul_iff_left hq0).mp h2) with hprod | hqt
  · rcases hqp.dvd_or_dvd hprod with hab | hQ
    · rcases hqp.dvd_or_dvd hab with ha' | hb'
      · exact hqa (dvd_neg.mp ha')
      · exact hqb hb'
    · exact hnQ hQ
  · exact hnt hqt

end BinaryFormAlgebra

/-! ## Part 2: Elementary squarefree-kernel decomposition -/

section SquarefreeKernel

private lemma exists_squarefree_mul_sq_int (N : ℤ) (hN : N ≠ 0) :
    ∃ D z : ℤ, Squarefree D ∧ z ≠ 0 ∧ N = D * z ^ 2 ∧ 0 < |D| ∧ |D| ≤ |N| := by
  obtain ⟨d, k, hd0, hk0, hN_abs, hd_sq⟩ := Nat.sq_mul_squarefree_of_pos (Int.natAbs_pos.mpr hN)
  have hsign : N.sign = 1 ∨ N.sign = -1 := by
    rcases lt_trichotomy N 0 with hlt | rfl | hgt
    · exact Or.inr (Int.sign_eq_neg_one_of_neg hlt)
    · exact (hN rfl).elim
    · exact Or.inl (Int.sign_eq_one_of_pos hgt)
  have hsd_abs : (N.sign * (d : ℤ)).natAbs = d := by
    rw [Int.natAbs_mul, Int.natAbs_natCast]
    rcases hsign with hs | hs <;> simp [hs]
  have hsd_sq : Squarefree (N.sign * (d : ℤ)) :=
    Int.squarefree_natAbs.mp (by rwa [hsd_abs])
  have hN_eq : N = (N.sign * (d : ℤ)) * (k : ℤ) ^ 2 := by
    calc N = N.sign * (N.natAbs : ℤ) := (Int.sign_mul_natAbs N).symm
      _ = N.sign * ((k ^ 2 * d : ℕ) : ℤ) := by rw [hN_abs]
      _ = (N.sign * (d : ℤ)) * (k : ℤ) ^ 2 := by push_cast; ring
  have hD_abs : |N.sign * (d : ℤ)| = (d : ℤ) := by rw [← Int.natCast_natAbs, hsd_abs]
  have hN_abs_eq : |N| = (d : ℤ) * (k : ℤ) ^ 2 := by
    rw [← Int.natCast_natAbs, ← hN_abs]; push_cast; ring
  have hk1 : (1 : ℤ) ≤ (k : ℤ) ^ 2 := by
    have : (1 : ℤ) ≤ (k : ℤ) := by exact_mod_cast hk0
    nlinarith
  exact ⟨N.sign * (d : ℤ), (k : ℤ), hsd_sq, Int.natCast_ne_zero.mpr hk0.ne', hN_eq,
    by rw [hD_abs]; exact_mod_cast hd0, by rw [hD_abs, hN_abs_eq]; nlinarith⟩

private lemma prime_dvd_of_eq_mul_sq {N D z : ℤ} {q : ℕ} (hq : q.Prime)
    (hN : N = D * z ^ 2) (hdvd : (q : ℤ) ∣ N) (hndvd2 : ¬ ((q : ℤ) ^ 2 ∣ N)) :
    (q : ℤ) ∣ D := by
  have hqp : Prime (q : ℤ) := Nat.prime_iff_prime_int.mp hq
  rw [hN] at hdvd
  rcases hqp.dvd_or_dvd hdvd with hD | hz2
  · exact hD
  · obtain ⟨t, rfl⟩ := hqp.dvd_of_dvd_pow hz2
    exact absurd (by rw [hN]; exact ⟨D * t ^ 2, by ring⟩) hndvd2

end SquarefreeKernel

/-! ## Part 3: Pair-of-primes construction of `(u, v)` and squarefree `D` -/

section PairConstruction

private lemma not_sq_dvd_mul_two_primes {k : ℤ} {q₁ q₂ : ℕ}
    (hq₁ : q₁.Prime) (hq₂ : q₂.Prime) (hne : q₁ ≠ q₂) (hk_pos : 0 < k) (hk_lt : k < (q₁ : ℤ)) :
    ¬ ((q₁ : ℤ) ^ 2 ∣ k * ((q₁ : ℤ) * (q₂ : ℤ))) := by
  intro h
  rw [show k * ((q₁ : ℤ) * (q₂ : ℤ)) = (q₁ : ℤ) * (k * (q₂ : ℤ)) by ring, sq] at h
  rcases (Nat.prime_iff_prime_int.mp hq₁).dvd_or_dvd
    ((mul_dvd_mul_iff_left (Int.natCast_ne_zero.mpr hq₁.ne_zero)).mp h) with hk | hq12
  · exact absurd (Int.le_of_dvd hk_pos hk) (not_le_of_gt hk_lt)
  · exact hne ((Nat.prime_dvd_prime_iff_eq hq₁ hq₂).mp (Int.ofNat_dvd.mp hq12))

private lemma exists_squarefree_of_prime_pair
    (E : EllipticModelℤ) (ha : E.a ≠ 0) (hb : E.b ≠ 0)
    {p : ℕ} (hp : p.Prime) (hp2 : 2 < p)
    {s₀ : ℤ} (hns : ¬ ((p : ℤ) ∣ (mestreG E).eval s₀))
    {T : ℝ} (hT : 0 < T)
    {q₁ q₂ : ℕ} (hq₁ : q₁.Prime) (hq₂ : q₂.Prime)
    (hq₁4 : q₁ % 4 = 1) (hq₂4 : q₂ % 4 = 1) (hlt : q₁ < q₂)
    (hbig : max (2 * p ^ 4) (2 * (E.a * E.b).natAbs + 5) < q₁)
    (hq₁_le : (q₁ : ℝ) ≤ 2 * ((1 / (4 * (p : ℝ) ^ 2)) *
      (T / (2 * mestreBoundConst E)) ^ ((1 : ℝ) / 14)))
    (hq₂_le : (q₂ : ℝ) ≤ 2 * ((1 / (4 * (p : ℝ) ^ 2)) *
      (T / (2 * mestreBoundConst E)) ^ ((1 : ℝ) / 14))) :
    ∃ D : ℤ, Squarefree D ∧ 0 < |D| ∧ (|D| : ℝ) < T ∧
      (q₁ : ℤ) ∣ D ∧ (q₂ : ℤ) ∣ D ∧
      ∃ u v z : ℤ, z ≠ 0 ∧ u ≡ s₀ [ZMOD (p : ℤ) ^ 2] ∧ v ≡ 1 [ZMOD (p : ℤ) ^ 2] ∧
        mestreBinaryForm E u v = D * z ^ 2 := by
  have : Fact q₁.Prime := ⟨hq₁⟩; have : Fact q₂.Prime := ⟨hq₂⟩
  obtain ⟨a₁, b₁, h₁⟩ := Nat.Prime.sq_add_sq (p := q₁) (by omega)
  obtain ⟨a₂, b₂, h₂⟩ := Nat.Prime.sq_add_sq (p := q₂) (by omega)
  let A : ℤ := (a₁ : ℤ) * (a₂ : ℤ) - (b₁ : ℤ) * (b₂ : ℤ)
  let Bim : ℤ := (a₁ : ℤ) * (b₂ : ℤ) + (b₁ : ℤ) * (a₂ : ℤ)
  have hAB : A ^ 2 + Bim ^ 2 = (q₁ : ℤ) * (q₂ : ℤ) := by
    have h₁Z : (a₁ : ℤ) ^ 2 + (b₁ : ℤ) ^ 2 = (q₁ : ℤ) := by exact_mod_cast h₁
    have h₂Z : (a₂ : ℤ) ^ 2 + (b₂ : ℤ) ^ 2 = (q₂ : ℤ) := by exact_mod_cast h₂
    dsimp only [A, Bim]; linear_combination (a₂ ^ 2 + b₂ ^ 2 : ℤ) * h₁Z + (q₁ : ℤ) * h₂Z
  have hp4_lt_q₁ : 2 * p ^ 4 < q₁ := lt_of_le_of_lt (le_max_left _ _) hbig
  have hab_lt_q₁ : 2 * (E.a * E.b).natAbs + 5 < q₁ := lt_of_le_of_lt (le_max_right _ _) hbig
  have hp_lt_q₁ : p < q₁ := by
    have := Nat.pow_le_pow_right hp.pos (by decide : 1 ≤ 4); simp only [pow_one] at this; omega
  have hcop_int : IsCoprime ((q₁ : ℤ) * (q₂ : ℤ)) ((p : ℤ) ^ 2) := by
    exact_mod_cast (((Nat.coprime_primes hq₁ hp).mpr (by omega)).mul_left
      ((Nat.coprime_primes hq₂ hp).mpr (by omega))).pow_right 2
  obtain ⟨inv, k_inv, hbez⟩ := hcop_int
  let m : ℤ := (p : ℤ) ^ 2
  have hm_pos : 0 < m := by dsimp only [m]; positivity
  have hinv : inv * ((q₁ : ℤ) * (q₂ : ℤ)) ≡ 1 [ZMOD m] :=
    Int.modEq_iff_dvd.mpr ⟨k_inv, by dsimp only [m]; linear_combination -hbez⟩
  let c₀ : ℤ := inv * (s₀ * A + Bim)
  let d₀ : ℤ := inv * (A - s₀ * Bim)
  let c : ℤ := c₀ % m
  let d : ℤ := d₀ % m
  have hc_mod : c ≡ c₀ [ZMOD m] := Int.mod_modEq c₀ m
  have hd_mod : d ≡ d₀ [ZMOD m] := Int.mod_modEq d₀ m
  have hcd_ne : c ^ 2 + d ^ 2 ≠ 0 := fun h0 ↦ by
    have hmod1 : (q₁ : ℤ) * (q₂ : ℤ) * (c ^ 2 + d ^ 2) ≡
        (q₁ : ℤ) * (q₂ : ℤ) * (c₀ ^ 2 + d₀ ^ 2) [ZMOD m] :=
      Int.ModEq.mul_left _ ((hc_mod.pow 2).add (hd_mod.pow 2))
    have halg : (q₁ : ℤ) * (q₂ : ℤ) * (c₀ ^ 2 + d₀ ^ 2) =
        (inv * ((q₁ : ℤ) * (q₂ : ℤ))) ^ 2 * (s₀ ^ 2 + 1) := by
      dsimp only [c₀, d₀]; linear_combination inv ^ 2 * (q₁ : ℤ) * (q₂ : ℤ) * (s₀ ^ 2 + 1) * hAB
    rw [h0, mul_zero, halg] at hmod1
    have hmod3 : (0 : ℤ) ≡ s₀ ^ 2 + 1 [ZMOD m] := by
      simpa only [one_pow, one_mul] using hmod1.trans ((hinv.pow 2).mul_right _)
    exact not_dvd_sq_add_one_of_not_dvd_mestreG hns (dvd_trans (dvd_pow_self (p : ℤ) two_ne_zero)
      (by simpa only [sub_zero] using Int.modEq_iff_dvd.mp hmod3))
  have hcd_pos : 0 < c ^ 2 + d ^ 2 := lt_of_le_of_ne (by positivity) hcd_ne.symm
  have hcd_lt : c ^ 2 + d ^ 2 < 2 * (p : ℤ) ^ 4 := by
    have := Int.emod_nonneg c₀ hm_pos.ne'; have := Int.emod_nonneg d₀ hm_pos.ne'
    have := Int.emod_lt_of_pos c₀ hm_pos; have := Int.emod_lt_of_pos d₀ hm_pos
    have : m ^ 2 = (p : ℤ) ^ 4 := by dsimp only [m]; ring
    nlinarith
  let u : ℤ := c * A - d * Bim
  let v : ℤ := c * Bim + d * A
  have hu_mod : u ≡ s₀ [ZMOD (p : ℤ) ^ 2] := by
    have h1 : u ≡ c₀ * A - d₀ * Bim [ZMOD m] := (hc_mod.mul_right A).sub (hd_mod.mul_right Bim)
    rw [show c₀ * A - d₀ * Bim = (inv * ((q₁ : ℤ) * (q₂ : ℤ))) * s₀ by
      dsimp only [c₀, d₀]; linear_combination inv * s₀ * hAB] at h1
    exact h1.trans (by simpa only [one_mul] using hinv.mul_right s₀)
  have hv_mod : v ≡ 1 [ZMOD (p : ℤ) ^ 2] := by
    have h1 : v ≡ c₀ * Bim + d₀ * A [ZMOD m] := (hc_mod.mul_right Bim).add (hd_mod.mul_right A)
    rw [show c₀ * Bim + d₀ * A = inv * ((q₁ : ℤ) * (q₂ : ℤ)) by
      dsimp only [c₀, d₀]; linear_combination inv * hAB] at h1
    exact h1.trans hinv
  have huv_sq : u ^ 2 + v ^ 2 = (c ^ 2 + d ^ 2) * ((q₁ : ℤ) * (q₂ : ℤ)) := by
    dsimp only [u, v]; linear_combination (c ^ 2 + d ^ 2) * hAB
  let M : ℝ := mestreBoundConst E
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (one_le_mestreBoundConst E)
  let B : ℝ := (T / (2 * M)) ^ ((1 : ℝ) / 14)
  have hB_nonneg : 0 ≤ B := Real.rpow_nonneg (by positivity) _
  let η : ℝ := 1 / (4 * (p : ℝ) ^ 2)
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp.pos
  have huv_real : (u : ℝ) ^ 2 + (v : ℝ) ^ 2 ≤ B ^ 2 := by
    have hcd_real : (c : ℝ) ^ 2 + (d : ℝ) ^ 2 ≤ 2 * (p : ℝ) ^ 4 := by exact_mod_cast hcd_lt.le
    have hq12 := mul_le_mul hq₁_le hq₂_le (Nat.cast_nonneg _) (by positivity)
    rw [show (u : ℝ) ^ 2 + (v : ℝ) ^ 2 = ((c : ℝ) ^ 2 + (d : ℝ) ^ 2) * ((q₁ : ℝ) * (q₂ : ℝ)) by
      exact_mod_cast huv_sq]
    calc ((c : ℝ) ^ 2 + (d : ℝ) ^ 2) * ((q₁ : ℝ) * (q₂ : ℝ))
        ≤ (2 * (p : ℝ) ^ 4) * ((2 * (η * B)) * (2 * (η * B))) :=
          mul_le_mul hcd_real hq12 (by positivity) (by positivity)
      _ = B ^ 2 / 2 := by dsimp only [η]; field_simp [hp_pos.ne']; ring
      _ ≤ B ^ 2 := by nlinarith [sq_nonneg B]
  have hu_le : |(u : ℝ)| ≤ B := abs_le.mpr (abs_le_of_sq_le_sq' (by linarith [sq_nonneg (v : ℝ)]) hB_nonneg)
  have hv_le : |(v : ℝ)| ≤ B := abs_le.mpr (abs_le_of_sq_le_sq' (by linarith [sq_nonneg (u : ℝ)]) hB_nonneg)
  have hB14 : B ^ 14 = T / (2 * M) := by
    dsimp only [B]; rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num
  have hF_lt_T : |(mestreBinaryForm E u v : ℝ)| < T := by
    calc |(mestreBinaryForm E u v : ℝ)| ≤ M * B ^ 14 := abs_mestreBinaryForm_le E hB_nonneg hu_le hv_le
      _ = T / 2 := by rw [hB14]; field_simp [hM_pos.ne']
      _ < T := half_lt_self hT
  have hnot_dvd_ab : ∀ q : ℕ, 2 * (E.a * E.b).natAbs + 5 < q →
      ¬ ((q : ℤ) ∣ E.a) ∧ ¬ ((q : ℤ) ∣ E.b) := fun q hqbig ↦ by
    have ha_pos := Int.natAbs_pos.mpr ha; have hb_pos := Int.natAbs_pos.mpr hb
    have ha_le : E.a.natAbs ≤ (E.a * E.b).natAbs := by rw [Int.natAbs_mul]; exact Nat.le_mul_of_pos_right _ hb_pos
    have hb_le : E.b.natAbs ≤ (E.a * E.b).natAbs := by rw [Int.natAbs_mul]; exact Nat.le_mul_of_pos_left _ ha_pos
    exact ⟨fun h ↦ by have := Nat.le_of_dvd ha_pos (Int.natCast_dvd.mp h); omega,
      fun h ↦ by have := Nat.le_of_dvd hb_pos (Int.natCast_dvd.mp h); omega⟩
  obtain ⟨hq₁a, hq₁b⟩ := hnot_dvd_ab q₁ hab_lt_q₁
  obtain ⟨hq₂a, hq₂b⟩ := hnot_dvd_ab q₂ (lt_trans hab_lt_q₁ hlt)
  have hq₁_dvd : (q₁ : ℤ) ∣ u ^ 2 + v ^ 2 := by rw [huv_sq]; exact ⟨(c ^ 2 + d ^ 2) * (q₂ : ℤ), by ring⟩
  have hq₂_dvd : (q₂ : ℤ) ∣ u ^ 2 + v ^ 2 := by rw [huv_sq]; exact ⟨(c ^ 2 + d ^ 2) * (q₁ : ℤ), by ring⟩
  have hq₁_ndvd2 : ¬ ((q₁ : ℤ) ^ 2 ∣ u ^ 2 + v ^ 2) := by
    rw [huv_sq]
    have hgt : 2 * (p : ℤ) ^ 4 < (q₁ : ℤ) := by exact_mod_cast hp4_lt_q₁
    exact not_sq_dvd_mul_two_primes hq₁ hq₂ hlt.ne hcd_pos (by omega)
  have hq₂_ndvd2 : ¬ ((q₂ : ℤ) ^ 2 ∣ u ^ 2 + v ^ 2) := by
    rw [huv_sq, mul_comm (q₁ : ℤ) (q₂ : ℤ)]
    have hgt : 2 * (p : ℤ) ^ 4 < (q₂ : ℤ) := by exact_mod_cast lt_trans hp4_lt_q₁ hlt
    exact not_sq_dvd_mul_two_primes hq₂ hq₁ hlt.ne' hcd_pos (by omega)
  obtain ⟨hF_q₁, hF_nq₁⟩ := exact_dvd_mestreBinaryForm hq₁ hq₁a hq₁b hq₁_dvd hq₁_ndvd2
  obtain ⟨hF_q₂, hF_nq₂⟩ := exact_dvd_mestreBinaryForm hq₂ hq₂a hq₂b hq₂_dvd hq₂_ndvd2
  have hF_ne : mestreBinaryForm E u v ≠ 0 := fun h0 ↦ hF_nq₁ (h0 ▸ dvd_zero _)
  obtain ⟨D, z, hD_sq, hz_ne, hF_eq, hD_pos, hD_le⟩ :=
    exists_squarefree_mul_sq_int (mestreBinaryForm E u v) hF_ne
  have hD_lt_T : (|D| : ℝ) < T := lt_of_le_of_lt (by exact_mod_cast hD_le) hF_lt_T
  exact ⟨D, hD_sq, hD_pos, hD_lt_T, prime_dvd_of_eq_mul_sq hq₁ hF_eq hF_q₁ hF_nq₁,
    prime_dvd_of_eq_mul_sq hq₂ hF_eq hF_q₂ hF_nq₂, u, v, z, hz_ne, hu_mod, hv_mod, hF_eq⟩

end PairConstruction

/-! ## Part 4: Counting primes `q ≡ 1 (mod 4)` in dyadic intervals `(X, 2X]` -/

section PrimeCounting

/-- The finite set of primes `q ≤ x` with `q ≡ 1 (mod 4)`. -/
private noncomputable def primes1Mod4LE (x : ℝ) : Finset ℕ :=
  (Finset.Icc 1 ⌊x⌋₊).filter (fun q ↦ q.Prime ∧ q % 4 = 1)

/-- The finite set of primes `q ≡ 1 (mod 4)` in `(X, 2 X]`. -/
private noncomputable def primes1Mod4Ioc (X : ℝ) : Finset ℕ :=
  (primes1Mod4LE (2 * X)).filter (fun q ↦ X < (q : ℝ))

private lemma mem_primes1Mod4LE {x : ℝ} (hx : 0 ≤ x) {q : ℕ} :
    q ∈ primes1Mod4LE x ↔ q.Prime ∧ q % 4 = 1 ∧ (q : ℝ) ≤ x := by
  simp only [primes1Mod4LE, Finset.mem_filter, Finset.mem_Icc, Nat.le_floor_iff hx]
  exact ⟨fun ⟨⟨_, hle⟩, hp, h4⟩ ↦ ⟨hp, h4, hle⟩, fun ⟨hp, h4, hle⟩ ↦ ⟨⟨hp.one_lt.le, hle⟩, hp, h4⟩⟩

private lemma mem_primes1Mod4Ioc {X : ℝ} (hX : 0 ≤ X) {q : ℕ} :
    q ∈ primes1Mod4Ioc X ↔ q.Prime ∧ q % 4 = 1 ∧ X < (q : ℝ) ∧ (q : ℝ) ≤ 2 * X := by
  simp only [primes1Mod4Ioc, Finset.mem_filter, mem_primes1Mod4LE (by linarith : 0 ≤ 2 * X)]; tauto

private lemma primeCount_1mod4_eq_card {x : ℝ} (hx : 0 ≤ x) :
    TauCeti.primeCount ℚ
      {𝔭 : IsDedekindDomain.HeightOneSpectrum (𝓞 ℚ) | Ideal.absNorm 𝔭.asIdeal % 4 = 1 % 4} x =
      ((primes1Mod4LE x).card : ℝ) := by
  rw [TauCeti.primeCount_eq_card]; congr 1
  refine Finset.card_bij (fun v _ ↦ Ideal.absNorm v.asIdeal) ?_ (fun _ _ _ _ h ↦
    Rat.HeightOneSpectrum.absNorm_asIdeal_injective h) ?_
  · intro v hv
    simp only [Finset.mem_filter, TauCeti.primesLE, TauCeti.mem_normLE, Set.mem_ofPred_eq] at hv
    rw [mem_primes1Mod4LE hx]
    exact ⟨Rat.HeightOneSpectrum.absNorm_asIdeal v ▸ Rat.HeightOneSpectrum.prime_natGenerator v,
      hv.2, hv.1⟩
  · intro q hq
    rw [mem_primes1Mod4LE hx] at hq
    obtain ⟨v, hv⟩ := Rat.HeightOneSpectrum.exists_absNorm_eq hq.1
    refine ⟨v, ?_, hv⟩
    simp only [Finset.mem_filter, TauCeti.primesLE, TauCeti.mem_normLE, Set.mem_ofPred_eq, hv]
    exact ⟨hq.2.2, hq.2.1⟩

private lemma tendsto_primes1Mod4LE_div :
    Tendsto (fun x : ℝ ↦ ((primes1Mod4LE x).card : ℝ) / (x / Real.log x))
      atTop (𝓝 (1 / 2 : ℝ)) := by
  have h := NumberField.Chebotarev.tendsto_primeCount_primesCongruent 4 1 (by simp)
  rw [show (1 : ℝ) / (Nat.totient 4 : ℝ) = (1 / 2 : ℝ) by
    rw [show Nat.totient 4 = 2 by decide]; norm_num] at h
  refine h.congr' ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with x hx
  rw [primeCount_1mod4_eq_card hx]

private lemma card_primes1Mod4Ioc_eq_sub {X : ℝ} (hX : 0 ≤ X) :
    ((primes1Mod4Ioc X).card : ℝ) =
      ((primes1Mod4LE (2 * X)).card : ℝ) - ((primes1Mod4LE X).card : ℝ) := by
  have hsub : primes1Mod4LE X ⊆ primes1Mod4LE (2 * X) := fun q hq ↦ by
    rw [mem_primes1Mod4LE hX] at hq; rw [mem_primes1Mod4LE (by linarith)]
    exact ⟨hq.1, hq.2.1, by linarith⟩
  have hsdiff : primes1Mod4Ioc X = primes1Mod4LE (2 * X) \ primes1Mod4LE X := by
    ext q
    simp only [Finset.mem_sdiff, mem_primes1Mod4Ioc hX, mem_primes1Mod4LE hX,
      mem_primes1Mod4LE (by linarith : 0 ≤ 2 * X)]
    exact ⟨fun ⟨h1, h2, h3, h4⟩ ↦ ⟨⟨h1, h2, h4⟩, fun h ↦ by linarith [h.2.2]⟩,
      fun ⟨⟨h1, h2, h4⟩, hn⟩ ↦ ⟨h1, h2, by by_contra hle; exact hn ⟨h1, h2, by linarith⟩, h4⟩⟩
  rw [hsdiff, Finset.card_sdiff_of_subset hsub, Nat.cast_sub (Finset.card_le_card hsub)]

private lemma exists_primes1Mod4Ioc_lower_bound :
    ∃ X₀ : ℝ, 400 ≤ X₀ ∧ ∀ X : ℝ, X₀ ≤ X →
      (1 / 5 : ℝ) * (X / Real.log X) ≤ ((primes1Mod4Ioc X).card : ℝ) ∧
      2 ≤ ((primes1Mod4Ioc X).card : ℝ) := by
  obtain ⟨X₁, hX₁⟩ := eventually_atTop.mp
    ((tendsto_order.mp tendsto_primes1Mod4LE_div).1 (9 / 20 : ℝ) (by norm_num))
  obtain ⟨X₂, hX₂⟩ := eventually_atTop.mp
    ((tendsto_order.mp tendsto_primes1Mod4LE_div).2 (11 / 20 : ℝ) (by norm_num))
  refine ⟨max (max X₁ X₂) 400, le_max_right _ _, fun X hX ↦ ?_⟩
  have hX400 : 400 ≤ X := le_trans (le_max_right _ _) hX
  have hX₁_le : X₁ ≤ X := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hX
  have hX₂_le : X₂ ≤ X := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hX
  have hX_pos : 0 < X := by linarith
  have hlogX_pos : 0 < Real.log X := Real.log_pos (by linarith)
  have hlog2X_pos : 0 < Real.log (2 * X) := Real.log_pos (by linarith)
  have hlog2_le : Real.log 2 ≤ (1 / 5 : ℝ) * Real.log X := by
    have h32 := Real.log_le_log (by norm_num : (0 : ℝ) < 2 ^ 5) (by linarith : (2 : ℝ) ^ 5 ≤ X)
    rw [Real.log_pow] at h32; norm_num at h32; linarith
  have hlog2X_le : Real.log (2 * X) ≤ (6 / 5 : ℝ) * Real.log X := by
    rw [Real.log_mul (by norm_num) hX_pos.ne']; linarith
  have h2X_lo : (9 / 20 : ℝ) * (2 * X / Real.log (2 * X)) < ((primes1Mod4LE (2 * X)).card : ℝ) :=
    (lt_div_iff₀ (div_pos (by linarith) hlog2X_pos)).mp (hX₁ (2 * X) (by linarith))
  have h2X_ge : (3 / 4 : ℝ) * (X / Real.log X) ≤ ((primes1Mod4LE (2 * X)).card : ℝ) := by
    have hdiv := div_le_div_of_nonneg_left (by linarith : 0 ≤ 2 * X) hlog2X_pos hlog2X_le
    have heq : (9 / 20 : ℝ) * (2 * X / ((6 / 5 : ℝ) * Real.log X)) =
        (3 / 4 : ℝ) * (X / Real.log X) := by field_simp [hlogX_pos.ne']; ring
    linarith
  have hX_hi : ((primes1Mod4LE X).card : ℝ) < (11 / 20 : ℝ) * (X / Real.log X) :=
    (div_lt_iff₀ (div_pos hX_pos hlogX_pos)).mp (hX₂ X hX₂_le)
  have hmain : (1 / 5 : ℝ) * (X / Real.log X) ≤ ((primes1Mod4Ioc X).card : ℝ) := by
    rw [card_primes1Mod4Ioc_eq_sub hX_pos.le]; linarith
  have hsqrt_ge : 20 ≤ Real.sqrt X := by rw [Real.le_sqrt (by norm_num) hX_pos.le]; norm_num; linarith
  have hlogX_le : Real.log X ≤ 2 * Real.sqrt X := by
    calc Real.log X = Real.log (Real.sqrt X ^ 2) := by rw [Real.sq_sqrt hX_pos.le]
      _ = 2 * Real.log (Real.sqrt X) := by rw [Real.log_pow]; norm_num
      _ ≤ 2 * (Real.sqrt X - 1) := by linarith [Real.log_le_sub_one_of_pos (by linarith : 0 < Real.sqrt X)]
      _ ≤ 2 * Real.sqrt X := by linarith
  have hdiv_ge : 10 ≤ X / Real.log X := by
    rw [le_div_iff₀ hlogX_pos]; nlinarith [Real.mul_self_sqrt hX_pos.le]
  exact ⟨hmain, by linarith⟩

end PrimeCounting

/-! ## Part 5: Product of distinct primes dividing an integer and main theorem -/

section MainTheorem

private lemma pow_le_prod_natCast {X : ℝ} (hX : 0 ≤ X) {R : Finset ℕ}
    (hR : ∀ q ∈ R, X ≤ (q : ℝ)) : X ^ R.card ≤ ∏ q ∈ R, (q : ℝ) := by
  induction R using Finset.induction_on with
  | empty => simp
  | insert q s hq ih =>
    rw [Finset.card_insert_of_notMem hq, pow_succ', Finset.prod_insert hq]
    exact mul_le_mul (hR q (Finset.mem_insert_self q s))
      (ih fun r hr ↦ hR r (Finset.mem_insert_of_mem hr)) (pow_nonneg hX _) (Nat.cast_nonneg _)

private lemma prod_primes_dvd {R : Finset ℕ} {n : ℕ}
    (hR : ∀ q ∈ R, q.Prime ∧ q ∣ n) : (∏ q ∈ R, q) ∣ n := by
  induction R using Finset.induction_on with
  | empty => simp
  | insert q s hq ih =>
    rw [Finset.prod_insert hq]
    have hqp := (hR q (Finset.mem_insert_self q s)).1
    have hcop : q.Coprime (∏ r ∈ s, r) := Nat.Coprime.prod_right fun r hr ↦
      (Nat.coprime_primes hqp (hR r (Finset.mem_insert_of_mem hr)).1).mpr fun heq ↦ hq (heq ▸ hr)
    exact hcop.mul_dvd_of_dvd_of_dvd (hR q (Finset.mem_insert_self q s)).2
      (ih fun r hr ↦ hR r (Finset.mem_insert_of_mem hr))

private lemma two_mul_card_orderedPairs (P : Finset ℕ) :
    2 * (P.offDiag.filter (fun pq ↦ pq.1 < pq.2)).card = P.offDiag.card := by
  let A := P.offDiag.filter (fun pq ↦ pq.1 < pq.2)
  let B := P.offDiag.filter (fun pq ↦ pq.2 < pq.1)
  have hdisj : Disjoint A B := Finset.disjoint_left.mpr fun pq hA hB ↦ by
    simp only [A, B, Finset.mem_filter] at hA hB; omega
  have hunion : A ∪ B = P.offDiag := by
    ext ⟨a, b⟩; simp only [A, B, Finset.mem_union, Finset.mem_filter, Finset.mem_offDiag]
    constructor
    · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
    · intro h; rcases lt_or_gt_of_ne h.2.2 with hlt | hgt <;> [exact Or.inl ⟨h, hlt⟩; exact Or.inr ⟨h, hgt⟩]
  have hcard_eq : A.card = B.card := by
    refine Finset.card_bij (fun pq _ ↦ (pq.2, pq.1)) ?_ ?_ ?_
    · intro pq hpq; simp only [A, B, Finset.mem_filter, Finset.mem_offDiag] at hpq ⊢
      exact ⟨⟨hpq.1.2.1, hpq.1.1, hpq.1.2.2.symm⟩, hpq.2⟩
    · intro ⟨_, _⟩ _ ⟨_, _⟩ _ h; simp only [Prod.mk.injEq] at h; exact Prod.ext h.2 h.1
    · intro pq hpq; refine ⟨(pq.2, pq.1), ?_, rfl⟩
      simp only [A, B, Finset.mem_filter, Finset.mem_offDiag] at hpq ⊢
      exact ⟨⟨hpq.1.2.1, hpq.1.1, hpq.1.2.2.symm⟩, hpq.2⟩
  have hsum := Finset.card_union_of_disjoint hdisj
  rw [hunion, ← hcard_eq] at hsum; change 2 * A.card = P.offDiag.card; omega

public section

/-- **Theorem (Stewart–Top `[27, Thm. 2]`, specialized to Mestre's binary form)**:
For any short-Weierstrass elliptic curve `E : y² = x³ + a x + b` with `a, b ≠ 0`, any odd prime
`p ∤ a b (4 a³ + 27 b²)`, and any `s₀ ∈ ℤ` with `p ∤ g(s₀)`, the binary degree-14 form
`mestreBinaryForm E u v` hits `≫_{E,p} T^{1/7} / (log T)²` distinct squarefree values `D` with
`0 < |D| < T` at pairs `(u, v) ≡ (s₀, 1) (mod p²)`. -/
theorem mestre_squarefree_values_congruence
    (E : EllipticModelℤ) (ha : E.a ≠ 0) (hb : E.b ≠ 0)
    (p : ℕ) (hp : p.Prime) (hp2 : 2 < p)
    (hnabd : ¬ ((p : ℤ) ∣ E.a * E.b * (4 * E.a ^ 3 + 27 * E.b ^ 2)))
    (s₀ : ℤ) (hns : ¬ ((p : ℤ) ∣ (mestreG E).eval s₀)) :
    ∃ C : ℝ, 0 < C ∧ ∃ T₀ : ℝ, 2 ≤ T₀ ∧
      ∀ T : ℝ, T₀ ≤ T →
        ∃ S : Finset ℤ,
          (∀ D ∈ S, Squarefree D ∧ 0 < |D| ∧ (|D| : ℝ) < T ∧
            ∃ u v z : ℤ, z ≠ 0 ∧ u ≡ s₀ [ZMOD (p : ℤ) ^ 2] ∧ v ≡ 1 [ZMOD (p : ℤ) ^ 2] ∧
              mestreBinaryForm E u v = D * z ^ 2) ∧
          C * T ^ ((1 : ℝ) / 7) / (Real.log T) ^ 2 ≤ (S.card : ℝ) := by
  have _ := hnabd
  let M : ℝ := mestreBoundConst E
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (one_le_mestreBoundConst E)
  let η : ℝ := 1 / (4 * (p : ℝ) ^ 2)
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp.pos
  have hη_pos : 0 < η := by dsimp only [η]; positivity
  have hη_le1 : η ≤ 1 := by
    dsimp only [η]; rw [div_le_one (by positivity)]; nlinarith [show (1 : ℝ) ≤ p by exact_mod_cast hp.one_lt.le]
  let Q_min : ℕ := max (2 * p ^ 4) (2 * (E.a * E.b).natAbs + 5)
  obtain ⟨X₀, hX₀_400, hX₀⟩ := exists_primes1Mod4Ioc_lower_bound
  let X_req : ℝ := max (max X₀ (Q_min : ℝ)) (2 * M / η ^ 14)
  let C : ℝ := η ^ 2 / (19600 * (2 * M) ^ ((1 : ℝ) / 7))
  let T₀ : ℝ := max 2 (2 * M * (X_req / η) ^ 14)
  refine ⟨C, by dsimp only [C]; positivity, T₀, le_max_left _ _, fun T hT ↦ ?_⟩
  have hT_pos : 0 < T := by linarith [le_trans (le_max_left _ _) hT]
  have hlogT_pos : 0 < Real.log T := Real.log_pos (by linarith [le_trans (le_max_left _ _) hT])
  let B : ℝ := (T / (2 * M)) ^ ((1 : ℝ) / 14)
  let X : ℝ := η * B
  have hX_ge_req : X_req ≤ X := by
    have hdiv : (X_req / η) ^ 14 ≤ T / (2 * M) :=
      (le_div_iff₀ (by positivity)).mpr (by linarith [le_trans (le_max_right _ _) hT])
    have hrpow := Real.rpow_le_rpow (by positivity) hdiv (by norm_num : (0 : ℝ) ≤ 1 / 14)
    rw [show ((X_req / η) ^ (14 : ℕ)) ^ ((1 : ℝ) / 14) = X_req / η by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num, div_le_iff₀ hη_pos] at hrpow
    dsimp only [X]; linarith
  have hX_ge_X₀ : X₀ ≤ X := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hX_ge_req
  have hX_ge_400 : 400 ≤ X := le_trans hX₀_400 hX_ge_X₀
  have hX_pos : 0 < X := by linarith
  have hlogX_pos : 0 < Real.log X := Real.log_pos (by linarith)
  have hX_ge_Q : (Q_min : ℝ) ≤ X := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hX_ge_req
  have hB14 : B ^ 14 = T / (2 * M) := by
    dsimp only [B]; rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num
  have hT_le_X15 : T ≤ X ^ 15 := by
    have hX14 : X ^ 14 = η ^ 14 * (T / (2 * M)) := by dsimp only [X]; rw [mul_pow, hB14]
    have hmul : 1 ≤ X * η ^ 14 / (2 * M) := (one_le_div (by positivity)).mpr (by
      have := (div_le_iff₀ (by positivity : (0 : ℝ) < η ^ 14)).mp (le_trans (le_max_right _ _) hX_ge_req); linarith)
    calc T = 1 * T := (one_mul T).symm
      _ ≤ (X * η ^ 14 / (2 * M)) * T := mul_le_mul_of_nonneg_right hmul hT_pos.le
      _ = X ^ 15 := by rw [show (X * η ^ 14 / (2 * M)) * T = X * (η ^ 14 * (T / (2 * M))) by ring, ← hX14]; ring
  have hX_le_T : X ≤ T := by
    have hB_ge1 : 1 ≤ B := by nlinarith [show 1 ≤ η * B by dsimp only [X] at hX_ge_400; linarith]
    have hB_le : B ≤ T / (2 * M) := by
      dsimp only [B]
      simpa using Real.rpow_le_rpow_of_exponent_le (by rw [← hB14]; exact one_le_pow₀ hB_ge1) (by norm_num : (1 : ℝ) / 14 ≤ 1)
    have hT2M_le : T / (2 * M) ≤ T := div_le_self hT_pos.le (by linarith [one_le_mestreBoundConst E])
    dsimp only [X]; nlinarith
  let P : Finset ℕ := primes1Mod4Ioc X
  let Pairs : Finset (ℕ × ℕ) := P.offDiag.filter (fun pq ↦ pq.1 < pq.2)
  have hexists_D : ∀ pq ∈ Pairs, ∃ D : ℤ,
      Squarefree D ∧ 0 < |D| ∧ (|D| : ℝ) < T ∧ (pq.1 : ℤ) ∣ D ∧ (pq.2 : ℤ) ∣ D ∧
        ∃ u v z : ℤ, z ≠ 0 ∧ u ≡ s₀ [ZMOD (p : ℤ) ^ 2] ∧ v ≡ 1 [ZMOD (p : ℤ) ^ 2] ∧
          mestreBinaryForm E u v = D * z ^ 2 := fun pq hpq ↦ by
    simp only [Pairs, Finset.mem_filter, Finset.mem_offDiag] at hpq
    obtain ⟨⟨hq₁_mem, hq₂_mem, _⟩, hlt⟩ := hpq
    rw [mem_primes1Mod4Ioc hX_pos.le] at hq₁_mem hq₂_mem
    exact exists_squarefree_of_prime_pair E ha hb hp hp2 hns hT_pos hq₁_mem.1 hq₂_mem.1
      hq₁_mem.2.1 hq₂_mem.2.1 hlt (by exact_mod_cast lt_of_le_of_lt hX_ge_Q hq₁_mem.2.2.1)
      hq₁_mem.2.2.2 hq₂_mem.2.2.2
  let chooseD (pq : ℕ × ℕ) : ℤ := if h : pq ∈ Pairs then Classical.choose (hexists_D pq h) else 0
  have hchooseD : ∀ pq ∈ Pairs,
      Squarefree (chooseD pq) ∧ 0 < |chooseD pq| ∧ (|chooseD pq| : ℝ) < T ∧
        (pq.1 : ℤ) ∣ chooseD pq ∧ (pq.2 : ℤ) ∣ chooseD pq ∧
        ∃ u v z : ℤ, z ≠ 0 ∧ u ≡ s₀ [ZMOD (p : ℤ) ^ 2] ∧ v ≡ 1 [ZMOD (p : ℤ) ^ 2] ∧
          mestreBinaryForm E u v = chooseD pq * z ^ 2 := fun pq hpq ↦ by
    dsimp only [chooseD]; split_ifs; exact Classical.choose_spec (hexists_D pq hpq)
  let S : Finset ℤ := Pairs.image chooseD
  refine ⟨S, fun D hD ↦ ?_, ?_⟩
  · obtain ⟨pq, hpq, rfl⟩ := Finset.mem_image.mp hD
    obtain ⟨hsq, hpos, hltT, _, _, huvz⟩ := hchooseD pq hpq; exact ⟨hsq, hpos, hltT, huvz⟩
  · have hfiber_le : ∀ D ∈ S, (Pairs.filter (fun pq ↦ chooseD pq = D)).card ≤ 196 := fun D hD ↦ by
      obtain ⟨pq₀, hpq₀, rfl⟩ := Finset.mem_image.mp hD
      obtain ⟨_, hD_pos, hD_lt_T, _, _, _⟩ := hchooseD pq₀ hpq₀
      set D₀ := chooseD pq₀
      let R : Finset ℕ := P.filter (fun q ↦ (q : ℤ) ∣ D₀)
      have hR_le : R.card ≤ 14 := by
        by_contra hgt
        have hdvd_prod : (∏ q ∈ R, q) ∣ D₀.natAbs := prod_primes_dvd fun q hq ↦ by
          simp only [R, Finset.mem_filter] at hq
          exact ⟨((mem_primes1Mod4Ioc hX_pos.le).mp hq.1).1, Int.natCast_dvd.mp hq.2⟩
        have hprod_le : ∏ q ∈ R, (q : ℝ) ≤ (|D₀| : ℝ) := by
          have hreal : ((∏ q ∈ R, q : ℕ) : ℝ) ≤ (D₀.natAbs : ℝ) := by
            exact_mod_cast Nat.le_of_dvd (Int.natAbs_pos.mpr fun h0 ↦ by simp [h0] at hD_pos) hdvd_prod
          rwa [Nat.cast_prod, show (D₀.natAbs : ℝ) = (|D₀| : ℝ) by
            rw [← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast]] at hreal
        have hprod_ge : X ^ R.card ≤ ∏ q ∈ R, (q : ℝ) := pow_le_prod_natCast hX_pos.le fun q hq ↦ by
          simp only [R, Finset.mem_filter] at hq; exact (((mem_primes1Mod4Ioc hX_pos.le).mp hq.1).2.2.1).le
        have hX_pow : X ^ 15 ≤ X ^ R.card := pow_le_pow_right₀ (by linarith only [hX_ge_400]) (by omega)
        linarith only [hT_le_X15, hX_pow, hprod_ge, hprod_le, hD_lt_T]
      have hsub : Pairs.filter (fun pq ↦ chooseD pq = D₀) ⊆ R ×ˢ R := fun pq hpq ↦ by
        simp only [Finset.mem_filter, Finset.mem_product] at hpq ⊢
        have hprop := hchooseD pq hpq.1; rw [hpq.2] at hprop
        simp only [Pairs, Finset.mem_filter, Finset.mem_offDiag] at hpq
        exact ⟨Finset.mem_filter.mpr ⟨hpq.1.1.1, hprop.2.2.2.1⟩, Finset.mem_filter.mpr ⟨hpq.1.1.2.1, hprop.2.2.2.2.1⟩⟩
      calc (Pairs.filter (fun pq ↦ chooseD pq = D₀)).card ≤ (R ×ˢ R).card := Finset.card_le_card hsub
        _ = R.card * R.card := Finset.card_product R R
        _ ≤ 14 * 14 := Nat.mul_le_mul hR_le hR_le
        _ = 196 := by norm_num
    have hPairs_le_S : Pairs.card ≤ 196 * S.card := by
      calc Pairs.card = ∑ D ∈ S, (Pairs.filter (fun pq ↦ chooseD pq = D)).card :=
            Finset.card_eq_sum_card_fiberwise fun pq hpq ↦ Finset.mem_image_of_mem chooseD hpq
        _ ≤ ∑ _D ∈ S, 196 := Finset.sum_le_sum hfiber_le
        _ = 196 * S.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
    obtain ⟨hP_lo, hP_ge2⟩ := hX₀ X hX_ge_X₀
    have hPairs_ge : (P.card : ℝ) ^ 2 / 4 ≤ (Pairs.card : ℝ) := by
      have h2R : 2 * (Pairs.card : ℝ) = (P.card : ℝ) * (P.card : ℝ) - (P.card : ℝ) := by
        have hcast : ((2 * Pairs.card : ℕ) : ℝ) = ((P.card * P.card - P.card : ℕ) : ℝ) := by
          exact_mod_cast (by rw [two_mul_card_orderedPairs P, Finset.offDiag_card P])
        rw [Nat.cast_sub (Nat.le_mul_self P.card)] at hcast; push_cast at hcast; exact hcast
      nlinarith only [h2R, hP_ge2]
    have hP_ge_logT : (1 / 5 : ℝ) * (X / Real.log T) ≤ (P.card : ℝ) := by
      linarith only [hP_lo, div_le_div_of_nonneg_left hX_pos.le hlogX_pos (Real.log_le_log hX_pos hX_le_T)]
    have hX2 : X ^ 2 = η ^ 2 / (2 * M) ^ ((1 : ℝ) / 7) * T ^ ((1 : ℝ) / 7) := by
      have hB2 : B ^ 2 = T ^ ((1 : ℝ) / 7) / (2 * M) ^ ((1 : ℝ) / 7) := by
        dsimp only [B]; rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity),
          show (1 : ℝ) / 14 * (2 : ℕ) = (1 : ℝ) / 7 by norm_num, Real.div_rpow hT_pos.le (by positivity)]
      dsimp only [X]; rw [mul_pow, hB2]; ring
    have hP2_ge : (1 / 25 : ℝ) * (X ^ 2 / (Real.log T) ^ 2) ≤ (P.card : ℝ) ^ 2 := by
      have hsq := pow_le_pow_left₀ (by positivity) hP_ge_logT 2
      linarith only [hsq, show ((1 / 5 : ℝ) * (X / Real.log T)) ^ 2 = (1 / 25 : ℝ) * (X ^ 2 / (Real.log T) ^ 2) by ring]
    have hPairs_le_S_real : (Pairs.card : ℝ) ≤ 196 * (S.card : ℝ) := by exact_mod_cast hPairs_le_S
    calc C * T ^ ((1 : ℝ) / 7) / (Real.log T) ^ 2
        = (1 / 196 : ℝ) * ((1 / 4 : ℝ) * ((1 / 25 : ℝ) * (X ^ 2 / (Real.log T) ^ 2))) := by
          rw [hX2]; dsimp only [C]; ring
      _ ≤ (1 / 196 : ℝ) * ((1 / 4 : ℝ) * (P.card : ℝ) ^ 2) := by gcongr
      _ = (P.card : ℝ) ^ 2 / 4 / 196 := by ring
      _ ≤ (Pairs.card : ℝ) / 196 := div_le_div_of_nonneg_right hPairs_ge (by norm_num)
      _ ≤ (S.card : ℝ) := by linarith only [hPairs_le_S_real]

end

end MainTheorem

end Kummer
