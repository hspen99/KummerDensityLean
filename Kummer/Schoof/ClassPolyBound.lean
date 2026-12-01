/-
Copyright (c) 2026 Kummer Formalisation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.Complex.Norm
public import TauCeti.NumberTheory.BinaryQuadraticForm.HilbertClassPolynomial

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Data.ZMod.QuotientRing
import TauCeti.Analysis.Complex.UpperHalfPlane.Exp
import TauCeti.NumberTheory.Mertens
import TauCeti.NumberTheory.ModularForms.SiegelFunction.Bounds
import TauCeti.NumberTheory.ModularForms.SiegelFunction.JInvariant

/-!
# Quantitative Upper Bounds for Hilbert Class Polynomials

This file proves the effective upper bound on the values of the Hilbert class polynomial `H_{-D}`
evaluated at a rational number `u / v` (with cleared denominators `v^{h(-D)} H_{-D}(u / v)`), and
the resulting lower bound on `√D` whenever a large prime `p` divides `v^{h(-D)} H_{-D}(u / v) ≠ 0`.

## Main results

* `Kummer.Schoof.ratClearedEval`: the cleared-denominator evaluation
  `∑ i ≤ deg H, H.coeff i * u^i * v^(deg H - i)`.
* `Kummer.Schoof.norm_hilbertClassPolynomial_eval_rat_le`:
  `‖v^{h(-D)} H_{-D}(u/v)‖ ≤ exp (C₁ * (1 + log(|u| + v + 2)) * √D * (log(D + 2))²)`.
* `Kummer.Schoof.sqrt_disc_lower_bound_of_prime_dvd_hilbertClassPolynomial`:
  if `p ∣ ratClearedEval H u v` and `ratClearedEval H u v ≠ 0`, then
  `c * log p / (log log p)² ≤ √D` for all primes `p ≥ P₀`.
-/

@[expose] public section

open Complex Finset ModularForm Polynomial
open UpperHalfPlane hiding I
open scoped BigOperators Real

namespace Kummer.Schoof

/-! ## Section 1: Cleared-Denominator Polynomial Evaluation -/

section RatClearedEval

/-- Cleared-denominator integer evaluation `v^(deg H) * H(u/v)` for `H : ℤ[X]`. -/
def ratClearedEval (H : ℤ[X]) (u v : ℤ) : ℤ :=
  ∑ i ∈ Finset.range (H.natDegree + 1), H.coeff i * u ^ i * v ^ (H.natDegree - i)

theorem ratClearedEval_cast {R : Type*} [CommRing R] (H : ℤ[X]) (u v : ℤ) :
    (ratClearedEval H u v : R) =
      ∑ i ∈ Finset.range (H.natDegree + 1),
        (H.coeff i : R) * (u : R) ^ i * (v : R) ^ (H.natDegree - i) := by
  unfold ratClearedEval
  push_cast
  rfl

theorem ratClearedEval_cast_field {K : Type*} [Field K] (H : ℤ[X]) (u : ℤ) {v : ℤ}
    (hv : (v : K) ≠ 0) :
    (ratClearedEval H u v : K) =
      (v : K) ^ H.natDegree * (H.map (Int.castRingHom K)).eval ((u : K) / (v : K)) := by
  rw [ratClearedEval_cast (R := K), Polynomial.eval_eq_sum_range'
    (Nat.lt_succ_of_le (Polynomial.natDegree_map_le)), Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hi_le : i ≤ H.natDegree := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  have hpow : (v : K) ^ H.natDegree = (v : K) ^ i * (v : K) ^ (H.natDegree - i) := by
    rw [← pow_add, Nat.add_sub_of_le hi_le]
  simp only [Polynomial.coeff_map, eq_intCast, div_pow, hpow]
  field_simp [hv]

end RatClearedEval

/-! ## Section 2: Siegel Function Bound on `|j(τ)|` for `Im τ ≥ √3 / 2` -/

section JBound

private theorem exp_neg_le_of_le {x c : ℝ} (k : ℕ) (hc : 0 ≤ c) (hx : k + c ≤ x) :
    Real.exp (-x) ≤ (2.7182818283 ^ k * ∑ i ∈ Finset.range 6, c ^ i / i.factorial)⁻¹ := by
  have hS : 0 < ∑ i ∈ Finset.range 6, c ^ i / i.factorial := by
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    positivity
  calc Real.exp (-x) ≤ Real.exp (-(k + c)) := Real.exp_le_exp.2 (by linarith)
    _ = (Real.exp 1 ^ k * Real.exp c)⁻¹ := by
      rw [Real.exp_neg, Real.exp_add, ← Real.exp_nat_mul, mul_one]
    _ ≤ _ := inv_anti₀ (by positivity) (mul_le_mul (pow_le_pow_left₀ (by norm_num)
      Real.exp_one_gt_d9.le k) (Real.sum_le_exp_of_nonneg hc 6) hS.le (by positivity))

private theorem exp_neg_pi_mul_sqrt_three_le : Real.exp (-(π * √3)) ≤ 0.00434 := by
  have h1 : (1.73205 : ℝ) ≤ √3 := by
    simpa [Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1.73205)] using
      Real.sqrt_le_sqrt (by norm_num : (1.73205 : ℝ) ^ 2 ≤ 3)
  have h2 : 3.141592 * 1.73205 ≤ π * √3 :=
    mul_le_mul Real.pi_gt_d6.le h1 (by norm_num) Real.pi_pos.le
  refine (exp_neg_le_of_le (c := 0.4413) 5 (by norm_num) (by linarith)).trans ?_
  norm_num [Finset.sum_range_succ, Nat.factorial]

private theorem norm_j_le_of_sqrt_three_div_two_le {τ : ℍ} (hτ : √3 / 2 ≤ τ.im) :
    ‖TauCeti.ModularForm.j τ‖ ≤ 19 * Real.exp (2 * π * τ.im) := by
  set A := ‖cexp (2 * π * I * τ)‖
  have hA_eq : A = Real.exp (-(2 * π * τ.im)) := by
    simpa [A] using TauCeti.UpperHalfPlane.norm_exp_two_pi_I_mul (τ : ℂ)
  have hA_pos : 0 < A := norm_pos_iff.mpr (Complex.exp_ne_zero _)
  have hA_le : A ≤ 0.00434 :=
    hA_eq ▸ (Real.exp_le_exp.mpr (by nlinarith [Real.pi_pos])).trans exp_neg_pi_mul_sqrt_three_le
  have hratio : A / (1 - 2 * A) ≤ 0.0044 := (div_le_iff₀ (by linarith)).mpr (by linarith)
  have ht_up : ‖TauCeti.ModularForm.siegelFunction ![0, 1 / 2] τ ^ 12‖ ≤ 22 := by
    have h_up : 4096 * A * (1 + A / (1 - 2 * A)) ^ 24 ≤
        4096 * 0.00434 * (1 + 0.0044 : ℝ) ^ 24 := by
      gcongr; linarith [div_nonneg hA_pos.le (by linarith : (0 : ℝ) ≤ 1 - 2 * A)]
    exact (TauCeti.ModularForm.norm_siegelFunction_zero_half_pow_twelve_le (by linarith)).trans <|
      h_up.trans (by norm_num)
  have ht_lo : 3000 * A ≤ ‖TauCeti.ModularForm.siegelFunction ![0, 1 / 2] τ ^ 12‖ := calc
    3000 * A ≤ 4096 * A * (1 - (0.0044 : ℝ)) ^ 24 := by
      nlinarith [hA_pos, (by norm_num : (3000 : ℝ) ≤ 4096 * (1 - 0.0044) ^ 24)]
    _ ≤ 4096 * A * (1 - A / (1 - 2 * A)) ^ 24 := by gcongr
    _ ≤ _ := TauCeti.ModularForm.le_norm_siegelFunction_zero_half_pow_twelve (by linarith)
  have hcubic := congrArg norm
    (TauCeti.ModularForm.siegelFunction_zero_half_pow_twelve_add_sixteen_pow_three τ)
  rw [norm_pow, norm_mul] at hcubic
  have hsum : ‖TauCeti.ModularForm.siegelFunction ![0, 1 / 2] τ ^ 12 + 16‖ ≤ 38 :=
    (norm_add_le _ _).trans (by rw [Complex.norm_ofNat]; linarith)
  have hpow3 : ‖TauCeti.ModularForm.siegelFunction ![0, 1 / 2] τ ^ 12 + 16‖ ^ 3 ≤ 38 ^ 3 := by
    gcongr
  have hmul : ‖TauCeti.ModularForm.j τ‖ * (3000 * A) ≤ 38 ^ 3 :=
    (mul_le_mul_of_nonneg_left ht_lo (norm_nonneg _)).trans (by linarith [hcubic, hpow3])
  have hinvA : A⁻¹ = Real.exp (2 * π * τ.im) := by rw [hA_eq, ← Real.exp_neg, neg_neg]
  rw [← hinvA, ← div_eq_mul_inv, le_div_iff₀ hA_pos]
  linarith [hmul, (by norm_num : (38 : ℝ) ^ 3 ≤ 19 * 3000)]

private theorem three_mul_a_sq_le_of_mem_primitiveReducedForms {D : ℕ} (hD : D ≠ 0)
    {f : TauCeti.BinaryQuadraticForm ℤ} (hf : f ∈ TauCeti.primitiveReducedForms D) :
    3 * f.a ^ 2 ≤ D := by
  have hred := TauCeti.primitiveReducedForms_subset_reducedForms D hf
  obtain ⟨hdisc, hrf⟩ := (TauCeti.mem_reducedForms hD).mp hred
  have ha_pos : 0 < f.a := TauCeti.a_pos_of_mem_reducedForms hred
  have hdisc_int : f.b ^ 2 - 4 * f.a * f.c = -(D : ℤ) := by
    simpa [TauCeti.BinaryQuadraticForm.discrim_def, discrim] using hdisc
  have hba2 : f.b ^ 2 ≤ f.a ^ 2 := sq_abs f.b ▸ pow_le_pow_left₀ (abs_nonneg _) hrf.1 2
  have hac' : 4 * f.a ^ 2 ≤ 4 * f.a * f.c := by nlinarith [hrf.2.1]
  omega

section PrimitiveReducedBound

variable {D : ℕ} [NeZero D] {f : TauCeti.BinaryQuadraticForm ℤ}

theorem norm_singularModulus_le (hf : f ∈ TauCeti.primitiveReducedForms D) :
    ‖TauCeti.BinaryQuadraticForm.singularModulus D
        (Quotient.mk'' ⟨f,
          TauCeti.BinaryQuadraticForm.mem_posDef_inf_primitiveForms_of_mem_primitiveReducedForms hf⟩)‖ ≤
      19 * Real.exp (π * Real.sqrt D / f.a) := by
  have hred := TauCeti.primitiveReducedForms_subset_reducedForms D hf
  obtain ⟨hdisc, _⟩ := (TauCeti.mem_reducedForms (NeZero.ne D)).mp hred
  have ha_pos : 0 < f.a := TauCeti.a_pos_of_mem_reducedForms hred
  have h3a2 : 3 * (f.a : ℝ) ^ 2 ≤ D := by
    exact_mod_cast three_mul_a_sq_le_of_mem_primitiveReducedForms (NeZero.ne D) hf
  let fpos : TauCeti.BinaryQuadraticForm.posDef D :=
    ⟨f, TauCeti.BinaryQuadraticForm.mem_posDef.mpr ⟨hdisc, ha_pos⟩⟩
  let τ := TauCeti.BinaryQuadraticForm.root fpos
  have hτ_im : τ.im = √D / (2 * f.a) := TauCeti.BinaryQuadraticForm.im_root fpos
  have haR : (0 : ℝ) < f.a := Int.cast_pos.mpr ha_pos
  have him_ge : √3 / 2 ≤ τ.im := by
    have hsqrt : √3 * (f.a : ℝ) ≤ √D := by
      rw [← Real.sqrt_sq haR.le, ← Real.sqrt_mul (by norm_num)]
      exact Real.sqrt_le_sqrt (by nlinarith)
    rw [hτ_im, le_div_iff₀ (by positivity)]
    linarith
  have hj := norm_j_le_of_sqrt_three_div_two_le him_ge
  have hexp : 2 * π * τ.im = π * Real.sqrt D / f.a := by rw [hτ_im]; field_simp [haR.ne']
  rw [hexp] at hj
  simpa [TauCeti.BinaryQuadraticForm.singularModulus_mk, fpos, τ] using hj

theorem a_le_sqrt_of_mem_primitiveReducedForms (hf : f ∈ TauCeti.primitiveReducedForms D) :
    (f.a : ℝ) ≤ Real.sqrt D := by
  have h3a2 : 3 * (f.a : ℝ) ^ 2 ≤ D := by
    exact_mod_cast three_mul_a_sq_le_of_mem_primitiveReducedForms (NeZero.ne D) hf
  exact Real.le_sqrt_of_sq_le (by nlinarith)

end PrimitiveReducedBound

end JBound

/-! ## Section 3: Local Root Counts and Mertens Bound for `∑ 1 / f.a` -/

section ClassNumberSumBound

private def qCount (q k D : ℕ) : ℕ :=
  #{b ∈ Finset.range (q ^ k) | q ^ k ∣ b ^ 2 + D}

private theorem qCount_zero_eq_one (q D : ℕ) : qCount q 0 D = 1 := by
  unfold qCount
  simp

private theorem card_sq_add_range_le_zmod (m D₀ : ℕ) [NeZero m] :
    #{w ∈ Finset.range m | m ∣ w ^ 2 + D₀} ≤
      #{w : ZMod m | (m : ℤ) ∣ (w.val : ℤ) ^ 2 + (D₀ : ℤ)} := by
  refine Finset.card_le_card_of_injOn (fun w ↦ (w : ZMod m)) ?_ ?_
  · intro w hw
    rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at hw
    refine Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩)
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt hw.1]
    exact_mod_cast hw.2
  · intro w₁ hw₁ w₂ hw₂ heq
    rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at hw₁ hw₂
    simpa [ZMod.val_natCast, Nat.mod_eq_of_lt hw₁.1, Nat.mod_eq_of_lt hw₂.1] using
      congrArg ZMod.val heq

private theorem not_prime_dvd_val_of_sq_add {q s D₀ : ℕ} (hs : 1 ≤ s) (hD₀ : ¬ q ∣ D₀)
    {w₁ : ZMod (q ^ s)} (hw₁ : ((q ^ s : ℕ) : ℤ) ∣ (w₁.val : ℤ) ^ 2 + (D₀ : ℤ)) :
    ¬ (q : ℤ) ∣ (w₁.val : ℤ) := by
  intro hqw
  have hqs : (q : ℤ) ∣ (q ^ s : ℕ) := Int.natCast_dvd_natCast.mpr (dvd_pow_self q (by omega))
  have hqd0 : (q : ℤ) ∣ D₀ := (Int.dvd_add_right (dvd_pow hqw two_ne_zero)).mp (hqs.trans hw₁)
  exact hD₀ (Int.natCast_dvd_natCast.mp hqd0)

section PrimeQCount

variable {q : ℕ} (hq : q.Prime)
include hq

private theorem pow_dvd_of_pow_dvd_sq {k t b : ℕ} (ht : 2 * t ≤ k + 1) (hd : q ^ k ∣ b ^ 2) :
    q ^ t ∣ b := by
  by_cases hb0 : b = 0
  · simp [hb0]
  · have hval : k ≤ (b ^ 2).factorization q :=
      (hq.pow_dvd_iff_le_factorization (pow_ne_zero 2 hb0)).mp hd
    rw [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul] at hval
    exact (hq.pow_dvd_iff_le_factorization hb0).mpr (by omega)

private theorem qCount_le_of_le_factorization {k D : ℕ} (hk : 1 ≤ k) (hD : D ≠ 0)
    (hkm : k ≤ D.factorization q) : qCount q k D ≤ q ^ (k / 2) := by
  set t := (k + 1) / 2
  have hqD : q ^ k ∣ D := (hq.pow_dvd_iff_le_factorization hD).mpr hkm
  set S : Finset ℕ := (Finset.range (q ^ k)).filter (fun b ↦ q ^ k ∣ b ^ 2 + D)
  have hmaps : ∀ b ∈ S, b / q ^ t ∈ Finset.range (q ^ (k - t)) := by
    intro b hb
    have hb_lt : b < q ^ k := Finset.mem_range.mp (Finset.mem_filter.mp hb).1
    have heq : q ^ k = q ^ t * q ^ (k - t) := by rw [← pow_add]; congr 1; omega
    exact Finset.mem_range.mpr (Nat.div_lt_of_lt_mul (heq ▸ hb_lt))
  have hinj : Set.InjOn (fun b ↦ b / q ^ t) S := by
    intro b₁ hb₁ b₂ hb₂ heq
    have hd1 : q ^ t ∣ b₁ := pow_dvd_of_pow_dvd_sq hq (by omega)
      ((Nat.dvd_add_left hqD).mp (Finset.mem_filter.mp hb₁).2)
    have hd2 : q ^ t ∣ b₂ := pow_dvd_of_pow_dvd_sq hq (by omega)
      ((Nat.dvd_add_left hqD).mp (Finset.mem_filter.mp hb₂).2)
    dsimp only at heq
    rw [← Nat.mul_div_cancel' hd1, ← Nat.mul_div_cancel' hd2, heq]
  have hcard : qCount q k D ≤ q ^ (k - t) :=
    (Finset.card_le_card_of_injOn _ hmaps hinj).trans_eq (Finset.card_range _)
  exact hcard.trans (Nat.pow_le_pow_right hq.pos (by omega))

private theorem qCount_eq_zero_of_odd_factorization {k D : ℕ} (hD : D ≠ 0)
    (hodd : Odd (D.factorization q)) (hmk : D.factorization q < k) : qCount q k D = 0 := by
  unfold qCount
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro b _ hb
  set m := D.factorization q
  have hnot_D : ¬ q ^ (m + 1) ∣ D := (hq.pow_dvd_iff_le_factorization hD).not.mpr (by omega)
  have h1 : q ^ (m + 1) ∣ b ^ 2 + D := (Nat.pow_dvd_pow q hmk).trans hb
  by_cases hb0 : b = 0
  · exact hnot_D (by simpa [hb0] using h1)
  · set r := b.factorization q
    have hb2 : (b ^ 2).factorization q = 2 * r := by simp [Nat.factorization_pow, r]
    have hne : 2 * r ≠ m := by rcases hodd with ⟨j, hj⟩; omega
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hm_dvd : q ^ (2 * r + 1) ∣ D := (hq.pow_dvd_iff_le_factorization hD).mpr (by omega)
      have hdiv : q ^ (2 * r + 1) ∣ b ^ 2 :=
        (Nat.dvd_add_left hm_dvd).mp ((Nat.pow_dvd_pow q (by omega : 2 * r + 1 ≤ m + 1)).trans h1)
      have hbad := (hq.pow_dvd_iff_le_factorization (pow_ne_zero 2 hb0)).mp hdiv
      omega
    · have hb_dvd : q ^ (m + 1) ∣ b ^ 2 :=
        (hq.pow_dvd_iff_le_factorization (pow_ne_zero 2 hb0)).mpr (by omega)
      exact hnot_D ((Nat.dvd_add_right hb_dvd).mp h1)

private theorem sq_add_card_le_two_of_odd_prime {s D₀ : ℕ} (hq2 : q ≠ 2)
    (hs : 1 ≤ s) (hD₀ : ¬ q ∣ D₀) :
    #{w ∈ Finset.range (q ^ s) | q ^ s ∣ w ^ 2 + D₀} ≤ 2 := by
  have : NeZero (q ^ s) := ⟨(pow_pos hq.pos s).ne'⟩
  set S : Finset (ZMod (q ^ s)) :=
    Finset.univ.filter (fun w : ZMod (q ^ s) ↦ ((q ^ s : ℕ) : ℤ) ∣ (w.val : ℤ) ^ 2 + (D₀ : ℤ))
  refine (card_sq_add_range_le_zmod (q ^ s) D₀).trans ?_
  rcases S.eq_empty_or_nonempty with hemp | ⟨w₁, hw₁⟩
  · exact (Finset.card_eq_zero.mpr hemp).le.trans (by norm_num)
  have hw₁' : ((q ^ s : ℕ) : ℤ) ∣ (w₁.val : ℤ) ^ 2 + (D₀ : ℤ) := (Finset.mem_filter.mp hw₁).2
  have hsub : S ⊆ {w₁, -w₁} := by
    intro w hw
    have hw' : ((q ^ s : ℕ) : ℤ) ∣ (w.val : ℤ) ^ 2 + (D₀ : ℤ) := (Finset.mem_filter.mp hw).2
    have hdvd_diff : ((q ^ s : ℕ) : ℤ) ∣ ((w.val : ℤ) - w₁.val) * ((w.val : ℤ) + w₁.val) := by
      have hid : ((w.val : ℤ) - w₁.val) * ((w.val : ℤ) + w₁.val) =
          ((w.val : ℤ) ^ 2 + D₀) - ((w₁.val : ℤ) ^ 2 + D₀) := by ring
      exact hid ▸ dvd_sub hw' hw₁'
    have hq_not_w1 := not_prime_dvd_val_of_sq_add hs hD₀ hw₁'
    have hq_not_two : ¬ (q : ℤ) ∣ 2 := fun h ↦
      hq2 ((Nat.dvd_prime Nat.prime_two).mp (Int.natCast_dvd_natCast.mp h) |>.resolve_left hq.ne_one)
    have hq_int : Prime (q : ℤ) := Nat.prime_iff_prime_int.mp hq
    have hq_not_prod : ¬ ((q : ℤ) ∣ (w.val : ℤ) - w₁.val ∧ (q : ℤ) ∣ (w.val : ℤ) + w₁.val) := by
      rintro ⟨h1, h2⟩
      have h2w : (q : ℤ) ∣ 2 * (w₁.val : ℤ) := by
        have : 2 * (w₁.val : ℤ) = ((w.val : ℤ) + w₁.val) - ((w.val : ℤ) - w₁.val) := by ring
        exact this ▸ dvd_sub h2 h1
      exact (hq_int.dvd_or_dvd h2w).elim hq_not_two hq_not_w1
    have hdvd_one : ((q ^ s : ℕ) : ℤ) ∣ (w.val : ℤ) - w₁.val ∨
        ((q ^ s : ℕ) : ℤ) ∣ (w.val : ℤ) + w₁.val := by
      by_cases hm : (q : ℤ) ∣ (w.val : ℤ) - w₁.val
      · have hcop : IsCoprime (q ^ s : ℤ) ((w.val : ℤ) + w₁.val) :=
          (hq_int.coprime_iff_not_dvd.mpr fun h ↦ hq_not_prod ⟨hm, h⟩).pow_left
        exact Or.inl (hcop.dvd_of_dvd_mul_right (by simpa only [Nat.cast_pow] using hdvd_diff))
      · have hcop : IsCoprime (q ^ s : ℤ) ((w.val : ℤ) - w₁.val) :=
          (hq_int.coprime_iff_not_dvd.mpr hm).pow_left
        exact Or.inr (hcop.dvd_of_dvd_mul_left (by simpa only [Nat.cast_pow] using hdvd_diff))
    simp only [Finset.mem_insert, Finset.mem_singleton]
    rcases hdvd_one with hsub_d | hadd_d
    · left
      simpa [sub_eq_zero] using (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hsub_d
    · right
      simpa [eq_neg_iff_add_eq_zero, add_comm] using (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hadd_d
  exact (Finset.card_le_card hsub).trans Finset.card_le_two

end PrimeQCount

private theorem sq_add_card_le_four_of_two {s D₀ : ℕ} (hs : 1 ≤ s) (hD₀ : ¬ 2 ∣ D₀) :
    #{w ∈ Finset.range (2 ^ s) | 2 ^ s ∣ w ^ 2 + D₀} ≤ 4 := by
  have : NeZero (2 ^ s) := ⟨(pow_pos (by norm_num) s).ne'⟩
  set S : Finset (ZMod (2 ^ s)) :=
    Finset.univ.filter (fun w : ZMod (2 ^ s) ↦ ((2 ^ s : ℕ) : ℤ) ∣ (w.val : ℤ) ^ 2 + (D₀ : ℤ))
  refine (card_sq_add_range_le_zmod (2 ^ s) D₀).trans ?_
  by_cases hs1 : s = 1
  · subst hs1
    exact (Finset.card_le_univ _).trans (by simp)
  rcases S.eq_empty_or_nonempty with hemp | ⟨w₁, hw₁⟩
  · exact (Finset.card_eq_zero.mpr hemp).le.trans (by norm_num)
  have hw₁' : ((2 ^ s : ℕ) : ℤ) ∣ (w₁.val : ℤ) ^ 2 + (D₀ : ℤ) := (Finset.mem_filter.mp hw₁).2
  have hw₁_odd := not_prime_dvd_val_of_sq_add hs hD₀ hw₁'
  let step : ZMod (2 ^ s) := ((2 ^ (s - 1) : ℕ) : ZMod (2 ^ s))
  have hs_eq : (2 : ℤ) ^ s = 2 * (2 : ℤ) ^ (s - 1) := by
    conv_lhs => rw [← Nat.sub_add_cancel hs, pow_add, mul_comm]
    norm_num
  have hsub : S ⊆ {w₁, w₁ + step, -w₁, -w₁ + step} := by
    intro w hw
    have hw' : ((2 ^ s : ℕ) : ℤ) ∣ (w.val : ℤ) ^ 2 + (D₀ : ℤ) := (Finset.mem_filter.mp hw).2
    have hdvd_diff : (2 : ℤ) ^ s ∣ ((w.val : ℤ) - w₁.val) * ((w.val : ℤ) + w₁.val) := by
      have hid : ((w.val : ℤ) - w₁.val) * ((w.val : ℤ) + w₁.val) =
          ((w.val : ℤ) ^ 2 + D₀) - ((w₁.val : ℤ) ^ 2 + D₀) := by ring
      simpa only [hid, Nat.cast_pow, Nat.cast_ofNat] using dvd_sub hw' hw₁'
    have h4_not_both : ¬ ((4 : ℤ) ∣ (w.val : ℤ) - w₁.val ∧ (4 : ℤ) ∣ (w.val : ℤ) + w₁.val) := by
      rintro ⟨h1, h2⟩
      have h2w : (4 : ℤ) ∣ 2 * (w₁.val : ℤ) := by
        have : 2 * (w₁.val : ℤ) = ((w.val : ℤ) + w₁.val) - ((w.val : ℤ) - w₁.val) := by ring
        exact this ▸ dvd_sub h2 h1
      rcases h2w with ⟨t, ht⟩
      exact hw₁_odd ⟨t, by omega⟩
    have half_dvd : ∀ a b : ℤ, (2 : ℤ) ^ s ∣ a * b → ¬ (4 : ℤ) ∣ b → (2 : ℤ) ^ (s - 1) ∣ a := by
      intro a b hab hnot4
      have h2int : Prime (2 : ℤ) := Nat.prime_iff_prime_int.mp Nat.prime_two
      by_cases h2b : (2 : ℤ) ∣ b
      · rcases h2b with ⟨u, hu⟩
        have hu_odd : ¬ (2 : ℤ) ∣ u := fun ⟨v, hv⟩ ↦ hnot4 ⟨v, by linarith⟩
        have hcop : IsCoprime ((2 : ℤ) ^ (s - 1)) u :=
          (h2int.coprime_iff_not_dvd.mpr hu_odd).pow_left
        rw [hs_eq, hu, show a * (2 * u) = 2 * (a * u) by ring] at hab
        exact hcop.dvd_of_dvd_mul_right ((mul_dvd_mul_iff_left (by norm_num)).mp hab)
      · have hcop : IsCoprime ((2 : ℤ) ^ s) b := (h2int.coprime_iff_not_dvd.mpr h2b).pow_left
        exact (pow_dvd_pow (2 : ℤ) (Nat.sub_le s 1)).trans (hcop.dvd_of_dvd_mul_right hab)
    have hpow_half : (2 : ℤ) ^ (s - 1) ∣ (w.val : ℤ) - w₁.val ∨
        (2 : ℤ) ^ (s - 1) ∣ (w.val : ℤ) + w₁.val := by
      by_cases h4a : (4 : ℤ) ∣ (w.val : ℤ) - w₁.val
      · exact Or.inl (half_dvd _ _ hdvd_diff fun h ↦ h4_not_both ⟨h4a, h⟩)
      · exact Or.inr (half_dvd _ _ (mul_comm ((w.val : ℤ) - w₁.val) ((w.val : ℤ) + w₁.val) ▸ hdvd_diff) h4a)
    have hcase : ∀ a : ZMod (2 ^ s),
        (2 : ℤ) ^ (s - 1) ∣ (w.val : ℤ) - a.val → w = a ∨ w = a + step := by
      intro a ⟨t, ht⟩
      rcases Int.emod_two_eq_zero_or_one t with h0 | h1
      · left
        obtain ⟨q, rfl⟩ := Int.dvd_of_emod_eq_zero h0
        have hdvd_full : ((2 ^ s : ℕ) : ℤ) ∣ (w.val : ℤ) - a.val :=
          ⟨q, by push_cast [hs_eq]; linear_combination ht⟩
        simpa [sub_eq_zero] using (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hdvd_full
      · right
        have ht' : t - 1 = 2 * (t / 2) := by omega
        have hdvd_full : ((2 ^ s : ℕ) : ℤ) ∣ (w.val : ℤ) - (a.val + (2 ^ (s - 1) : ℕ)) :=
          ⟨t / 2, by push_cast; rw [hs_eq]; linear_combination ht + (2 : ℤ) ^ (s - 1) * ht'⟩
        simpa [step, sub_eq_zero] using (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hdvd_full
    simp only [Finset.mem_insert, Finset.mem_singleton]
    rcases hpow_half with hsub_half | hadd_half
    · rcases hcase w₁ hsub_half with rfl | rfl <;> tauto
    · have hsub_neg : (2 : ℤ) ^ (s - 1) ∣ (w.val : ℤ) - ((-w₁).val : ℤ) := by
        have hmod : ((2 ^ s : ℕ) : ℤ) ∣ (w₁.val : ℤ) + ((-w₁).val : ℤ) := by
          rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]; simp
        have h2s_half : (2 : ℤ) ^ (s - 1) ∣ ((2 ^ s : ℕ) : ℤ) := by
          exact_mod_cast pow_dvd_pow 2 (Nat.sub_le s 1)
        simpa [sub_eq_add_neg, add_assoc] using dvd_sub hadd_half (h2s_half.trans hmod)
      rcases hcase (-w₁) hsub_neg with rfl | rfl <;> tauto
  exact (Finset.card_le_card hsub).trans <|
    (Finset.card_insert_le _ _).trans <| Nat.succ_le_succ <|
      (Finset.card_insert_le _ _).trans <| Nat.succ_le_succ Finset.card_le_two

section PrimeQCount

variable {q : ℕ} (hq : q.Prime)
include hq

private theorem qCount_le_of_even_factorization_lt {k D C : ℕ} (hD : D ≠ 0)
    {j : ℕ} (hm : D.factorization q = 2 * j) (hmk : 2 * j < k)
    (hbound : ∀ s D₀, 1 ≤ s → ¬ q ∣ D₀ → #{w ∈ Finset.range (q ^ s) | q ^ s ∣ w ^ 2 + D₀} ≤ C) :
    qCount q k D ≤ C * q ^ j := by
  set s := k - 2 * j
  have hs : 1 ≤ s := by omega
  have hqj_D : q ^ (2 * j) ∣ D := (hq.pow_dvd_iff_le_factorization hD).mpr hm.ge
  set D₀ := D / q ^ (2 * j)
  have hD_eq : q ^ (2 * j) * D₀ = D := Nat.mul_div_cancel' hqj_D
  have hD₀ : ¬ q ∣ D₀ := fun hqd ↦
    (hq.pow_dvd_iff_le_factorization (k := 2 * j + 1) hD).not.mpr (by omega)
      (by rw [pow_succ, ← hD_eq]; exact mul_dvd_mul_left _ hqd)
  set S_src : Finset ℕ := (Finset.range (q ^ k)).filter (fun b ↦ q ^ k ∣ b ^ 2 + D)
  set S_tgt : Finset ℕ := (Finset.range (q ^ s)).filter (fun w ↦ q ^ s ∣ w ^ 2 + D₀)
  let g : ℕ → ℕ × ℕ := fun b ↦ ((b / q ^ j) % q ^ s, (b / q ^ j) / q ^ s)
  have hb_div : ∀ b ∈ S_src, q ^ j ∣ b ∧ g b ∈ S_tgt ×ˢ Finset.range (q ^ j) := by
    intro b hb
    have hblt : b < q ^ k := Finset.mem_range.mp (Finset.mem_filter.mp hb).1
    have hqk_n : q ^ k ∣ b ^ 2 + D := (Finset.mem_filter.mp hb).2
    have hqj_b : q ^ j ∣ b := pow_dvd_of_pow_dvd_sq hq (k := 2 * j) (by omega)
      ((Nat.dvd_add_left hqj_D).mp ((Nat.pow_dvd_pow q (by omega : 2 * j ≤ k)).trans hqk_n))
    set u := b / q ^ j
    have hu_eq : q ^ j * u = b := Nat.mul_div_cancel' hqj_b
    have hk_split : q ^ k = q ^ (2 * j) * q ^ s := by rw [← pow_add]; congr 1; omega
    have hqs_u : q ^ s ∣ u ^ 2 + D₀ := by
      have hmul : q ^ (2 * j) * q ^ s ∣ q ^ (2 * j) * (u ^ 2 + D₀) := by
        rw [← hk_split, mul_add, hD_eq, mul_comm 2 j, pow_mul, ← mul_pow, hu_eq]
        exact hqk_n
      exact (Nat.mul_dvd_mul_iff_left (pow_pos hq.pos (2 * j))).mp hmul
    have hqs_mod : q ^ s ∣ (u % q ^ s) ^ 2 + D₀ :=
      (((Nat.mod_modEq u (q ^ s)).pow 2).add_right D₀ |>.dvd_iff dvd_rfl).mpr hqs_u
    have hu_lt : u < q ^ s * q ^ j := Nat.div_lt_of_lt_mul <| by
      calc b < q ^ k := hblt
        _ = q ^ j * (q ^ s * q ^ j) := by rw [← pow_add, ← pow_add]; congr 1; omega
    exact ⟨hqj_b, Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_range.mpr
      (Nat.mod_lt u (pow_pos hq.pos s)), hqs_mod⟩,
      Finset.mem_range.mpr (Nat.div_lt_of_lt_mul hu_lt)⟩⟩
  have hinj : Set.InjOn g S_src := by
    intro b₁ hb₁ b₂ hb₂ heq
    have h1 := congrArg Prod.fst heq
    have h2 := congrArg Prod.snd heq
    dsimp [g] at h1 h2
    have hu_eq : b₁ / q ^ j = b₂ / q ^ j := by
      rw [← Nat.div_add_mod (b₁ / q ^ j) (q ^ s), ← Nat.div_add_mod (b₂ / q ^ j) (q ^ s), h2, h1]
    rw [← Nat.mul_div_cancel' (hb_div b₁ hb₁).1, ← Nat.mul_div_cancel' (hb_div b₂ hb₂).1, hu_eq]
  calc
    qCount q k D = S_src.card := rfl
    _ ≤ (S_tgt ×ˢ Finset.range (q ^ j)).card :=
      Finset.card_le_card_of_injOn g (fun b hb ↦ (hb_div b hb).2) hinj
    _ = S_tgt.card * q ^ j := by simp [Finset.card_product]
    _ ≤ C * q ^ j := Nat.mul_le_mul_right _ (hbound s D₀ hs hD₀)

end PrimeQCount

private theorem sum_inv_pow_Icc_le {q : ℕ} (hq : 2 ≤ q) (M : ℕ) :
    ∑ r ∈ Finset.Icc 1 M, ((q : ℝ)⁻¹) ^ r ≤ ((q : ℝ) - 1)⁻¹ := by
  have hq1 : (1 : ℝ) < q := by exact_mod_cast (by omega : 1 < q)
  have hx_lt : (q : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ hq1
  have hq0 : (q : ℝ) ≠ 0 := by linarith
  have hqm1 : (q : ℝ) - 1 ≠ 0 := by linarith
  have hsum : ∀ n : ℕ, ∑ r ∈ Finset.Icc 1 n, ((q : ℝ)⁻¹) ^ r =
      (q : ℝ)⁻¹ * ∑ i ∈ Finset.range n, ((q : ℝ)⁻¹) ^ i := fun n ↦ by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ n + 1), ih, Finset.sum_range_succ, mul_add,
        ← pow_succ']
  have hgeom : ∀ n : ℕ, (∑ i ∈ Finset.range n, ((q : ℝ)⁻¹) ^ i) * (1 - (q : ℝ)⁻¹) =
      1 - ((q : ℝ)⁻¹) ^ n := fun n ↦ by
    induction n with
    | zero => simp
    | succ n ih => rw [Finset.sum_range_succ, add_mul, ih]; ring
  have hle_geom : ∑ i ∈ Finset.range M, ((q : ℝ)⁻¹) ^ i ≤ (1 - (q : ℝ)⁻¹)⁻¹ := by
    refine le_of_mul_le_mul_right ?_ (sub_pos.mpr hx_lt)
    rw [inv_mul_cancel₀ (sub_pos.mpr hx_lt).ne', hgeom M]
    linarith [pow_nonneg (by positivity : (0 : ℝ) ≤ (q : ℝ)⁻¹) M]
  rw [hsum M]
  calc
    (q : ℝ)⁻¹ * ∑ i ∈ Finset.range M, ((q : ℝ)⁻¹) ^ i
        ≤ (q : ℝ)⁻¹ * (1 - (q : ℝ)⁻¹)⁻¹ := by gcongr
    _ = ((q : ℝ) - 1)⁻¹ := by
        rw [show 1 - (q : ℝ)⁻¹ = ((q : ℝ) - 1) / q by field_simp [hq0], inv_div]
        field_simp [hq0, hqm1]

private theorem sum_half_pow_Icc_le {q : ℕ} (b : ℕ) :
    ∑ k ∈ Finset.Icc 1 b, ((q : ℝ)⁻¹) ^ ((k + 1) / 2) ≤
      2 * ∑ r ∈ Finset.Icc 1 ((b + 1) / 2), ((q : ℝ)⁻¹) ^ r := by
  have hmaps : ∀ k ∈ Finset.Icc 1 b, (k + 1) / 2 ∈ Finset.Icc 1 ((b + 1) / 2) := fun k hk ↦ by
    rw [Finset.mem_Icc] at hk ⊢; omega
  rw [← Finset.sum_fiberwise_of_maps_to hmaps (fun k ↦ ((q : ℝ)⁻¹) ^ ((k + 1) / 2)), Finset.mul_sum]
  refine Finset.sum_le_sum fun r _ ↦ ?_
  have hsub : {k ∈ Finset.Icc 1 b | (k + 1) / 2 = r} ⊆ {2 * r - 1, 2 * r} := fun k hk ↦ by
    rw [Finset.mem_filter, Finset.mem_Icc] at hk
    simp only [Finset.mem_insert, Finset.mem_singleton]; omega
  rw [Finset.sum_congr rfl (fun k hk ↦ by rw [(Finset.mem_filter.mp hk).2]),
    Finset.sum_const, nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right
    (by exact_mod_cast (Finset.card_le_card hsub).trans Finset.card_le_two) (by positivity)

section PrimeQCount

variable {q : ℕ} (hq : q.Prime)
include hq

private theorem qCount_sum_bound {D K C : ℕ} (hD : 1 ≤ D)
    (hbound : ∀ s D₀, 1 ≤ s → ¬ q ∣ D₀ →
      #{w ∈ Finset.range (q ^ s) | q ^ s ∣ w ^ 2 + D₀} ≤ C) :
    ∑ k ∈ Finset.range (K + 1), (qCount q k D : ℝ) / (q : ℝ) ^ k ≤
      1 + ((max 2 C : ℕ) : ℝ) * ((q : ℝ) - 1)⁻¹ := by
  have hD0 : D ≠ 0 := by omega
  have hq0 : (q : ℝ) ≠ 0 := by exact_mod_cast hq.ne_zero
  have hIco : Finset.Ico 1 (K + 1) = Finset.Icc 1 K := by
    ext x; simp only [Finset.mem_Ico, Finset.mem_Icc]; omega
  rw [Finset.sum_range_eq_add_Ico _ (by omega : 0 < K + 1), hIco, qCount_zero_eq_one, pow_zero,
    Nat.cast_one, div_one]
  gcongr
  set m := D.factorization q
  rw [← Finset.sum_filter_add_sum_filter_not (Finset.Icc 1 K) (fun k ↦ k ≤ m)]
  have hle_part1 : ∑ k ∈ Finset.Icc 1 K with k ≤ m, (qCount q k D : ℝ) / (q : ℝ) ^ k ≤
      ∑ k ∈ Finset.Icc 1 (min K m), ((q : ℝ)⁻¹) ^ ((k + 1) / 2) := by
    refine (Finset.sum_le_sum_of_subset_of_nonneg (fun k hk ↦ by
      rw [Finset.mem_filter, Finset.mem_Icc] at hk
      exact Finset.mem_Icc.mpr ⟨hk.1.1, le_min hk.1.2 hk.2⟩) fun _ _ _ ↦ by positivity).trans ?_
    refine Finset.sum_le_sum fun k hk ↦ ?_
    rw [Finset.mem_Icc] at hk
    have hcnt : (qCount q k D : ℝ) ≤ (q : ℝ) ^ (k / 2) := by
      exact_mod_cast qCount_le_of_le_factorization hq hk.1 hD0 (le_min_iff.mp hk.2).2
    have hpow : (q : ℝ) ^ k = (q : ℝ) ^ (k / 2) * (q : ℝ) ^ ((k + 1) / 2) := by
      rw [← pow_add, show k / 2 + (k + 1) / 2 = k by omega]
    calc
      (qCount q k D : ℝ) / (q : ℝ) ^ k ≤ (q : ℝ) ^ (k / 2) / (q : ℝ) ^ k := by gcongr
      _ = ((q : ℝ)⁻¹) ^ ((k + 1) / 2) := by
          rw [hpow, div_mul_eq_div_div, div_self (pow_ne_zero (k / 2) hq0), one_div, inv_pow]
  have hM2 : (2 : ℝ) ≤ (max 2 C : ℕ) := by exact_mod_cast le_max_left 2 C
  rcases Nat.even_or_odd m with ⟨j, hm_even⟩ | hodd
  · have hm2j : m = 2 * j := by omega
    have hpart1 : ∑ k ∈ Finset.Icc 1 K with k ≤ m, (qCount q k D : ℝ) / (q : ℝ) ^ k ≤
        2 * ∑ r ∈ Finset.Icc 1 j, ((q : ℝ)⁻¹) ^ r :=
      hle_part1.trans ((sum_half_pow_Icc_le (min K m)).trans (by gcongr; omega))
    have hpart2 : ∑ k ∈ Finset.Icc 1 K with ¬ k ≤ m, (qCount q k D : ℝ) / (q : ℝ) ^ k ≤
        (C : ℝ) * ∑ s ∈ Finset.Icc (j + 1) K, ((q : ℝ)⁻¹) ^ s := by
      have hterm : ∀ k ∈ {k ∈ Finset.Icc 1 K | ¬ k ≤ m},
          (qCount q k D : ℝ) / (q : ℝ) ^ k ≤ (C : ℝ) * ((q : ℝ)⁻¹) ^ (k - j) := by
        intro k hk
        rw [Finset.mem_filter, Finset.mem_Icc] at hk
        have hcnt : (qCount q k D : ℝ) ≤ (C : ℝ) * (q : ℝ) ^ j := by
          exact_mod_cast qCount_le_of_even_factorization_lt hq hD0 hm2j (by omega) hbound
        have hsub_eq : k = j + (k - j) := by omega
        calc
          (qCount q k D : ℝ) / (q : ℝ) ^ k ≤ ((C : ℝ) * (q : ℝ) ^ j) / (q : ℝ) ^ k := by gcongr
          _ = (C : ℝ) * ((q : ℝ)⁻¹) ^ (k - j) := by
              conv_lhs => rw [hsub_eq, pow_add, mul_div_assoc, div_mul_eq_div_div,
                div_self (pow_ne_zero j hq0), one_div, ← inv_pow]
      refine (Finset.sum_le_sum hterm).trans ?_
      rw [← Finset.mul_sum]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      rw [← Finset.sum_image (f := fun r ↦ ((q : ℝ)⁻¹) ^ r) fun k₁ hk₁ k₂ hk₂ heq ↦ by
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc] at hk₁ hk₂; omega]
      exact Finset.sum_le_sum_of_subset_of_nonneg (fun s hs ↦ by
        rcases Finset.mem_image.mp hs with ⟨k, hk, rfl⟩
        rw [Finset.mem_filter, Finset.mem_Icc] at hk
        exact Finset.mem_Icc.mpr ⟨by omega, (Nat.sub_le k j).trans hk.1.2⟩) fun _ _ _ ↦ by positivity
    have hC_le : (C : ℝ) ≤ (max 2 C : ℕ) := by exact_mod_cast le_max_right 2 C
    have hdisj_Icc : Disjoint (Finset.Icc 1 j) (Finset.Icc (j + 1) K) :=
      Finset.disjoint_left.mpr fun r hr1 hr2 ↦ by rw [Finset.mem_Icc] at hr1 hr2; omega
    calc
      ∑ k ∈ Finset.Icc 1 K with k ≤ m, (qCount q k D : ℝ) / (q : ℝ) ^ k +
          ∑ k ∈ Finset.Icc 1 K with ¬ k ≤ m, (qCount q k D : ℝ) / (q : ℝ) ^ k
          ≤ (max 2 C : ℕ) * ∑ r ∈ Finset.Icc 1 j, ((q : ℝ)⁻¹) ^ r +
              (max 2 C : ℕ) * ∑ s ∈ Finset.Icc (j + 1) K, ((q : ℝ)⁻¹) ^ s :=
            add_le_add (hpart1.trans (mul_le_mul_of_nonneg_right hM2 (Finset.sum_nonneg fun _ _ ↦ by positivity)))
              (hpart2.trans (mul_le_mul_of_nonneg_right hC_le (Finset.sum_nonneg fun _ _ ↦ by positivity)))
      _ = (max 2 C : ℕ) * ∑ r ∈ Finset.Icc 1 j ∪ Finset.Icc (j + 1) K, ((q : ℝ)⁻¹) ^ r := by
          rw [← mul_add, ← Finset.sum_union hdisj_Icc]
      _ ≤ (max 2 C : ℕ) * ∑ r ∈ Finset.Icc 1 (max j K), ((q : ℝ)⁻¹) ^ r := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg (fun r hr ↦ by
            simp only [Finset.mem_union, Finset.mem_Icc] at hr ⊢; omega) fun _ _ _ ↦ by positivity)
            (by positivity)
      _ ≤ (max 2 C : ℕ) * ((q : ℝ) - 1)⁻¹ := by gcongr; exact sum_inv_pow_Icc_le hq.two_le _
  · have hpart1 : ∑ k ∈ Finset.Icc 1 K with k ≤ m, (qCount q k D : ℝ) / (q : ℝ) ^ k ≤
        2 * ((q : ℝ) - 1)⁻¹ :=
      hle_part1.trans ((sum_half_pow_Icc_le (min K m)).trans
        (by gcongr; exact sum_inv_pow_Icc_le hq.two_le _))
    have hzero : ∑ k ∈ Finset.Icc 1 K with ¬ k ≤ m, (qCount q k D : ℝ) / (q : ℝ) ^ k = 0 :=
      Finset.sum_eq_zero fun k hk ↦ by
        rw [Finset.mem_filter] at hk
        rw [qCount_eq_zero_of_odd_factorization hq hD0 hodd (lt_of_not_ge hk.2),
          Nat.cast_zero, zero_div]
    have hqm1 : (0 : ℝ) < (q : ℝ) - 1 := sub_pos.mpr (by exact_mod_cast hq.one_lt)
    rw [hzero, add_zero]
    exact hpart1.trans (mul_le_mul_of_nonneg_right hM2 (by positivity))

private theorem qCount_sum_odd {D K : ℕ} (hq2 : q ≠ 2) (hD : 1 ≤ D) :
    ∑ k ∈ Finset.range (K + 1), (qCount q k D : ℝ) / (q : ℝ) ^ k ≤
      (1 - (q : ℝ)⁻¹)⁻¹ ^ 2 := by
  have h1 := @qCount_sum_bound q hq D K 2 hD (fun s D₀ hs hD₀ ↦ sq_add_card_le_two_of_odd_prime hq hq2 hs hD₀)
  simp only [max_self, Nat.cast_ofNat] at h1
  have hq2' : (2 : ℝ) ≤ q := by exact_mod_cast hq.two_le
  have hqm1 : 0 < (q : ℝ) - 1 := by linarith
  have hq0 : (q : ℝ) ≠ 0 := by linarith
  refine h1.trans ?_
  rw [show 1 - (q : ℝ)⁻¹ = ((q : ℝ) - 1) / q by field_simp [hq0], inv_div, div_pow,
    le_div_iff₀ (pow_pos hqm1 2)]
  field_simp [hqm1.ne']
  nlinarith

end PrimeQCount

private theorem qCount_sum_two {D K : ℕ} (hD : 1 ≤ D) :
    ∑ k ∈ Finset.range (K + 1), (qCount 2 k D : ℝ) / (2 : ℝ) ^ k ≤ 5 := by
  have h1 := @qCount_sum_bound 2 Nat.prime_two D K 4 hD
    (fun s D₀ hs hD₀ ↦ sq_add_card_le_four_of_two hs hD₀)
  norm_num at h1 ⊢
  exact h1

private theorem card_primitiveReducedForms_filter_a_eq {D a : ℕ} (hD : D ≠ 0) (ha : a ≠ 0) :
    #{f ∈ TauCeti.primitiveReducedForms D | f.a = (a : ℤ)} ≤
      2 * ∏ q ∈ a.primeFactors, qCount q (a.factorization q) D := by
  classical
  have : NeZero a := ⟨ha⟩
  set S_red : Finset (TauCeti.BinaryQuadraticForm ℤ) :=
    {f ∈ TauCeti.primitiveReducedForms D | f.a = (a : ℤ)}
  set S_zmod : Finset (ZMod a) :=
    Finset.univ.filter (fun x : ZMod a ↦ ((a : ℕ) : ℤ) ∣ (x.val : ℤ) ^ 2 + (D : ℤ))
  let ψ : TauCeti.BinaryQuadraticForm ℤ → Fin 2 × ZMod a := fun f ↦
    (⟨if f.b ≤ 0 then 0 else 1, by split_ifs <;> norm_num⟩, (f.b : ZMod a))
  have hmaps : ∀ f ∈ S_red, ψ f ∈ (Finset.univ : Finset (Fin 2)) ×ˢ S_zmod := by
    intro f hf
    rw [Finset.mem_filter] at hf
    have hmem := (TauCeti.mem_reducedForms hD).mp
      (TauCeti.primitiveReducedForms_subset_reducedForms D hf.1)
    have hdisc : f.b ^ 2 - 4 * (a : ℤ) * f.c = -(D : ℤ) := by
      simpa [TauCeti.BinaryQuadraticForm.discrim_def, discrim, hf.2] using hmem.1
    have hdvd_a : (a : ℤ) ∣ f.b ^ 2 + (D : ℤ) := ⟨4 * f.c, by linarith⟩
    have hm : ((f.b : ZMod a).val : ℤ) ≡ f.b [ZMOD (a : ℤ)] := by
      rw [Int.modEq_iff_dvd, ← ZMod.intCast_zmod_eq_zero_iff_dvd]; simp
    have hx_dvd : ((a : ℕ) : ℤ) ∣ ((f.b : ZMod a).val : ℤ) ^ 2 + (D : ℤ) :=
      ((hm.pow 2).add_right _).symm.dvd_iff.mp hdvd_a
    exact Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx_dvd⟩⟩
  have hinj : Set.InjOn ψ S_red := by
    intro f₁ hf₁ f₂ hf₂ heq
    have hf₁' := Finset.mem_filter.mp hf₁
    have hf₂' := Finset.mem_filter.mp hf₂
    have hm1 := (TauCeti.mem_reducedForms hD).mp
      (TauCeti.primitiveReducedForms_subset_reducedForms D hf₁'.1)
    have hm2 := (TauCeti.mem_reducedForms hD).mp
      (TauCeti.primitiveReducedForms_subset_reducedForms D hf₂'.1)
    have hfst := congrArg (fun x : Fin 2 × ZMod a ↦ x.1.val) heq
    have hsnd := congrArg (fun x : Fin 2 × ZMod a ↦ x.2) heq
    dsimp [ψ] at hfst hsnd
    have hsame_sign : f₁.b ≤ 0 ↔ f₂.b ≤ 0 := by
      by_cases h1 : f₁.b ≤ 0 <;> by_cases h2 : f₂.b ≤ 0 <;> simp [h1, h2] at hfst ⊢
    have hgt_neg_a : ∀ f ∈ S_red, -(a : ℤ) < f.b := by
      intro f hf
      rw [Finset.mem_filter] at hf
      have hm := (TauCeti.mem_reducedForms hD).mp
        (TauCeti.primitiveReducedForms_subset_reducedForms D hf.1)
      have hba : |f.b| ≤ (a : ℤ) := hf.2 ▸ hm.2.1
      have hne : f.b ≠ -(a : ℤ) := fun h ↦ by
        have := hm.2.2.2 (Or.inl (by rw [h, hf.2, abs_neg, abs_of_nonneg (by positivity)]))
        omega
      exact lt_of_le_of_ne (abs_le.mp hba).1 hne.symm
    have hba1 : f₁.b ≤ (a : ℤ) := (abs_le.mp (hf₁'.2 ▸ hm1.2.1)).2
    have hba2 : f₂.b ≤ (a : ℤ) := (abs_le.mp (hf₂'.2 ▸ hm2.2.1)).2
    have h1gt := hgt_neg_a f₁ hf₁
    have h2gt := hgt_neg_a f₂ hf₂
    have hlt_a : |f₁.b - f₂.b| < (a : ℤ) := by
      rw [abs_lt]; by_cases hb : f₁.b ≤ 0 <;> have := hsame_sign <;> omega
    have hdvd_diff : (a : ℤ) ∣ f₁.b - f₂.b := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, hsnd, sub_self]
    have hb_eq : f₁.b = f₂.b := by linarith [Int.eq_zero_of_abs_lt_dvd hdvd_diff hlt_a]
    have hd1 : f₁.b ^ 2 - 4 * (a : ℤ) * f₁.c = -(D : ℤ) := by
      simpa [TauCeti.BinaryQuadraticForm.discrim_def, discrim, hf₁'.2] using hm1.1
    have hd2 : f₂.b ^ 2 - 4 * (a : ℤ) * f₂.c = -(D : ℤ) := by
      simpa [TauCeti.BinaryQuadraticForm.discrim_def, discrim, hf₂'.2] using hm2.1
    have hc_eq : f₁.c = f₂.c :=
      mul_left_cancel₀ (by exact_mod_cast (by omega : 4 * a ≠ 0) : (4 * (a : ℤ)) ≠ 0)
        (by rw [hb_eq] at hd1; linarith)
    ext <;> [exact hf₁'.2.trans hf₂'.2.symm; exact hb_eq; exact hc_eq]
  have hle1 : S_red.card ≤ 2 * S_zmod.card :=
    (Finset.card_le_card_of_injOn ψ hmaps hinj).trans_eq (by rw [Finset.card_product, Finset.card_fin])
  let e := ZMod.equivPi a ha
  let S_prod : Finset (∀ q : a.primeFactors, ℕ) :=
    Fintype.piFinset fun q : a.primeFactors ↦
      (Finset.range ((q : ℕ) ^ a.factorization q)).filter
        (fun y ↦ (q : ℕ) ^ a.factorization q ∣ y ^ 2 + D)
  let e' : ZMod a → ∀ q : a.primeFactors, ℕ := fun x q ↦ (e x q).val
  have he'_inj : Set.InjOn e' S_zmod := by
    intro x₁ _ x₂ _ h
    apply e.injective; ext q
    have : NeZero ((q : ℕ) ^ a.factorization q) :=
      ⟨(pow_pos (Nat.prime_of_mem_primeFactors q.2).pos _).ne'⟩
    exact ZMod.val_injective _ (congr_fun h q)
  have hmaps2 : ∀ x ∈ S_zmod, e' x ∈ S_prod := by
    intro x hx
    have hx' : ((a : ℕ) : ℤ) ∣ (x.val : ℤ) ^ 2 + (D : ℤ) := (Finset.mem_filter.mp hx).2
    rw [Fintype.mem_piFinset]; intro q
    have : NeZero ((q : ℕ) ^ a.factorization q) :=
      ⟨(pow_pos (Nat.prime_of_mem_primeFactors q.2).pos _).ne'⟩
    have he_val : e x q = ((x.val : ℕ) : ZMod ((q : ℕ) ^ a.factorization q)) := by
      conv_lhs => rw [← ZMod.natCast_zmod_val x]
      rw [map_natCast]; rfl
    have hqk_n : (q : ℕ) ^ a.factorization q ∣ x.val ^ 2 + D :=
      (Nat.ordProj_dvd a q).trans (by exact_mod_cast hx')
    have hmod : (e' x q) ^ 2 + D ≡ x.val ^ 2 + D [MOD (q : ℕ) ^ a.factorization q] := by
      dsimp [e']; rw [he_val, ZMod.val_natCast]
      exact ((Nat.mod_modEq x.val _).pow 2).add_right D
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (ZMod.val_lt _),
      (hmod.dvd_iff dvd_rfl).mpr hqk_n⟩
  have hcard_prod : S_prod.card = ∏ q ∈ a.primeFactors, qCount q (a.factorization q) D := by
    simpa only [S_prod, Fintype.card_piFinset, qCount] using
      Finset.prod_coe_sort a.primeFactors (fun q ↦ qCount q (a.factorization q) D)
  exact hle1.trans (Nat.mul_le_mul_left 2 ((Finset.card_le_card_of_injOn e' hmaps2 he'_inj).trans_eq hcard_prod))

theorem sum_inv_a_primitiveReducedForms_le :
    ∃ C₀ : ℝ, 0 < C₀ ∧ ∀ D : ℕ, 1 ≤ D →
      ∑ f ∈ TauCeti.primitiveReducedForms D, (f.a : ℝ)⁻¹ ≤ C₀ * (Real.log (D + 2)) ^ 2 := by
  classical
  obtain ⟨CM, hCM⟩ := TauCeti.exists_abs_prod_primesLE_one_sub_inv_inv_sub_exp_mul_log_le
  set K₀ := Real.exp Real.eulerMascheroniConstant + |CM| / Real.log 2
  have hK₀_pos : 0 < K₀ := by positivity
  refine ⟨10 * K₀ ^ 2, by positivity, fun D hD ↦ ?_⟩
  have hD0 : D ≠ 0 := by omega
  set B := (D / 3).sqrt
  set P := Nat.primesLE (max B 2)
  have hmaps : ∀ f ∈ TauCeti.primitiveReducedForms D, f.a.toNat ∈ Finset.Icc 1 B := by
    intro f hf
    have ha_pos := TauCeti.a_pos_of_mem_reducedForms
      (TauCeti.primitiveReducedForms_subset_reducedForms D hf)
    have h3 := three_mul_a_sq_le_of_mem_primitiveReducedForms hD0 hf
    have h3n : f.a.toNat * f.a.toNat ≤ D / 3 := (Nat.le_div_iff_mul_le (by norm_num)).mpr <| by
      zify; rw [Int.ofNat_toNat, max_eq_left ha_pos.le]; nlinarith
    exact Finset.mem_Icc.mpr ⟨by omega, Nat.le_sqrt.mpr h3n⟩
  rw [← Finset.sum_fiberwise_of_maps_to hmaps (fun f ↦ (f.a : ℝ)⁻¹)]
  let term : ℕ → ℕ → ℝ := fun q k ↦ (qCount q k D : ℝ) / (q : ℝ) ^ k
  have hsub_P : ∀ a ∈ Finset.Icc 1 B, a.primeFactors ⊆ P := fun a ha q hq ↦ by
    rw [Finset.mem_Icc] at ha
    exact Nat.mem_primesLE.mpr ⟨(Nat.le_of_dvd (by omega)
      (Nat.dvd_of_mem_primeFactors hq)).trans (ha.2.trans (le_max_left _ _)),
      Nat.prime_of_mem_primeFactors hq⟩
  have hfib : ∑ a ∈ Finset.Icc 1 B, ∑ f ∈ TauCeti.primitiveReducedForms D with f.a.toNat = a,
        (f.a : ℝ)⁻¹ ≤
      2 * ∑ a ∈ Finset.Icc 1 B, ∏ q ∈ P, term q (a.factorization q) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun a ha ↦ ?_
    have ha1 : 1 ≤ a := (Finset.mem_Icc.mp ha).1
    have ha0 : a ≠ 0 := by omega
    have hfilter : {f ∈ TauCeti.primitiveReducedForms D | f.a.toNat = a} =
        {f ∈ TauCeti.primitiveReducedForms D | f.a = (a : ℤ)} := by
      ext f; simp only [Finset.mem_filter]
      exact and_congr_right fun hf ↦ by
        have := TauCeti.a_pos_of_mem_reducedForms (TauCeti.primitiveReducedForms_subset_reducedForms D hf)
        omega
    have hsum_const : ∑ f ∈ TauCeti.primitiveReducedForms D with f.a.toNat = a, (f.a : ℝ)⁻¹ =
        ({f ∈ TauCeti.primitiveReducedForms D | f.a = (a : ℤ)}.card : ℝ) / a := by
      rw [hfilter, Finset.sum_congr rfl (fun f hf ↦ by
        rw [(Finset.mem_filter.mp hf).2, Int.cast_natCast]), Finset.sum_const, nsmul_eq_mul,
        div_eq_mul_inv]
    have hcard : ({f ∈ TauCeti.primitiveReducedForms D | f.a = (a : ℤ)}.card : ℝ) ≤
        2 * ∏ q ∈ a.primeFactors, (qCount q (a.factorization q) D : ℝ) := by
      exact_mod_cast card_primitiveReducedForms_filter_a_eq hD0 ha0
    have hprod_a : (∏ q ∈ a.primeFactors, (q : ℝ) ^ a.factorization q) = a := by
      exact_mod_cast (Nat.prod_primeFactors_pow_factorization ha0).symm
    have hprod_ext : ∏ q ∈ a.primeFactors, term q (a.factorization q) =
        ∏ q ∈ P, term q (a.factorization q) :=
      Finset.prod_subset (hsub_P a ha) fun q _ hq_not ↦ by
        rw [← Nat.support_factorization] at hq_not
        simp [term, Finsupp.notMem_support_iff.mp hq_not, qCount_zero_eq_one]
    rw [hsum_const, ← hprod_ext]
    calc
      ({f ∈ TauCeti.primitiveReducedForms D | f.a = (a : ℤ)}.card : ℝ) / a
          ≤ (2 * ∏ q ∈ a.primeFactors, (qCount q (a.factorization q) D : ℝ)) /
              (∏ q ∈ a.primeFactors, (q : ℝ) ^ a.factorization q) := by rw [hprod_a]; gcongr
      _ = 2 * ∏ q ∈ a.primeFactors, term q (a.factorization q) := by
          rw [mul_div_assoc, Finset.prod_div_distrib]
  have hprod_sum : ∑ a ∈ Finset.Icc 1 B, ∏ q ∈ P, term q (a.factorization q) ≤
      ∏ q ∈ P, ∑ k ∈ Finset.range (B + 1), term q k := by
    rw [Finset.prod_sum]
    let φ : ℕ → ∀ q ∈ P, ℕ := fun a q _ ↦ a.factorization q
    have hmaps_phi : ∀ a ∈ Finset.Icc 1 B, φ a ∈ P.pi fun _ ↦ Finset.range (B + 1) := by
      intro a ha
      rw [Finset.mem_Icc] at ha; rw [Finset.mem_pi]; intro q hq
      rw [Finset.mem_range]; dsimp only [φ]
      by_cases hqa : q ∈ a.primeFactors
      · have hqp := Nat.prime_of_mem_primeFactors hqa
        have hqk_le : q ^ a.factorization q ≤ a := Nat.le_of_dvd (by omega) (Nat.ordProj_dvd a q)
        have := Nat.lt_two_pow_self (n := a.factorization q)
        have := Nat.pow_le_pow_left hqp.two_le (a.factorization q)
        omega
      · rw [Finsupp.notMem_support_iff.mp hqa]; omega
    have prod_P : ∀ a ∈ Finset.Icc 1 B, ∏ q ∈ P, q ^ a.factorization q = a := fun a ha ↦ by
      rw [Finset.mem_Icc] at ha
      rw [← Finset.prod_subset (hsub_P a (Finset.mem_Icc.mpr ha)) fun q _ hq ↦ by
        rw [Finsupp.notMem_support_iff.mp hq, pow_zero]]
      exact (Nat.prod_primeFactors_pow_factorization (by omega)).symm
    have hinj_phi : Set.InjOn φ (Finset.Icc 1 B) := by
      intro a₁ ha₁ a₂ ha₂ heq
      rw [← prod_P a₁ ha₁, ← prod_P a₂ ha₂]
      exact Finset.prod_congr rfl fun q hq ↦ congr_arg _ (congr_fun (congr_fun heq q) hq)
    have hsub_sum : ∑ g ∈ (Finset.Icc 1 B).image φ,
          ∏ q ∈ P.attach, term q.1 (g q.1 q.2) ≤
        ∑ g ∈ P.pi (fun _ ↦ Finset.range (B + 1)),
          ∏ q ∈ P.attach, term q.1 (g q.1 q.2) :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.image_subset_iff.mpr hmaps_phi)
        fun _ _ _ ↦ Finset.prod_nonneg fun _ _ ↦ by positivity
    rw [Finset.sum_image hinj_phi] at hsub_sum
    exact le_trans (Finset.sum_le_sum fun a _ ↦ le_of_eq
      (Finset.prod_attach P (fun q ↦ term q (a.factorization q))).symm) hsub_sum
  have h2_mem : 2 ∈ P := Nat.mem_primesLE.mpr ⟨le_max_right B 2, Nat.prime_two⟩
  have hnonneg_P : ∀ S : Finset ℕ, (∀ q ∈ S, q.Prime) → 0 ≤ ∏ q ∈ S, (1 - (q : ℝ)⁻¹)⁻¹ :=
    fun S hS ↦ Finset.prod_nonneg fun q hq ↦ by
      have hq1 : (1 : ℝ) < q := by exact_mod_cast (hS q hq).one_lt
      have : 0 < 1 - (q : ℝ)⁻¹ := sub_pos.mpr (inv_lt_one_of_one_lt₀ hq1)
      positivity
  have hnonneg_erase := hnonneg_P (P.erase 2) fun q hq ↦
    Nat.prime_of_mem_primesLE (Finset.mem_erase.mp hq).2
  have heuler : ∏ q ∈ P, ∑ k ∈ Finset.range (B + 1), term q k ≤
      5 * (∏ q ∈ P, (1 - (q : ℝ)⁻¹)⁻¹) ^ 2 := by
    rw [← Finset.mul_prod_erase P (fun q ↦ ∑ k ∈ Finset.range (B + 1), term q k) h2_mem]
    have htwo : ∑ k ∈ Finset.range (B + 1), term 2 k ≤ 5 := qCount_sum_two hD
    have hodd : ∏ q ∈ P.erase 2, ∑ k ∈ Finset.range (B + 1), term q k ≤
        ∏ q ∈ P.erase 2, (1 - (q : ℝ)⁻¹)⁻¹ ^ 2 :=
      Finset.prod_le_prod₀ (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity) fun q hq ↦
        qCount_sum_odd (Nat.prime_of_mem_primesLE (Finset.mem_erase.mp hq).2)
          (Finset.mem_erase.mp hq).1 hD
    have hodd2 : ∏ q ∈ P.erase 2, (1 - (q : ℝ)⁻¹)⁻¹ ^ 2 ≤
        (∏ q ∈ P, (1 - (q : ℝ)⁻¹)⁻¹) ^ 2 := by
      rw [Finset.prod_pow (P.erase 2), ← Finset.mul_prod_erase P (fun q ↦ (1 - (q : ℝ)⁻¹)⁻¹) h2_mem]
      have hprod_le : ∏ q ∈ P.erase 2, (1 - (q : ℝ)⁻¹)⁻¹ ≤
          (1 - (2 : ℝ)⁻¹)⁻¹ * ∏ q ∈ P.erase 2, (1 - (q : ℝ)⁻¹)⁻¹ :=
        le_mul_of_one_le_left hnonneg_erase (by norm_num)
      nlinarith [hnonneg_erase]
    have hnonneg_prod : 0 ≤ ∏ q ∈ P.erase 2, ∑ k ∈ Finset.range (B + 1), term q k :=
      Finset.prod_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity
    calc
      (∑ k ∈ Finset.range (B + 1), term 2 k) *
          ∏ q ∈ P.erase 2, ∑ k ∈ Finset.range (B + 1), term q k
          ≤ 5 * ∏ q ∈ P.erase 2, (1 - (q : ℝ)⁻¹)⁻¹ ^ 2 :=
            mul_le_mul htwo hodd hnonneg_prod (by positivity)
      _ ≤ 5 * (∏ q ∈ P, (1 - (q : ℝ)⁻¹)⁻¹) ^ 2 := by gcongr
  have hmertens : ∏ q ∈ P, (1 - (q : ℝ)⁻¹)⁻¹ ≤ K₀ * Real.log (D + 2) := by
    have hm := hCM ((max B 2 : ℕ) : ℝ) (by exact_mod_cast le_max_right B 2)
    rw [Nat.floor_natCast] at hm
    have hle : ∏ q ∈ P, (1 - (q : ℝ)⁻¹)⁻¹ ≤
        Real.exp Real.eulerMascheroniConstant * Real.log ((max B 2 : ℕ) : ℝ) + |CM| := by
      linarith [(abs_le.mp hm).2, le_abs_self CM]
    have hB_le : max B 2 ≤ D + 2 := by
      have : B ≤ D := (Nat.sqrt_le_self _).trans (Nat.div_le_self D 3)
      omega
    have hlog_le : Real.log ((max B 2 : ℕ) : ℝ) ≤ Real.log (D + 2) :=
      Real.log_le_log (by positivity) (by exact_mod_cast hB_le)
    have hlog2 : Real.log 2 ≤ Real.log (D + 2) :=
      Real.log_le_log (by norm_num) (by exact_mod_cast (by omega : 2 ≤ D + 2))
    have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
    have hCM_le : |CM| ≤ (|CM| / Real.log 2) * Real.log (D + 2) := by
      calc |CM| = (|CM| / Real.log 2) * Real.log 2 := by field_simp [hlog2_pos.ne']
        _ ≤ (|CM| / Real.log 2) * Real.log (D + 2) := by gcongr
    calc
      ∏ q ∈ P, (1 - (q : ℝ)⁻¹)⁻¹
          ≤ Real.exp Real.eulerMascheroniConstant * Real.log ((max B 2 : ℕ) : ℝ) + |CM| := hle
      _ ≤ Real.exp Real.eulerMascheroniConstant * Real.log (D + 2) +
            (|CM| / Real.log 2) * Real.log (D + 2) := add_le_add (by gcongr) hCM_le
      _ = K₀ * Real.log (D + 2) := by ring
  have hlogD : 0 ≤ Real.log (D + 2) :=
    Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ D + 2))
  have hnonneg_full := hnonneg_P P fun q hq ↦ Nat.prime_of_mem_primesLE hq
  calc
    ∑ a ∈ Finset.Icc 1 B, ∑ f ∈ TauCeti.primitiveReducedForms D with f.a.toNat = a, (f.a : ℝ)⁻¹
        ≤ 2 * ∑ a ∈ Finset.Icc 1 B, ∏ q ∈ P, term q (a.factorization q) := hfib
    _ ≤ 2 * ∏ q ∈ P, ∑ k ∈ Finset.range (B + 1), term q k := by gcongr
    _ ≤ 2 * (5 * (∏ q ∈ P, (1 - (q : ℝ)⁻¹)⁻¹) ^ 2) := by gcongr
    _ ≤ 2 * (5 * (K₀ * Real.log (D + 2)) ^ 2) := by gcongr
    _ = 10 * K₀ ^ 2 * (Real.log (D + 2)) ^ 2 := by ring

end ClassNumberSumBound

/-! ## Section 4: Class Polynomial Size Bound and Discriminant Lower Bound -/

section ClassPolyBound

theorem norm_hilbertClassPolynomial_eval_rat_le :
    ∃ C₁ : ℝ, 0 < C₁ ∧ ∀ (u : ℤ) (v : ℕ), 0 < v → ∀ (D : ℕ) [NeZero D],
      ‖((v : ℂ) ^ (TauCeti.BinaryQuadraticForm.hilbertClassPolynomial D).natDegree *
        (TauCeti.BinaryQuadraticForm.hilbertClassPolynomial D).eval ((u : ℂ) / v))‖ ≤
        Real.exp (C₁ * (1 + Real.log (|(u : ℝ)| + v + 2)) *
          Real.sqrt D * (Real.log (D + 2)) ^ 2) := by
  classical
  obtain ⟨C₀, hC₀, hsum_a⟩ := sum_inv_a_primitiveReducedForms_le
  refine ⟨7 * C₀, by positivity, fun u v hv D _ ↦ ?_⟩
  have hsumD := hsum_a D (Nat.pos_of_ne_zero (NeZero.ne D))
  have hfin : Fintype (TauCeti.BinaryQuadraticForm.PosDefProperClass D) := Fintype.ofFinite _
  rw [TauCeti.BinaryQuadraticForm.natDegree_hilbertClassPolynomial D,
    @TauCeti.BinaryQuadraticForm.hilbertClassPolynomial_eq_prod D _ hfin]
  have hprod_bij :
      ∏ f : TauCeti.primitiveReducedForms D,
        (Polynomial.X - Polynomial.C (TauCeti.BinaryQuadraticForm.singularModulus D
          (Quotient.mk'' ⟨f.1,
            TauCeti.BinaryQuadraticForm.mem_posDef_inf_primitiveForms_of_mem_primitiveReducedForms f.2⟩))) =
      ∏ q ∈ @Finset.univ _ hfin,
        (Polynomial.X - Polynomial.C (TauCeti.BinaryQuadraticForm.singularModulus D q)) :=
    Finset.prod_bijective _
      TauCeti.BinaryQuadraticForm.posDefProperClass_mk_primitiveReducedForms_bijective
      (by simp) (fun _ _ ↦ rfl)
  have hv_ne : (v : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hv.ne'
  have hprod_v : (v : ℂ) ^ (TauCeti.primitiveReducedForms D).card *
      ∏ f : TauCeti.primitiveReducedForms D,
        (Polynomial.X - Polynomial.C (TauCeti.BinaryQuadraticForm.singularModulus D
          (Quotient.mk'' ⟨f.1, TauCeti.BinaryQuadraticForm.mem_posDef_inf_primitiveForms_of_mem_primitiveReducedForms f.2⟩))).eval
          ((u : ℂ) / v) =
      ∏ f : TauCeti.primitiveReducedForms D,
        ((u : ℂ) - (v : ℂ) * TauCeti.BinaryQuadraticForm.singularModulus D
          (Quotient.mk'' ⟨f.1, TauCeti.BinaryQuadraticForm.mem_posDef_inf_primitiveForms_of_mem_primitiveReducedForms f.2⟩)) := by
    rw [show (v : ℂ) ^ (TauCeti.primitiveReducedForms D).card =
        ∏ _f : TauCeti.primitiveReducedForms D, (v : ℂ) by simp, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun f _ ↦ ?_
    simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
    field_simp [hv_ne]
  rw [← hprod_bij, Polynomial.eval_prod, hprod_v, norm_prod]
  set M : ℝ := |(u : ℝ)| + v + 2
  have hM3 : 3 ≤ M := by
    have : (1 : ℝ) ≤ v := by exact_mod_cast hv
    linarith [abs_nonneg (u : ℝ)]
  have hlogM_pos : 0 < Real.log M := Real.log_pos (by linarith)
  have h19 : (19 : ℝ) ≤ Real.exp 3 := by
    have h27 : (2.7182818283 : ℝ) ^ 3 ≤ Real.exp 3 := by
      simpa [← Real.exp_nat_mul] using pow_le_pow_left₀ (by norm_num) Real.exp_one_gt_d9.le 3
    linarith [(by norm_num : (19 : ℝ) ≤ (2.7182818283 : ℝ) ^ 3)]
  have hpi : π ≤ 4 := Real.pi_lt_d6.le.trans (by norm_num)
  have hfactor : ∀ f : TauCeti.primitiveReducedForms D,
      ‖(u : ℂ) - (v : ℂ) * TauCeti.BinaryQuadraticForm.singularModulus D
          (Quotient.mk'' ⟨f.1, TauCeti.BinaryQuadraticForm.mem_posDef_inf_primitiveForms_of_mem_primitiveReducedForms f.2⟩)‖ ≤
        Real.exp (3 * (1 + Real.log M) + π * Real.sqrt D / f.1.a) := by
    intro f
    set z := TauCeti.BinaryQuadraticForm.singularModulus D
      (Quotient.mk'' ⟨f.1, TauCeti.BinaryQuadraticForm.mem_posDef_inf_primitiveForms_of_mem_primitiveReducedForms f.2⟩)
    have hsm := norm_singularModulus_le f.2
    have ha_pos : (0 : ℝ) < f.1.a := Int.cast_pos.mpr
      (TauCeti.a_pos_of_mem_reducedForms (TauCeti.primitiveReducedForms_subset_reducedForms D f.2))
    have hexp_ge1 : 1 ≤ Real.exp (π * Real.sqrt D / f.1.a) :=
      Real.one_le_exp (div_nonneg (mul_nonneg Real.pi_pos.le (Real.sqrt_nonneg _)) ha_pos.le)
    have hstep1 : ‖(u : ℂ) - (v : ℂ) * z‖ ≤
        |(u : ℝ)| + v * (19 * Real.exp (π * Real.sqrt D / f.1.a)) :=
      (norm_sub_le (u : ℂ) ((v : ℂ) * z)).trans (by simp; gcongr)
    have hstep2 : |(u : ℝ)| + v * (19 * Real.exp (π * Real.sqrt D / f.1.a)) ≤
        19 * M * Real.exp (π * Real.sqrt D / f.1.a) := by
      have h1 : |(u : ℝ)| ≤ |(u : ℝ)| * Real.exp (π * Real.sqrt D / f.1.a) :=
        le_mul_of_one_le_right (abs_nonneg _) hexp_ge1
      have h2 : |(u : ℝ)| + 19 * (v : ℝ) ≤ 19 * M := by dsimp [M]; linarith [abs_nonneg (u : ℝ)]
      nlinarith [Real.exp_pos (π * Real.sqrt D / f.1.a)]
    calc
      ‖(u : ℂ) - (v : ℂ) * z‖ ≤ 19 * M * Real.exp (π * Real.sqrt D / f.1.a) := hstep1.trans hstep2
      _ ≤ Real.exp 3 * Real.exp (Real.log M) * Real.exp (π * Real.sqrt D / f.1.a) := by
          rw [Real.exp_log (by linarith)]; gcongr
      _ = Real.exp (3 + Real.log M + π * Real.sqrt D / f.1.a) := by rw [← Real.exp_add, ← Real.exp_add]
      _ ≤ Real.exp (3 * (1 + Real.log M) + π * Real.sqrt D / f.1.a) := by gcongr; linarith
  have hprod_le : (∏ f : TauCeti.primitiveReducedForms D,
        ‖(u : ℂ) - (v : ℂ) * TauCeti.BinaryQuadraticForm.singularModulus D
          (Quotient.mk'' ⟨f.1, TauCeti.BinaryQuadraticForm.mem_posDef_inf_primitiveForms_of_mem_primitiveReducedForms f.2⟩)‖) ≤
      Real.exp (∑ f ∈ TauCeti.primitiveReducedForms D,
        (3 * (1 + Real.log M) + π * Real.sqrt D / f.a)) := by
    calc
      (∏ f : TauCeti.primitiveReducedForms D, _)
          ≤ ∏ f : TauCeti.primitiveReducedForms D,
              Real.exp (3 * (1 + Real.log M) + π * Real.sqrt D / f.1.a) :=
            Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) (fun f _ ↦ hfactor f)
      _ = Real.exp (∑ f ∈ TauCeti.primitiveReducedForms D,
            (3 * (1 + Real.log M) + π * Real.sqrt D / f.a)) := by
          rw [Finset.prod_coe_sort (TauCeti.primitiveReducedForms D)
            (fun f ↦ Real.exp (3 * (1 + Real.log M) + π * Real.sqrt D / f.a)), Real.exp_sum]
  refine hprod_le.trans (Real.exp_le_exp.mpr ?_)
  have hcard_le : ((TauCeti.primitiveReducedForms D).card : ℝ) ≤
      Real.sqrt D * ∑ f ∈ TauCeti.primitiveReducedForms D, (f.a : ℝ)⁻¹ := by
    rw [Finset.mul_sum, Finset.card_eq_sum_ones, Nat.cast_sum, Nat.cast_one]
    refine Finset.sum_le_sum fun f hf ↦ ?_
    have ha_pos : (0 : ℝ) < f.a := Int.cast_pos.mpr
      (TauCeti.a_pos_of_mem_reducedForms (TauCeti.primitiveReducedForms_subset_reducedForms D hf))
    rw [← div_eq_mul_inv, one_le_div ha_pos]
    exact a_le_sqrt_of_mem_primitiveReducedForms hf
  have hsum_split : ∑ f ∈ TauCeti.primitiveReducedForms D,
        (3 * (1 + Real.log M) + π * Real.sqrt D / f.a) =
      3 * (1 + Real.log M) * (TauCeti.primitiveReducedForms D).card +
        π * Real.sqrt D * ∑ f ∈ TauCeti.primitiveReducedForms D, (f.a : ℝ)⁻¹ := by
    simp only [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, div_eq_mul_inv, mul_assoc,
      ← Finset.mul_sum]
    ring
  have hnonneg_sum : 0 ≤ ∑ f ∈ TauCeti.primitiveReducedForms D, (f.a : ℝ)⁻¹ :=
    Finset.sum_nonneg fun f hf ↦ inv_nonneg.mpr (by
      exact_mod_cast (TauCeti.a_pos_of_mem_reducedForms
        (TauCeti.primitiveReducedForms_subset_reducedForms D hf)).le)
  rw [hsum_split]
  calc
    3 * (1 + Real.log M) * (TauCeti.primitiveReducedForms D).card +
        π * Real.sqrt D * ∑ f ∈ TauCeti.primitiveReducedForms D, (f.a : ℝ)⁻¹
        ≤ (3 * (1 + Real.log M) + π) * Real.sqrt D *
            ∑ f ∈ TauCeti.primitiveReducedForms D, (f.a : ℝ)⁻¹ := by
          have := mul_le_mul_of_nonneg_left hcard_le (by positivity : 0 ≤ 3 * (1 + Real.log M))
          linarith
    _ ≤ 7 * (1 + Real.log M) * Real.sqrt D * ∑ f ∈ TauCeti.primitiveReducedForms D, (f.a : ℝ)⁻¹ := by
          gcongr; linarith
    _ ≤ 7 * (1 + Real.log M) * Real.sqrt D * (C₀ * (Real.log (D + 2)) ^ 2) := by gcongr
    _ = 7 * C₀ * (1 + Real.log (|(u : ℝ)| + v + 2)) * Real.sqrt D * (Real.log (D + 2)) ^ 2 := by
          ring

theorem sqrt_disc_lower_bound_of_prime_dvd_hilbertClassPolynomial (u : ℤ) {v : ℕ} (hv : 0 < v) :
    ∃ c : ℝ, 0 < c ∧ ∃ P₀ : ℕ, 100 ≤ P₀ ∧
      ∀ (p : ℕ), p.Prime → P₀ ≤ p → ∀ (D : ℕ) [NeZero D] (H : ℤ[X]),
        H.map (Int.castRingHom ℂ) = TauCeti.BinaryQuadraticForm.hilbertClassPolynomial D →
        ratClearedEval H u v ≠ 0 → (p : ℤ) ∣ ratClearedEval H u v →
        c * Real.log p / (Real.log (Real.log p)) ^ 2 ≤ Real.sqrt D := by
  obtain ⟨C₁, hC₁, hnorm⟩ := norm_hilbertClassPolynomial_eval_rat_le
  set K : ℝ := max 1 (C₁ * (1 + Real.log (|(u : ℝ)| + v + 2)))
  have hK1 : 1 ≤ K := le_max_left _ _
  have hKpos : 0 < K := by linarith
  refine ⟨1 / (9 * K), by positivity, 100, le_rfl, fun p hp hp100 D _ H hH hne hdvd ↦ ?_⟩
  have hD : 1 ≤ D := Nat.pos_of_ne_zero (NeZero.ne D)
  have hp_le_abs : (p : ℝ) ≤ |(ratClearedEval H u v : ℝ)| := by
    exact_mod_cast Int.le_of_dvd (abs_pos.mpr hne) (Int.dvd_natAbs.mp (by simpa using hdvd))
  have hvC : ((v : ℤ) : ℂ) ≠ 0 := by exact_mod_cast hv.ne'
  have hdeg_eq : H.natDegree = (TauCeti.BinaryQuadraticForm.hilbertClassPolynomial D).natDegree := by
    rw [← hH, Polynomial.natDegree_map_eq_of_injective Int.cast_injective]
  have hvalC : |(ratClearedEval H u v : ℝ)| =
      ‖((v : ℂ) ^ (TauCeti.BinaryQuadraticForm.hilbertClassPolynomial D).natDegree *
        (TauCeti.BinaryQuadraticForm.hilbertClassPolynomial D).eval ((u : ℂ) / v))‖ := by
    rw [← Real.norm_eq_abs, ← Complex.norm_real, Complex.ofReal_intCast,
      ratClearedEval_cast_field H u hvC, hdeg_eq, hH]; simp
  have hbound := (hp_le_abs.trans_eq hvalC).trans (hnorm u v hv D)
  have hboundK : (p : ℝ) ≤ Real.exp (K * Real.sqrt D * (Real.log (D + 2)) ^ 2) :=
    hbound.trans (Real.exp_le_exp.mpr (by have := le_max_right 1 (C₁ * (1 + Real.log (|(u : ℝ)| + v + 2))); gcongr))
  have hlogp_le : Real.log p ≤ K * Real.sqrt D * (Real.log (D + 2)) ^ 2 :=
    (Real.log_le_iff_le_exp (by exact_mod_cast hp.pos)).mpr hboundK
  by_contra! hlt
  have hexp4 : Real.exp 4 < 100 := by
    have h1 : Real.exp 1 < 2.72 := Real.exp_one_lt_d9.trans (by norm_num)
    have h4 : Real.exp 4 = Real.exp 1 ^ 4 := by rw [← Real.exp_nat_mul]; norm_num
    rw [h4]; exact (pow_lt_pow_left₀ h1 (Real.exp_pos 1).le (by norm_num)).trans (by norm_num)
  have hlogp_ge4 : 4 ≤ Real.log p :=
    (Real.le_log_iff_exp_le (by exact_mod_cast hp.pos)).mpr (by linarith [show (100 : ℝ) ≤ p by exact_mod_cast hp100])
  have hllp_gt1 : 1 < Real.log (Real.log p) :=
    (Real.lt_log_iff_exp_lt (by linarith)).mpr
      (Real.exp_one_lt_d9.trans (by linarith : (2.7182818286 : ℝ) < Real.log p))
  have hllp_sq_pos : 0 < (Real.log (Real.log p)) ^ 2 := sq_pos_of_pos (by linarith)
  have hllp_sq_gt1 : 1 < (Real.log (Real.log p)) ^ 2 := one_lt_pow₀ hllp_gt1 two_ne_zero
  have hc_le : 1 / (9 * K) ≤ (1 / 9 : ℝ) := one_div_le_one_div_of_le (by norm_num) (by linarith)
  have hsqrtD_lt : Real.sqrt D < (1 / 9 : ℝ) * Real.log p := hlt.trans_le <|
    (div_le_self (by positivity) hllp_sq_gt1.le).trans (mul_le_mul_of_nonneg_right hc_le (by positivity))
  have hD_lt : (D : ℝ) < ((1 / 9 : ℝ) * Real.log p) ^ 2 := by
    simpa [Real.sq_sqrt (Nat.cast_nonneg D)] using sq_lt_sq' (by linarith [Real.sqrt_nonneg D]) hsqrtD_lt
  have hlogD_le : Real.log (D + 2) ≤ 2 * Real.log (Real.log p) :=
    (Real.log_le_log (by positivity) (by nlinarith : (D : ℝ) + 2 ≤ (Real.log p) ^ 2)).trans
      (by rw [Real.log_pow]; norm_num)
  have hlogD_sq : (Real.log (D + 2)) ^ 2 ≤ 4 * (Real.log (Real.log p)) ^ 2 := by
    have hlogD_nonneg : 0 ≤ Real.log (D + 2) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ D + 2))
    calc (Real.log (D + 2)) ^ 2 ≤ (2 * Real.log (Real.log p)) ^ 2 := by gcongr
      _ = 4 * (Real.log (Real.log p)) ^ 2 := by ring
  have hlt_final : K * Real.sqrt D * (Real.log (D + 2)) ^ 2 < (4 / 9 : ℝ) * Real.log p := calc
    K * Real.sqrt D * (Real.log (D + 2)) ^ 2
        ≤ K * Real.sqrt D * (4 * (Real.log (Real.log p)) ^ 2) := by gcongr
    _ < K * ((1 / (9 * K)) * Real.log p / (Real.log (Real.log p)) ^ 2) *
          (4 * (Real.log (Real.log p)) ^ 2) := by gcongr
    _ = (4 / 9 : ℝ) * Real.log p := by field_simp [hKpos.ne', hllp_sq_pos.ne']
  linarith

end ClassPolyBound

end Kummer.Schoof
