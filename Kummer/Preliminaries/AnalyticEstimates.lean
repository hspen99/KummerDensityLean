/-
Copyright (c) 2026 Kummer Formalisation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.NumberTheory.Primorial
public import Mathlib.NumberTheory.ArithmeticFunction.Misc
public import TauCeti.NumberTheory.Mertens

/-!
# Analytic Estimates for Finite-Field Generation and Section 8

This file establishes the elementary and analytic bounds used across Sections 6–8:
1. `prod_one_sub_inv_sq_ge_half`: `(1 / 2 : ℝ) < ∏ ℓ ∈ s, (1 - (ℓ : ℝ)⁻¹ ^ 2)` for any `Finset ℕ`
   of primes, proved purely elementarily by telescoping.
2. `mertens_prod_lower_bound` and `mertens_prod_lower_bound_primesBelow`: uniform `c₁ / log y`
   lower bounds on Euler products over primes `≤ y` (resp. `< y`) omitting any finite set `T`.
3. `divisor_count_sq_bound`: `τ(n)² ≤ C · n^(1/16)` for `n ≥ 1`.
4. `primorial_prod_le_four_pow`: `∏_{ℓ ≤ X} ℓ ≤ 4^X` for `X ≥ 0`.
5. `lemma_6_7_bounds`: bounds on `#{q ∈ P₂ : q ≥ X}` and `∑_{q ∈ P₂, q ≥ X} 1/q`.
6. Section 8 explicit bounds (`sum_odd_primes_add_one_div_cube_lt`, `lemma_8_9_kappa_bound`,
   `prop_8_10_count_pos`).
-/

@[expose] public section

open Finset

namespace Kummer

/-! ## 1. Elementary telescoping bound on `∏ (1 - ℓ⁻²)` -/

private theorem prod_Icc_two_one_sub_inv_sq (N : ℕ) (hN : 2 ≤ N) :
    ∏ n ∈ Finset.Icc 2 N, (1 - (n : ℝ)⁻¹ ^ 2) = ((N : ℝ) + 1) / (2 * (N : ℝ)) := by
  induction N, hN using Nat.le_induction with
  | base => simp [Finset.Icc_self]; norm_num
  | succ k hk ih =>
    rw [Finset.prod_Icc_succ_top (by omega), ih]
    push_cast
    field_simp [(by positivity : (k : ℝ) ≠ 0), (by positivity : ((k : ℝ) + 1) ≠ 0)]
    ring

/-- For any finite set `s` of primes, `∏ ℓ ∈ s, (1 - ℓ⁻²) > 1 / 2`. -/
theorem prod_one_sub_inv_sq_ge_half {s : Finset ℕ} (hs : ∀ ℓ ∈ s, ℓ.Prime) :
    (1 / 2 : ℝ) < ∏ ℓ ∈ s, (1 - (ℓ : ℝ)⁻¹ ^ 2) := by
  let N := max 2 (s.sup id)
  have hsub : s ⊆ Finset.Icc 2 N := fun ℓ hℓ ↦
    Finset.mem_Icc.mpr ⟨(hs ℓ hℓ).two_le, (Finset.le_sup (f := id) hℓ).trans (le_max_right _ _)⟩
  have hfactor : ∀ n ∈ Finset.Icc 2 N, 0 ≤ 1 - (n : ℝ)⁻¹ ^ 2 ∧ 1 - (n : ℝ)⁻¹ ^ 2 ≤ 1 := by
    intro n hn
    have hinv_le : (n : ℝ)⁻¹ ≤ 1 / 2 :=
      (one_div (2 : ℝ)).symm ▸ inv_anti₀ (by norm_num) (by exact_mod_cast (Finset.mem_Icc.mp hn).1)
    exact ⟨by nlinarith [show (0 : ℝ) ≤ (n : ℝ)⁻¹ by positivity], by linarith [sq_nonneg ((n : ℝ)⁻¹)]⟩
  have hle : ∏ n ∈ Finset.Icc 2 N, (1 - (n : ℝ)⁻¹ ^ 2) ≤ ∏ ℓ ∈ s, (1 - (ℓ : ℝ)⁻¹ ^ 2) :=
    Finset.prod_le_prod_of_subset_of_le_one₀ hsub
      (fun n hn ↦ (hfactor n hn).1) (fun n hn _ ↦ (hfactor n hn).2)
  have hgt : (1 / 2 : ℝ) < ((N : ℝ) + 1) / (2 * (N : ℝ)) := by
    have hN0 : (0 : ℝ) < N := by positivity
    rw [div_lt_div_iff₀ (by norm_num) (by positivity)]
    linarith
  exact hgt.trans_le (prod_Icc_two_one_sub_inv_sq N (le_max_left _ _) ▸ hle)

/-! ## 2. Mertens product lower bounds -/

/-- Universal `c₁ / log y` lower bound for partial Euler products over primes `≤ y` omitting `T`. -/
theorem mertens_prod_lower_bound :
    ∃ c₁ : ℝ, 0 < c₁ ∧ ∀ (T : Finset ℕ) (y : ℝ), 2 ≤ y →
      c₁ / Real.log y ≤ ∏ p ∈ (Nat.primesLE ⌊y⌋₊).filter (· ∉ T), (1 - (p : ℝ)⁻¹) :=
  TauCeti.exists_pos_div_log_le_prod_primesLE_filter_notMem_one_sub_inv

/-- Strict-`< y` variant of `mertens_prod_lower_bound` using `Nat.primesBelow ⌈y⌉₊`. -/
theorem mertens_prod_lower_bound_primesBelow :
    ∃ c₁ : ℝ, 0 < c₁ ∧ ∀ (T : Finset ℕ) (y : ℝ), 2 ≤ y →
      c₁ / Real.log y ≤ ∏ p ∈ (Nat.primesBelow ⌈y⌉₊).filter (· ∉ T), (1 - (p : ℝ)⁻¹) := by
  obtain ⟨c₁, hc₁, h⟩ := mertens_prod_lower_bound
  refine ⟨c₁, hc₁, fun T y hy ↦ (h T y hy).trans ?_⟩
  refine Finset.prod_le_prod_of_subset_of_le_one₀ ?_
    (fun p _ ↦ sub_nonneg.mpr (Nat.cast_inv_le_one p)) (fun p _ _ ↦ sub_le_self 1 (by positivity))
  intro p hp
  rw [Finset.mem_filter, Nat.mem_primesBelow, Nat.lt_ceil] at hp
  exact Finset.mem_filter.mpr ⟨Nat.mem_primesLE.mpr ⟨Nat.le_floor hp.1.1.le, hp.1.2⟩, hp.2⟩

/-! ## 3. Divisor-count squared bound -/

private lemma rpow_natCast_div_eq {a : ℝ} (ha : 0 ≤ a) {n d : ℕ} (hd : d ≠ 0) :
    (a ^ d) ^ ((n : ℝ) / d) = a ^ n := by
  rw [← Real.rpow_natCast a d, ← Real.rpow_mul ha,
    mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hd), Real.rpow_natCast]

private lemma rpow_neg_div_le {a b : ℝ} (ha : 0 < a) {n d : ℕ} (hd : d ≠ 0) (hle : a ^ d ≤ b) :
    b ^ (-(n : ℝ) / d) ≤ a⁻¹ ^ n := by
  have h1 : b ^ (-(n : ℝ) / d) ≤ (a ^ d) ^ (-(n : ℝ) / d) :=
    Real.rpow_le_rpow_of_nonpos (pow_pos ha d) hle
      (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (Nat.cast_nonneg n)) (Nat.cast_nonneg d))
  have h2 : (a ^ d) ^ (-(n : ℝ) / d) = a⁻¹ ^ n := by
    rw [← Real.rpow_natCast a d, ← Real.rpow_mul ha.le,
      show (d : ℝ) * (-(n : ℝ) / d) = -(n : ℝ) by field_simp [Nat.cast_ne_zero.mpr hd],
      Real.rpow_neg ha.le, Real.rpow_natCast, inv_pow]
  exact h1.trans_eq h2

private lemma nat_add_one_le_two_pow (k : ℕ) : k + 1 ≤ 2 ^ k := by
  induction k with
  | zero => norm_num
  | succ k ih => calc k + 1 + 1 ≤ 2 * (k + 1) := by omega
      _ ≤ 2 * 2 ^ k := Nat.mul_le_mul_left 2 ih
      _ = 2 ^ (k + 1) := by ring

private lemma divisor_prime_factor_bound {p e : ℕ} (hp : p.Prime) :
    (e + 1 : ℝ) ≤ (if p < 2 ^ 32 then (32 : ℝ) else 1) * (p : ℝ) ^ ((e : ℝ) / 32) := by
  have hp_ge2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  have hp0 : (0 : ℝ) ≤ p := by linarith
  have hle_rpow : ∀ {m : ℕ}, (2 : ℝ) ^ (32 * m) ≤ (p : ℝ) ^ e →
      (2 : ℝ) ^ m ≤ (p : ℝ) ^ ((e : ℝ) / 32) := fun {m} h ↦ by
    have h2 := Real.rpow_le_rpow (by positivity) h (by norm_num : (0 : ℝ) ≤ 1 / 32)
    rw [show (2 : ℝ) ^ (32 * m) = ((2 : ℝ) ^ m) ^ 32 by ring,
      ← Real.rpow_natCast ((2 : ℝ) ^ m) 32, ← Real.rpow_mul (by positivity),
      show ((32 : ℕ) : ℝ) * (1 / 32) = 1 by norm_num, Real.rpow_one,
      ← Real.rpow_natCast (p : ℝ) e, ← Real.rpow_mul hp0, mul_one_div] at h2
    exact h2
  by_cases hsmall : p < 2 ^ 32
  · simp only [hsmall, ite_true]
    set q := e / 32
    have hpow_q_real : (e + 1 : ℝ) ≤ 32 * (2 : ℝ) ^ q := by
      exact_mod_cast (by omega : e + 1 ≤ 32 * (q + 1)).trans
        (Nat.mul_le_mul_left 32 (nat_add_one_le_two_pow q))
    have h2q := hle_rpow ((pow_le_pow_right₀ (by norm_num) (Nat.mul_div_le e 32)).trans
      (pow_le_pow_left₀ (by norm_num) hp_ge2 e))
    exact hpow_q_real.trans (mul_le_mul_of_nonneg_left h2q (by norm_num))
  · simp only [hsmall, ite_false, one_mul]
    have hp_ge : (2 : ℝ) ^ 32 ≤ p := by exact_mod_cast le_of_not_gt hsmall
    have he_real : (e + 1 : ℝ) ≤ (2 : ℝ) ^ e := by exact_mod_cast nat_add_one_le_two_pow e
    exact he_real.trans (hle_rpow (by rw [pow_mul]; exact pow_le_pow_left₀ (by positivity) hp_ge e))

private lemma real_finset_prod_rpow {α : Type*} (s : Finset α) (f : α → ℝ)
    (hf : ∀ a ∈ s, 0 ≤ f a) (r : ℝ) :
    (∏ a ∈ s, f a ^ r) = (∏ a ∈ s, f a) ^ r := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s has ih =>
    rw [Finset.prod_insert has, Finset.prod_insert has,
      ih fun b hb ↦ hf b (Finset.mem_insert_of_mem hb),
      Real.mul_rpow (hf a (Finset.mem_insert_self a s))
        (Finset.prod_nonneg fun b hb ↦ hf b (Finset.mem_insert_of_mem hb))]

/-- For every `n ≥ 1`, `τ(n)² ≤ C · n^(1/16)` for an absolute constant `C > 0`. -/
theorem divisor_count_sq_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 1 ≤ n →
      (n.divisors.card : ℝ) ^ 2 ≤ C * (n : ℝ) ^ ((1 : ℝ) / 16) := by
  refine ⟨((32 : ℝ) ^ (2 ^ 32)) ^ 2, by positivity, fun n hn ↦ ?_⟩
  have hn0 : n ≠ 0 := by omega
  have htau : (n.divisors.card : ℝ) =
      ∏ p ∈ n.primeFactors, ((n.factorization p : ℝ) + 1) := by
    rw [Nat.card_divisors hn0]; push_cast; rfl
  have hprod_le : (n.divisors.card : ℝ) ≤ (32 : ℝ) ^ (2 ^ 32) * (n : ℝ) ^ ((1 : ℝ) / 32) := by
    rw [htau]
    calc ∏ p ∈ n.primeFactors, ((n.factorization p : ℝ) + 1)
        ≤ ∏ p ∈ n.primeFactors,
            ((if p < 2 ^ 32 then (32 : ℝ) else 1) * (p : ℝ) ^ ((n.factorization p : ℝ) / 32)) :=
          Finset.prod_le_prod₀ (fun _ _ ↦ by positivity) fun p hp ↦
            divisor_prime_factor_bound (Nat.prime_of_mem_primeFactors hp)
      _ = (∏ p ∈ n.primeFactors, (if p < 2 ^ 32 then (32 : ℝ) else 1)) *
            (∏ p ∈ n.primeFactors, (p : ℝ) ^ ((n.factorization p : ℝ) / 32)) :=
          Finset.prod_mul_distrib
      _ ≤ (32 : ℝ) ^ (2 ^ 32) * (n : ℝ) ^ ((1 : ℝ) / 32) := by
          refine mul_le_mul ?_ ?_ (by positivity) (by positivity)
          · have hbig : ∏ p ∈ n.primeFactors.filter (fun p ↦ ¬ p < 2 ^ 32),
                (if p < 2 ^ 32 then (32 : ℝ) else 1) = 1 :=
              Finset.prod_eq_one fun p hp ↦ by
                split_ifs with hlt
                · exact absurd hlt (Finset.mem_filter.mp hp).2
                · rfl
            rw [← Finset.prod_filter_mul_prod_filter_not n.primeFactors (· < 2 ^ 32), hbig, mul_one]
            calc ∏ p ∈ n.primeFactors.filter (· < 2 ^ 32), (if p < 2 ^ 32 then (32 : ℝ) else 1)
                = (32 : ℝ) ^ (n.primeFactors.filter (· < 2 ^ 32)).card := by
                  rw [Finset.prod_congr rfl (fun p hp ↦ by
                    split_ifs with hlt
                    · rfl
                    · exact absurd (Finset.mem_filter.mp hp).2 hlt), Finset.prod_const]
              _ ≤ (32 : ℝ) ^ (2 ^ 32) := pow_le_pow_right₀ (by norm_num) <| by
                  simpa using Finset.card_le_card (fun p hp ↦
                    Finset.mem_range.mpr (Finset.mem_filter.mp hp).2 :
                    n.primeFactors.filter (· < 2 ^ 32) ⊆ Finset.range (2 ^ 32))
          · have hnat : (∏ p ∈ n.primeFactors, (p : ℝ) ^ n.factorization p) = (n : ℝ) := by
              exact_mod_cast (by simpa [Finsupp.prod, Nat.support_factorization] using
                Nat.prod_factorization_pow_eq_self hn0 :
                (∏ p ∈ n.primeFactors, p ^ n.factorization p) = n)
            have hcongr : ∏ p ∈ n.primeFactors, (p : ℝ) ^ ((n.factorization p : ℝ) / 32) =
                ∏ p ∈ n.primeFactors, ((p : ℝ) ^ n.factorization p) ^ ((1 : ℝ) / 32) :=
              Finset.prod_congr rfl fun p _ ↦ by
                rw [← Real.rpow_natCast (p : ℝ) (n.factorization p),
                  ← Real.rpow_mul (Nat.cast_nonneg p)]
                ring_nf
            rw [hcongr, real_finset_prod_rpow _ _ (fun _ _ ↦ by positivity), hnat]
  calc (n.divisors.card : ℝ) ^ 2
      ≤ ((32 : ℝ) ^ (2 ^ 32) * (n : ℝ) ^ ((1 : ℝ) / 32)) ^ 2 :=
        pow_le_pow_left₀ (Nat.cast_nonneg _) hprod_le 2
    _ = ((32 : ℝ) ^ (2 ^ 32)) ^ 2 * (n : ℝ) ^ ((1 : ℝ) / 16) := by
        rw [mul_pow, ← Real.rpow_mul_natCast (Nat.cast_nonneg n)]; norm_num

/-! ## 4. Primorial bound -/

/-- For every `X ≥ 0`, `∏ ℓ ∈ Nat.primesLE ⌊X⌋₊, (ℓ : ℝ) ≤ 4 ^ X`. -/
theorem primorial_prod_le_four_pow (X : ℝ) (hX : 0 ≤ X) :
    ∏ ℓ ∈ Nat.primesLE ⌊X⌋₊, (ℓ : ℝ) ≤ (4 : ℝ) ^ X := by
  have hprim : (∏ ℓ ∈ Nat.primesLE ⌊X⌋₊, (ℓ : ℝ)) = (primorial ⌊X⌋₊ : ℝ) := by
    rw [primorial_eq_prod_primesLE, Nat.cast_prod]
  have hle : (primorial ⌊X⌋₊ : ℝ) ≤ (4 : ℝ) ^ (⌊X⌋₊ : ℝ) := by
    simpa [Real.rpow_natCast] using (by exact_mod_cast primorial_le_four_pow ⌊X⌋₊ :
      (primorial ⌊X⌋₊ : ℝ) ≤ ((4 ^ ⌊X⌋₊ : ℕ) : ℝ))
  exact hprim ▸ hle.trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) (Nat.floor_le hX))

/-! ## 5. Lemma 6.7 bounds -/

open scoped Classical in
/-- Lemma 6.7: bounds on the count and reciprocal sum of primes `q ∈ P₂` with `q ≥ X`. -/
theorem lemma_6_7_bounds {p : ℕ} {P₂ : Finset ℕ} (hP₂ : ∀ q ∈ P₂, q.Prime)
    (hprod : ∏ q ∈ P₂, (q : ℝ) ≤ Real.sqrt p + 1) {X : ℝ} (hX : 3 ≤ X) :
    ((P₂.filter (fun q : ℕ ↦ X ≤ (q : ℝ))).card : ℝ) ≤
        Real.log (Real.sqrt p + 1) / Real.log X ∧
      ∑ q ∈ P₂.filter (fun q : ℕ ↦ X ≤ (q : ℝ)), (q : ℝ)⁻¹ ≤
        Real.log (Real.sqrt p + 1) / (X * Real.log X) := by
  let S := P₂.filter (fun q : ℕ ↦ X ≤ (q : ℝ))
  have hX0 : 0 < X := by linarith
  have hlogX : 0 < Real.log X := Real.log_pos (by linarith)
  have hprodS_le : ∏ q ∈ S, (q : ℝ) ≤ ∏ q ∈ P₂, (q : ℝ) :=
    Finset.prod_le_prod_of_subset_of_one_le₀ (Finset.filter_subset _ _)
      (fun q hq ↦ hX0.le.trans (Finset.mem_filter.mp hq).2)
      fun q hq _ ↦ by exact_mod_cast (hP₂ q hq).one_lt.le
  have hpow_le : X ^ S.card ≤ Real.sqrt p + 1 := calc
    X ^ S.card = ∏ _q ∈ S, X := (Finset.prod_const X).symm
    _ ≤ ∏ q ∈ S, (q : ℝ) := by
        gcongr with q hq
        exact (Finset.mem_filter.mp hq).2
    _ ≤ Real.sqrt p + 1 := hprodS_le.trans hprod
  have hcard : (S.card : ℝ) ≤ Real.log (Real.sqrt p + 1) / Real.log X := by
    rw [le_div_iff₀ hlogX, ← Real.log_pow]
    exact Real.log_le_log (pow_pos hX0 S.card) hpow_le
  refine ⟨hcard, ?_⟩
  calc ∑ q ∈ S, (q : ℝ)⁻¹
      ≤ ∑ _q ∈ S, X⁻¹ := Finset.sum_le_sum fun q hq ↦ inv_anti₀ hX0 (Finset.mem_filter.mp hq).2
    _ = (S.card : ℝ) * X⁻¹ := by simp [nsmul_eq_mul]
    _ ≤ (Real.log (Real.sqrt p + 1) / Real.log X) * X⁻¹ :=
        mul_le_mul_of_nonneg_right hcard (inv_nonneg.mpr hX0.le)
    _ = Real.log (Real.sqrt p + 1) / (X * Real.log X) := by ring

/-! ## 6. Section 8 explicit bounds -/

private theorem small_odd_primes_mem_finset {q : ℕ} (hq : q.Prime) (hq2 : 2 < q) (hq67 : q ≤ 67) :
    q ∈ ({3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67} : Finset ℕ) :=
  (by decide : (Finset.Icc 3 67).filter Nat.Prime =
      {3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67}) ▸
    Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hq2, hq67⟩, hq⟩

private theorem sum_Ico_inv_sub_inv_lt (a b : ℕ) (ha : 0 < a) (hab : a ≤ b) :
    ∑ m ∈ Finset.Ico a b, ((m : ℝ)⁻¹ - ((m + 1 : ℕ) : ℝ)⁻¹) < (a : ℝ)⁻¹ := by
  have htel : ∀ n : ℕ, ∑ m ∈ Finset.range n, ((m : ℝ)⁻¹ - ((m + 1 : ℕ) : ℝ)⁻¹) =
      (0 : ℝ)⁻¹ - (n : ℝ)⁻¹ := fun n ↦ by simpa using Finset.sum_range_sub' (fun k : ℕ ↦ (k : ℝ)⁻¹) n
  rw [Finset.sum_Ico_eq_sub _ hab, htel b, htel a]
  have hb0 : (0 : ℝ) < b := by exact_mod_cast ha.trans_le hab
  linarith [inv_pos.mpr hb0]

/-- Sum of `(q + 1) / q³` over any finite set of odd primes is `< 13 / 50`. -/
theorem sum_odd_primes_add_one_div_cube_lt {s : Finset ℕ} (hs : ∀ q ∈ s, q.Prime ∧ 2 < q) :
    ∑ q ∈ s, ((q : ℝ) + 1) / (q : ℝ) ^ 3 < 13 / 50 := by
  let S0 : Finset ℕ := {3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67}
  let sSmall := s.filter (· ≤ 67)
  let sLarge := s.filter (67 < ·)
  have hsplit : ∑ q ∈ s, ((q : ℝ) + 1) / (q : ℝ) ^ 3 =
      (∑ q ∈ sSmall, ((q : ℝ) + 1) / (q : ℝ) ^ 3) +
        (∑ q ∈ sLarge, ((q : ℝ) + 1) / (q : ℝ) ^ 3) := by
    rw [← Finset.sum_filter_add_sum_filter_not s (· ≤ 67)]
    simp [sSmall, sLarge, not_le]
  have hSmall_le : ∑ q ∈ sSmall, ((q : ℝ) + 1) / (q : ℝ) ^ 3 ≤ 1 / 4 := by
    have hSmall_sub : sSmall ⊆ S0 := fun q hq ↦
      have ⟨hqs, hle⟩ := Finset.mem_filter.mp hq
      small_odd_primes_mem_finset (hs q hqs).1 (hs q hqs).2 hle
    have hS0 : ∑ q ∈ S0, ((q : ℝ) + 1) / (q : ℝ) ^ 3 ≤ 1 / 4 := by
      simpa [Rat.cast_sum] using (by exact_mod_cast (by norm_num [S0] :
        ∑ q ∈ S0, (((q : ℚ) + 1) / (q : ℚ) ^ 3) ≤ 1 / 4) :
        ((∑ q ∈ S0, (((q : ℚ) + 1) / (q : ℚ) ^ 3) : ℚ) : ℝ) ≤ ((1 / 4 : ℚ) : ℝ))
    exact (Finset.sum_le_sum_of_subset_of_nonneg hSmall_sub fun _ _ _ ↦ by positivity).trans hS0
  let N := max 34 (sLarge.sup (· / 2) + 1)
  have hinj : ∀ a ∈ sLarge, ∀ b ∈ sLarge, a / 2 = b / 2 → a = b := fun a ha b hb _ ↦ by
    have ⟨haP, ha2⟩ := hs a (Finset.mem_filter.mp ha).1
    have ⟨hbP, hb2⟩ := hs b (Finset.mem_filter.mp hb).1
    rcases haP.eq_two_or_odd with rfl | _ <;> rcases hbP.eq_two_or_odd with rfl | _ <;> omega
  have hLarge_le : ∑ q ∈ sLarge, ((q : ℝ) + 1) / (q : ℝ) ^ 3 ≤
      ∑ m ∈ Finset.Ico 34 N, ((m : ℝ)⁻¹ - ((m + 1 : ℕ) : ℝ)⁻¹) * (70 / 276 : ℝ) := by
    calc ∑ q ∈ sLarge, ((q : ℝ) + 1) / (q : ℝ) ^ 3
        ≤ ∑ q ∈ sLarge, (((q / 2 : ℕ) : ℝ)⁻¹ - (((q / 2 + 1 : ℕ) : ℝ))⁻¹) * (70 / 276 : ℝ) := by
          refine Finset.sum_le_sum fun q hq ↦ ?_
          have hqgt : 67 < q := (Finset.mem_filter.mp hq).2
          have ⟨hqP, _⟩ := hs q (Finset.mem_filter.mp hq).1
          have hq_odd : q % 2 = 1 := hqP.eq_two_or_odd.resolve_left (by omega)
          set m := q / 2
          have hqeq : (q : ℝ) = 2 * (m : ℝ) + 1 := by exact_mod_cast (by omega : q = 2 * m + 1)
          have hqpos : (0 : ℝ) < q := by positivity
          have hmpos : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
          have h1 : ((q : ℝ) + 1) / q ≤ 70 / 69 := by
            rw [add_div, div_self hqpos.ne', one_div]
            linarith [inv_anti₀ (by norm_num) (by exact_mod_cast (by omega : 69 ≤ q) : (69 : ℝ) ≤ q),
              show (70 / 69 : ℝ) = 1 + (69 : ℝ)⁻¹ by norm_num]
          have hterm : ((q : ℝ) + 1) / (q : ℝ) ^ 3 ≤ (70 / 69 : ℝ) * (q : ℝ)⁻¹ ^ 2 :=
            (by field_simp [hqpos.ne'] : ((q : ℝ) + 1) / (q : ℝ) ^ 3 =
              (((q : ℝ) + 1) / q) * (q : ℝ)⁻¹ ^ 2) ▸ mul_le_mul_of_nonneg_right h1 (by positivity)
          have hsq : (q : ℝ)⁻¹ ^ 2 ≤ (1 / 4 : ℝ) * ((m : ℝ)⁻¹ - ((m + 1 : ℕ) : ℝ)⁻¹) := by
            have hinv := inv_anti₀ (by positivity : (0 : ℝ) < 4 * m * (m + 1))
              (by nlinarith : 4 * (m : ℝ) * ((m : ℝ) + 1) ≤ (2 * (m : ℝ) + 1) ^ 2)
            rw [hqeq, inv_pow]
            refine hinv.trans_eq (by push_cast; field_simp [hmpos.ne']; ring)
          calc ((q : ℝ) + 1) / (q : ℝ) ^ 3 ≤ (70 / 69 : ℝ) * (q : ℝ)⁻¹ ^ 2 := hterm
            _ ≤ (70 / 69 : ℝ) * ((1 / 4 : ℝ) * ((m : ℝ)⁻¹ - ((m + 1 : ℕ) : ℝ)⁻¹)) :=
                mul_le_mul_of_nonneg_left hsq (by norm_num)
            _ = ((m : ℝ)⁻¹ - ((m + 1 : ℕ) : ℝ)⁻¹) * (70 / 276 : ℝ) := by ring
      _ ≤ ∑ m ∈ Finset.Ico 34 N, ((m : ℝ)⁻¹ - ((m + 1 : ℕ) : ℝ)⁻¹) * (70 / 276 : ℝ) := by
          rw [← Finset.sum_image (f := fun m : ℕ ↦ ((m : ℝ)⁻¹ - ((m + 1 : ℕ) : ℝ)⁻¹) * (70 / 276 : ℝ))
            hinj]
          refine Finset.sum_le_sum_of_subset_of_nonneg (fun m hm ↦ ?_) fun m hm _ ↦ ?_
          · rcases Finset.mem_image.mp hm with ⟨q, hq, rfl⟩
            have := (Finset.mem_filter.mp hq).2
            have := Finset.le_sup (f := (· / 2)) hq
            exact Finset.mem_Ico.mpr ⟨by omega, lt_of_le_of_lt this
              (lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_right _ _))⟩
          · have hm0 : (0 : ℝ) < m :=
              by exact_mod_cast Nat.lt_of_lt_of_le (by decide : 0 < 34) (Finset.mem_Ico.mp hm).1
            exact mul_nonneg (sub_nonneg.mpr (inv_anti₀ hm0 (by exact_mod_cast Nat.le_succ m)))
              (by norm_num)
  have hTail_lt : ∑ m ∈ Finset.Ico 34 N, ((m : ℝ)⁻¹ - ((m + 1 : ℕ) : ℝ)⁻¹) * (70 / 276 : ℝ) <
      (34 : ℝ)⁻¹ * (70 / 276 : ℝ) := by
    rw [← Finset.sum_mul]
    exact mul_lt_mul_of_pos_right
      (sum_Ico_inv_sub_inv_lt 34 N (by norm_num) (le_max_left _ _)) (by norm_num)
  linarith [hsplit, hSmall_le, hLarge_le, hTail_lt,
    (by norm_num : (1 / 4 : ℝ) + (34 : ℝ)⁻¹ * (70 / 276 : ℝ) < 13 / 50)]

private theorem kappa_poly_ineq {c : ℝ} (hc2 : 2 ≤ c) (hc4 : c ≤ 4) :
    c ^ 5 < 64 * (c - 1) ^ 3 := by
  have hstep : ∀ (a b : ℝ), 2 ≤ a → a ≤ c → c ≤ b → b ^ 5 < 64 * (a - 1) ^ 3 →
      c ^ 5 < 64 * (c - 1) ^ 3 := fun a b ha hac hcb hnum ↦
    (pow_le_pow_left₀ (by linarith) hcb 5).trans_lt (hnum.trans_le (by gcongr; linarith))
  by_cases h1 : c ≤ 9 / 4
  · exact hstep 2 (9 / 4) (by norm_num) hc2 h1 (by norm_num)
  · by_cases h2 : c ≤ 13 / 5
    · exact hstep (9 / 4) (13 / 5) (by norm_num) (by linarith) h2 (by norm_num)
    · by_cases h3 : c ≤ 3
      · exact hstep (13 / 5) 3 (by norm_num) (by linarith) h3 (by norm_num)
      · by_cases h4 : c ≤ 17 / 5
        · exact hstep 3 (17 / 5) (by norm_num) (by linarith) h4 (by norm_num)
        · by_cases h5 : c ≤ 19 / 5
          · exact hstep (17 / 5) (19 / 5) (by norm_num) (by linarith) h5 (by norm_num)
          · exact hstep (19 / 5) 4 (by norm_num) (by linarith) hc4 (by norm_num)

/-- Lemma 8.9 (explicit bound on `κ_q`): for every odd prime `q`, there exists `m ≥ 2` with
`q < m³` and `m³(m² - 1) / (q(m³ - q)) < 4 q^(-1/3)`. -/
theorem lemma_8_9_kappa_bound {q : ℕ} (hq : q.Prime) (hq2 : 2 < q) :
    ∃ m : ℕ, 2 ≤ m ∧ q < m ^ 3 ∧
      ((m : ℝ) ^ 3 * ((m : ℝ) ^ 2 - 1)) / ((q : ℝ) * ((m : ℝ) ^ 3 - q)) <
        4 * (q : ℝ) ^ (-(1 : ℝ) / 3) := by
  have hqpos : (0 : ℝ) < q := by positivity
  have hpow_iff : ∀ {m : ℕ}, 2 ≤ m → q < m ^ 3 →
      (((m : ℝ) ^ 3 * ((m : ℝ) ^ 2 - 1)) / ((q : ℝ) * ((m : ℝ) ^ 3 - q))) ^ 3 < 64 / (q : ℝ) →
      ((m : ℝ) ^ 3 * ((m : ℝ) ^ 2 - 1)) / ((q : ℝ) * ((m : ℝ) ^ 3 - q)) <
        4 * (q : ℝ) ^ (-(1 : ℝ) / 3) := fun {m} hm hqm hcubed ↦ by
    have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast le_trans (by decide : 1 ≤ 2) hm
    have hdenom : 0 < (q : ℝ) * ((m : ℝ) ^ 3 - q) := by
      have : (q : ℝ) < (m : ℝ) ^ 3 := by exact_mod_cast hqm
      positivity
    have hLHS : 0 ≤ ((m : ℝ) ^ 3 * ((m : ℝ) ^ 2 - 1)) / ((q : ℝ) * ((m : ℝ) ^ 3 - q)) :=
      div_nonneg (mul_nonneg (by positivity) (by nlinarith)) hdenom.le
    have hRHS : (4 * (q : ℝ) ^ (-(1 : ℝ) / 3)) ^ 3 = 64 / (q : ℝ) := by
      rw [mul_pow, ← Real.rpow_mul_natCast hqpos.le]
      norm_num [Real.rpow_neg_one, div_eq_mul_inv]
    exact (pow_lt_pow_iff_left₀ hLHS (by positivity) (by norm_num : 3 ≠ 0)).mp (hRHS ▸ hcubed)
  by_cases hq27 : q < 27
  · have hqmem : q ∈ ({3, 5, 7, 11, 13, 17, 19, 23} : Finset ℕ) :=
      (by decide : (Finset.Icc 3 26).filter Nat.Prime = {3, 5, 7, 11, 13, 17, 19, 23}) ▸
        Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hq2, by omega⟩, hq⟩
    rcases (by simpa using hqmem :
        q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 11 ∨ q = 13 ∨ q = 17 ∨ q = 19 ∨ q = 23) with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨2, by decide, by norm_num, hpow_iff (by decide) (by norm_num) (by norm_num)⟩
    · exact ⟨2, by decide, by norm_num, hpow_iff (by decide) (by norm_num) (by norm_num)⟩
    · exact ⟨3, by decide, by norm_num, hpow_iff (by decide) (by norm_num) (by norm_num)⟩
    · exact ⟨3, by decide, by norm_num, hpow_iff (by decide) (by norm_num) (by norm_num)⟩
    · exact ⟨3, by decide, by norm_num, hpow_iff (by decide) (by norm_num) (by norm_num)⟩
    · exact ⟨3, by decide, by norm_num, hpow_iff (by decide) (by norm_num) (by norm_num)⟩
    · exact ⟨3, by decide, by norm_num, hpow_iff (by decide) (by norm_num) (by norm_num)⟩
    · exact ⟨4, by decide, by norm_num, hpow_iff (by decide) (by norm_num) (by norm_num)⟩
  · push Not at hq27
    have hq_real27 : (27 : ℝ) ≤ q := by exact_mod_cast hq27
    let m := Nat.ceil ((2 * (q : ℝ)) ^ ((1 : ℝ) / 3))
    have h2qpos : (0 : ℝ) ≤ 2 * (q : ℝ) := by positivity
    have h3lt : ((3 : ℕ) : ℝ) < (2 * (q : ℝ)) ^ ((1 : ℝ) / 3) := by
      rw [← Real.rpow_lt_rpow_iff (by norm_num) (Real.rpow_nonneg h2qpos _) (by norm_num : (0 : ℝ) < 3),
        ← Real.rpow_mul h2qpos]
      norm_num
      linarith
    have hm_ge4 : 4 ≤ m := by have := Nat.lt_ceil.mpr h3lt; omega
    have hm2 : 2 ≤ m := by omega
    have h2qm : 2 * q ≤ m ^ 3 := by
      have hpow := pow_le_pow_left₀ (Real.rpow_nonneg h2qpos ((1 : ℝ) / 3))
        (Nat.le_ceil ((2 * (q : ℝ)) ^ ((1 : ℝ) / 3))) 3
      rw [← Real.rpow_mul_natCast h2qpos] at hpow
      norm_num at hpow
      change (2 * (q : ℝ)) ≤ (m : ℝ) ^ 3 at hpow
      exact_mod_cast hpow
    have hqm : q < m ^ 3 := by omega
    have hm1_cubed : ((m : ℝ) - 1) ^ 3 < 2 * (q : ℝ) := by
      have hm1_lt : (m : ℝ) - 1 < (2 * (q : ℝ)) ^ ((1 : ℝ) / 3) := by
        linarith [Nat.ceil_lt_add_one (Real.rpow_nonneg h2qpos ((1 : ℝ) / 3))]
      have hm1_nonneg : 0 ≤ (m : ℝ) - 1 := by
        have : (4 : ℝ) ≤ m := by exact_mod_cast hm_ge4
        linarith
      have hpow := pow_lt_pow_left₀ hm1_lt hm1_nonneg (by norm_num : 3 ≠ 0)
      rw [← Real.rpow_mul_natCast h2qpos] at hpow
      norm_num at hpow
      exact hpow
    let c : ℝ := (m : ℝ) ^ 3 / q
    have hc2 : 2 ≤ c := (le_div_iff₀ hqpos).mpr (by exact_mod_cast h2qm)
    have hc4 : c ≤ 4 := by
      rw [div_le_iff₀ hqpos]
      by_cases hm4 : m = 4
      · rw [hm4]; norm_num; linarith
      · have hm_real5 : (5 : ℝ) ≤ m := by exact_mod_cast (by omega : 5 ≤ m)
        have : (m : ℝ) ≤ (5 / 4 : ℝ) * ((m : ℝ) - 1) := by linarith
        have h1 : (m : ℝ) ^ 3 ≤ (125 / 64 : ℝ) * ((m : ℝ) - 1) ^ 3 :=
          (pow_le_pow_left₀ (by positivity) this 3).trans_eq (by ring)
        nlinarith
    have hpoly := kappa_poly_ineq hc2 hc4
    have hcubed :
        (((m : ℝ) ^ 3 * ((m : ℝ) ^ 2 - 1)) / ((q : ℝ) * ((m : ℝ) ^ 3 - q))) ^ 3 < 64 / (q : ℝ) := by
      have hmpos : (0 : ℝ) < m := by positivity
      have hdenom_pos : 0 < (q : ℝ) * ((m : ℝ) ^ 3 - q) := by
        have : (q : ℝ) < (m : ℝ) ^ 3 := by exact_mod_cast hqm
        positivity
      have hle_m5 : ((m : ℝ) ^ 3 * ((m : ℝ) ^ 2 - 1)) / ((q : ℝ) * ((m : ℝ) ^ 3 - q)) <
          (m : ℝ) ^ 5 / ((q : ℝ) * ((m : ℝ) ^ 3 - q)) :=
        div_lt_div_of_pos_right (by linarith [pow_pos hmpos 3]) hdenom_pos
      have hnonneg : 0 ≤ ((m : ℝ) ^ 3 * ((m : ℝ) ^ 2 - 1)) / ((q : ℝ) * ((m : ℝ) ^ 3 - q)) :=
        div_nonneg (mul_nonneg (by positivity)
          (by nlinarith [(by exact_mod_cast (by omega : 1 ≤ m) : (1 : ℝ) ≤ m)])) hdenom_pos.le
      have hpow_lt := pow_lt_pow_left₀ hle_m5 hnonneg (by norm_num : 3 ≠ 0)
      have hm15 : ((m : ℝ) ^ 5 / ((q : ℝ) * ((m : ℝ) ^ 3 - q))) ^ 3 =
          c ^ 5 / ((q : ℝ) * (c - 1) ^ 3) := by
        have hc_sub : (m : ℝ) ^ 3 - q = q * (c - 1) := by dsimp [c]; field_simp [hqpos.ne']
        have hce : (m : ℝ) ^ 3 = c * q := by dsimp [c]; field_simp [hqpos.ne']
        rw [hc_sub, div_pow, show ((m : ℝ) ^ 5) ^ 3 = ((m : ℝ) ^ 3) ^ 5 by ring, hce]
        field_simp [hqpos.ne']
      have hc_lt : c ^ 5 / ((q : ℝ) * (c - 1) ^ 3) < 64 / (q : ℝ) := by
        rw [div_lt_div_iff₀ (mul_pos hqpos (pow_pos (by linarith) 3)) hqpos]
        nlinarith [hpoly, hqpos]
      exact hpow_lt.trans_le (hm15 ▸ hc_lt.le)
    exact ⟨m, hm2, hqm, hpow_iff hm2 hqm hcubed⟩

/-! ### Helper for Proposition 8.10: elementary bound `(∑ q ∈ P', q)² ≤ ∏ q ∈ P2odd, q` -/

private theorem sq_sum_erase_max_le_prod {P : Finset ℕ} (hP : ∀ q ∈ P, 3 ≤ q) (hne : P.Nonempty) :
    (∑ q ∈ P.erase (P.max' hne), q) ^ 2 ≤ ∏ q ∈ P, q := by
  let qstar := P.max' hne
  let P' := P.erase qstar
  change (∑ q ∈ P', q) ^ 2 ≤ ∏ q ∈ P, q
  have hprod_eq : ∏ q ∈ P, q = (∏ q ∈ P', q) * qstar := by
    rw [← Finset.mul_prod_erase P (fun q ↦ q) (Finset.max'_mem P hne), mul_comm]
  have hP'_lt : ∀ q ∈ P', q < qstar := fun q hq ↦
    lt_of_le_of_ne (Finset.le_max' P q (Finset.erase_subset _ _ hq)) (Finset.ne_of_mem_erase hq)
  have hP'_ge3 : ∀ q ∈ P', 3 ≤ q := fun q hq ↦ hP q (Finset.erase_subset _ _ hq)
  rcases Nat.lt_trichotomy P'.card 2 with hcard | hcard | hcard
  · interval_cases hcard0 : P'.card
    · simp [Finset.card_eq_zero.mp hcard0]
    · obtain ⟨a, ha⟩ := Finset.card_eq_one.mp hcard0
      have ha_lt := hP'_lt a (ha ▸ Finset.mem_singleton_self a)
      rw [ha, Finset.sum_singleton, hprod_eq, ha, Finset.prod_singleton, sq]
      exact Nat.mul_le_mul_left a ha_lt.le
  · obtain ⟨a, b, hab, hP'eq⟩ := Finset.card_eq_two.mp hcard
    have ha_ge3 := hP'_ge3 a (hP'eq ▸ Finset.mem_insert_self a {b})
    have hb_ge3 := hP'_ge3 b (hP'eq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self b))
    have ha_lt := hP'_lt a (hP'eq ▸ Finset.mem_insert_self a {b})
    have hb_lt := hP'_lt b (hP'eq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self b))
    rw [hP'eq, Finset.sum_pair hab, hprod_eq, hP'eq, Finset.prod_pair hab]
    have hpair : ∀ {x y : ℕ}, 3 ≤ x → x < y → y < qstar → (x + y) ^ 2 ≤ x * y * qstar := by
      intro x y hx hxy hyq
      rcases (by omega : x = 3 ∨ 4 ≤ x) with rfl | hx4
      · have h1 : 3 * y * (y + 1) ≤ 3 * y * qstar := Nat.mul_le_mul_left _ hyq
        nlinarith
      · have h1 : 4 * y * (y + 1) ≤ x * y * qstar := Nat.mul_le_mul (Nat.mul_le_mul_right y hx4) hyq
        nlinarith
    rcases lt_or_gt_of_ne hab with hlt | hlt
    · exact hpair ha_ge3 hlt hb_lt
    · simpa [add_comm, mul_comm] using hpair hb_ge3 hlt ha_lt
  · have hP'ne : P'.Nonempty := Finset.card_pos.mp (by omega)
    let m' := P'.max' hP'ne
    have hm'mem : m' ∈ P' := Finset.max'_mem P' hP'ne
    have hsum_le : ∑ q ∈ P', q ≤ P'.card * m' := calc
      ∑ q ∈ P', q ≤ ∑ _q ∈ P', m' := Finset.sum_le_sum fun q hq ↦ Finset.le_max' P' q hq
      _ = P'.card * m' := by rw [Finset.sum_const, smul_eq_mul]
    have hpow_ge : ∀ r : ℕ, 3 ≤ r → r ^ 2 ≤ 3 ^ (r - 1) := fun r hr ↦ by
      induction r, hr using Nat.le_induction with
      | base => norm_num
      | succ k hk ih =>
        rw [Nat.add_sub_cancel, show 3 ^ k = 3 * 3 ^ (k - 1) by
          conv_lhs => rw [show k = (k - 1) + 1 by omega, pow_succ']]
        nlinarith [ih]
    have hprod'_ge : P'.card ^ 2 * m' ≤ ∏ q ∈ P', q := by
      have herase_prod : 3 ^ (P'.card - 1) ≤ ∏ q ∈ P'.erase m', q :=
        (by rw [Finset.prod_const, Finset.card_erase_of_mem hm'mem] :
            3 ^ (P'.card - 1) = ∏ _q ∈ P'.erase m', 3).trans_le
          (Finset.prod_le_prod fun q hq ↦ hP'_ge3 q (Finset.erase_subset _ _ hq))
      rw [← Finset.mul_prod_erase P' (fun q ↦ q) hm'mem, mul_comm m']
      exact Nat.mul_le_mul_right m' ((hpow_ge P'.card (by omega)).trans herase_prod)
    calc (∑ q ∈ P', q) ^ 2 ≤ (P'.card * m') ^ 2 := Nat.pow_le_pow_left hsum_le 2
      _ = P'.card ^ 2 * m' * m' := by ring
      _ ≤ (∏ q ∈ P', q) * m' := Nat.mul_le_mul_right m' hprod'_ge
      _ ≤ (∏ q ∈ P', q) * qstar := Nat.mul_le_mul_left _ (hP'_lt m' hm'mem).le
      _ = ∏ q ∈ P, q := hprod_eq.symm

/-- Strong form of Proposition 8.10 (with `(81 / 20) * k * √p`, matching eq. (11) of the paper). -/
theorem prop_8_10_count_pos_strong {p : ℕ} (hp10 : 10 ^ 10 ≤ p)
    {Gcard : ℕ} (hGpos : 0 < Gcard) (hGle : (Gcard : ℝ) ≤ (Real.sqrt p + 1) ^ 2)
    {P2odd : Finset ℕ} (hP2 : ∀ q ∈ P2odd, q.Prime ∧ 2 < q)
    (hP2dvd : 4 * (∏ q ∈ P2odd, (q : ℝ) ^ 2) ≤ Gcard) :
    let k := Nat.floor (Real.log ((Gcard : ℝ) / (4 * ∏ q ∈ P2odd, (q : ℝ) ^ 2)) / Real.log 3)
    1 ≤ (49 / 200 : ℝ) * (p + 1) - (37 / 4) * Real.sqrt p - 12 -
      (81 / 20 : ℝ) * (k : ℝ) * Real.sqrt p -
      ∑ q ∈ P2odd,
        min ((81 / 20 : ℝ) * (q + 1) * Real.sqrt p) (4 * (q : ℝ) ^ (-(1 : ℝ) / 3) * Gcard) := by
  intro k
  let x : ℝ := Real.sqrt p
  have hp_real : (10 ^ 10 : ℝ) ≤ p := by exact_mod_cast hp10
  have hx_ge : (10 ^ 5 : ℝ) ≤ x :=
    (by rw [show (10 ^ 10 : ℝ) = (10 ^ 5) ^ 2 by norm_num, Real.sqrt_sq (by positivity)] :
      (10 ^ 5 : ℝ) = Real.sqrt (10 ^ 10)).symm ▸ Real.sqrt_le_sqrt hp_real
  have hx_pos : 0 < x := by positivity
  have hp_eq : (p : ℝ) = x ^ 2 := (Real.sq_sqrt (by positivity)).symm
  have hp_pos : (0 : ℝ) < p := by positivity
  -- 1. Linear + constant term
  have hlin_le : (37 / 4 : ℝ) * x + 12 ≤ (1 / 10000 : ℝ) * p := by
    rw [hp_eq]; nlinarith
  -- 2. k term
  have hk_le : (81 / 20 : ℝ) * (k : ℝ) * x ≤ (81 / 20 : ℝ) * 16 / 16384 * p := by
    have hprod_ge1 : (1 : ℝ) ≤ ∏ q ∈ P2odd, (q : ℝ) ^ 2 :=
      Finset.one_le_prod₀ fun q hq ↦ by
        have hq3 : (3 : ℝ) ≤ q := by exact_mod_cast (hP2 q hq).2
        nlinarith
    have hratio_ge1 : 1 ≤ (Gcard : ℝ) / (4 * ∏ q ∈ P2odd, (q : ℝ) ^ 2) :=
      (le_div_iff₀ (by positivity)).mpr (by linarith)
    have hlog_le : Real.log ((Gcard : ℝ) / (4 * ∏ q ∈ P2odd, (q : ℝ) ^ 2)) ≤ 16 * x ^ ((1 : ℝ) / 8) := by
      have hle_sq : (Gcard : ℝ) / (4 * ∏ q ∈ P2odd, (q : ℝ) ^ 2) ≤ ((x + 1) / 2) ^ 2 := by
        calc (Gcard : ℝ) / (4 * ∏ q ∈ P2odd, (q : ℝ) ^ 2)
            ≤ (Gcard : ℝ) / 4 := div_le_div_of_nonneg_left (by positivity) (by norm_num) (by linarith)
          _ ≤ (x + 1) ^ 2 / 4 := div_le_div_of_nonneg_right hGle (by norm_num)
          _ = ((x + 1) / 2) ^ 2 := by ring
      calc Real.log ((Gcard : ℝ) / (4 * ∏ q ∈ P2odd, (q : ℝ) ^ 2))
          ≤ Real.log (((x + 1) / 2) ^ 2) := Real.log_le_log (by positivity) hle_sq
        _ = 2 * Real.log ((x + 1) / 2) := by rw [Real.log_pow]; norm_num
        _ ≤ 2 * (8 * ((x + 1) / 2) ^ ((1 : ℝ) / 8)) := by
            have := Real.log_le_rpow_div (by positivity : 0 ≤ (x + 1) / 2) (by norm_num : (0 : ℝ) < 1 / 8)
            linarith
        _ ≤ 16 * x ^ ((1 : ℝ) / 8) := by
            rw [← mul_assoc, show (2 : ℝ) * 8 = 16 by norm_num]
            gcongr; linarith
    have hlog3_gt1 : (1 : ℝ) < Real.log 3 :=
      Real.lt_log_iff_exp_lt (by norm_num) |>.mpr (Real.exp_one_lt_d9.trans (by norm_num))
    have hk_bound : (k : ℝ) ≤ 16 * x ^ ((1 : ℝ) / 8) := by
      have hdiv_le : Real.log ((Gcard : ℝ) / (4 * ∏ q ∈ P2odd, (q : ℝ) ^ 2)) / Real.log 3 ≤
          Real.log ((Gcard : ℝ) / (4 * ∏ q ∈ P2odd, (q : ℝ) ^ 2)) / 1 :=
        div_le_div_of_nonneg_left (Real.log_nonneg hratio_ge1) zero_lt_one hlog3_gt1.le
      exact (Nat.floor_le (div_nonneg (Real.log_nonneg hratio_ge1) (Real.log_pos (by norm_num)).le)).trans
        (by linarith)
    have hx18_inv : x ^ (-(7 : ℝ) / 8) ≤ (1 / 16384 : ℝ) :=
      (rpow_neg_div_le (by norm_num) (by norm_num : 8 ≠ 0)
        (by linarith [show (4 : ℝ) ^ 8 ≤ 10 ^ 5 by norm_num] : (4 : ℝ) ^ 8 ≤ x)).trans_eq
        (by norm_num)
    have hx_oct : x ^ ((1 : ℝ) / 8) * x ≤ (1 / 16384 : ℝ) * p := by
      calc x ^ ((1 : ℝ) / 8) * x = x ^ ((1 : ℝ) / 8) * x ^ (1 : ℝ) := by rw [Real.rpow_one]
        _ = x ^ (-(7 : ℝ) / 8 + 2) := by rw [← Real.rpow_add hx_pos]; congr 1; norm_num
        _ = x ^ (-(7 : ℝ) / 8) * x ^ 2 := by
            rw [Real.rpow_add hx_pos, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
        _ ≤ (1 / 16384 : ℝ) * p := by rw [hp_eq]; exact mul_le_mul_of_nonneg_right hx18_inv (by positivity)
    calc (81 / 20 : ℝ) * (k : ℝ) * x ≤ (81 / 20 : ℝ) * (16 * x ^ ((1 : ℝ) / 8)) * x := by gcongr
      _ = (81 / 20 : ℝ) * 16 * (x ^ ((1 : ℝ) / 8) * x) := by ring
      _ ≤ (81 / 20 : ℝ) * 16 * ((1 / 16384 : ℝ) * p) := by gcongr
      _ = (81 / 20 : ℝ) * 16 / 16384 * p := by ring
  -- 3. Sum over P2odd
  have hsum_le :
      ∑ q ∈ P2odd,
          min ((81 / 20 : ℝ) * (q + 1) * x) (4 * (q : ℝ) ^ (-(1 : ℝ) / 3) * Gcard) ≤
        ((27 / 7 : ℝ) / 316 + (403 / 100 : ℝ) * (4 / 71)) * p := by
    by_cases hne : P2odd.Nonempty
    · let qstar := P2odd.max' hne
      let P' := P2odd.erase qstar
      have hsum_split :
          ∑ q ∈ P2odd, min ((81 / 20 : ℝ) * (q + 1) * x) (4 * (q : ℝ) ^ (-(1 : ℝ) / 3) * Gcard) =
            (∑ q ∈ P', min ((81 / 20 : ℝ) * (q + 1) * x) (4 * (q : ℝ) ^ (-(1 : ℝ) / 3) * Gcard)) +
            min ((81 / 20 : ℝ) * (qstar + 1) * x) (4 * (qstar : ℝ) ^ (-(1 : ℝ) / 3) * Gcard) := by
        rw [← Finset.add_sum_erase P2odd _ (Finset.max'_mem P2odd hne), add_comm]
      have hP'_bound :
          ∑ q ∈ P', min ((81 / 20 : ℝ) * (q + 1) * x) (4 * (q : ℝ) ^ (-(1 : ℝ) / 3) * Gcard) ≤
            (27 / 7 : ℝ) / 316 * p := by
        have hP'_sum1 :
            ∑ q ∈ P', min ((81 / 20 : ℝ) * (q + 1) * x) (4 * (q : ℝ) ^ (-(1 : ℝ) / 3) * Gcard) ≤
              (81 / 20 : ℝ) * x * ∑ q ∈ P', ((q : ℝ) + 1) :=
          (Finset.sum_le_sum fun q _ ↦ (min_le_left _ _).trans_eq (by ring)).trans_eq
            (Finset.mul_sum _ _ _).symm
        have hq1_le : ∑ q ∈ P', ((q : ℝ) + 1) ≤ (4 / 3 : ℝ) * ∑ q ∈ P', (q : ℝ) := by
          rw [Finset.mul_sum]
          refine Finset.sum_le_sum fun q hq ↦ ?_
          have hq3 : (3 : ℝ) ≤ q := by exact_mod_cast (hP2 q (Finset.erase_subset _ _ hq)).2
          linarith
        have hprod_le : ∏ q ∈ P2odd, (q : ℝ) ≤ (x + 1) / 2 := by
          have h2prod : (2 * ∏ q ∈ P2odd, (q : ℝ)) ^ 2 ≤ (x + 1) ^ 2 := by
            calc (2 * ∏ q ∈ P2odd, (q : ℝ)) ^ 2 = 4 * ∏ q ∈ P2odd, (q : ℝ) ^ 2 := by
                  rw [mul_pow, Finset.prod_pow]; norm_num
              _ ≤ Gcard := hP2dvd
              _ ≤ (x + 1) ^ 2 := hGle
          nlinarith [sq_nonneg (2 * ∏ q ∈ P2odd, (q : ℝ) - (x + 1)),
            show (0 : ℝ) ≤ 2 * ∏ q ∈ P2odd, (q : ℝ) by positivity]
        have hsum_P'_le : ∑ q ∈ P', (q : ℝ) ≤ Real.sqrt ((x + 1) / 2) := by
          have hsq_P'_nat : (∑ q ∈ P', q) ^ 2 ≤ ∏ q ∈ P2odd, q :=
            sq_sum_erase_max_le_prod (fun q hq ↦ (hP2 q hq).2) hne
          have hsq_P' : (∑ q ∈ P', (q : ℝ)) ^ 2 ≤ ∏ q ∈ P2odd, (q : ℝ) := by
            simpa [Nat.cast_sum, Nat.cast_prod, Nat.cast_pow] using (Nat.cast_le (α := ℝ)).mpr hsq_P'_nat
          exact Real.le_sqrt_of_sq_le (hsq_P'.trans hprod_le)
        have hsqrt_le : Real.sqrt ((x + 1) / 2) ≤ (5 / 7 : ℝ) * Real.sqrt x := calc
          Real.sqrt ((x + 1) / 2) ≤ Real.sqrt ((25 / 49 : ℝ) * x) := Real.sqrt_le_sqrt (by linarith)
          _ = (5 / 7 : ℝ) * Real.sqrt x := by
            rw [Real.sqrt_mul (by norm_num), show (25 / 49 : ℝ) = (5 / 7) ^ 2 by norm_num,
              Real.sqrt_sq (by norm_num)]
        have h32_le : Real.sqrt x * x ≤ (1 / 316 : ℝ) * p := by
          have h316 : (316 : ℝ) ≤ Real.sqrt x :=
            (Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 316)).symm ▸
              Real.sqrt_le_sqrt (by linarith [show (316 : ℝ) ^ 2 ≤ 10 ^ 5 by norm_num])
          have : (316 : ℝ) * (Real.sqrt x * x) ≤ Real.sqrt x * (Real.sqrt x * x) := by gcongr
          rw [show Real.sqrt x * (Real.sqrt x * x) = (Real.sqrt x) ^ 2 * x by ring,
            Real.sq_sqrt hx_pos.le, ← sq, ← hp_eq] at this
          linarith
        calc ∑ q ∈ P', min ((81 / 20 : ℝ) * (q + 1) * x) (4 * (q : ℝ) ^ (-(1 : ℝ) / 3) * Gcard)
            ≤ (81 / 20 : ℝ) * x * ((4 / 3 : ℝ) * ((5 / 7 : ℝ) * Real.sqrt x)) :=
              hP'_sum1.trans (mul_le_mul_of_nonneg_left
                (hq1_le.trans (mul_le_mul_of_nonneg_left (hsum_P'_le.trans hsqrt_le) (by norm_num)))
                (by positivity))
          _ = (27 / 7 : ℝ) * (Real.sqrt x * x) := by ring
          _ ≤ (27 / 7 : ℝ) * ((1 / 316 : ℝ) * p) := by gcongr
          _ = (27 / 7 : ℝ) / 316 * p := by ring
      have hqstar_bound :
          min ((81 / 20 : ℝ) * (qstar + 1) * x) (4 * (qstar : ℝ) ^ (-(1 : ℝ) / 3) * Gcard) ≤
            (403 / 100 : ℝ) * (4 / 71) * p := by
        have hp_ge_pow : (71 / 4 : ℝ) ^ 8 ≤ p := by
          rw [hp_eq, show (71 / 4 : ℝ) ^ 8 = ((71 / 4 : ℝ) ^ 4) ^ 2 by ring]
          exact pow_le_pow_left₀ (by positivity) (by linarith [show (71 / 4 : ℝ) ^ 4 ≤ 10 ^ 5 by norm_num]) 2
        have hp_neg18 : (p : ℝ) ^ (-(1 : ℝ) / 8) ≤ 4 / 71 := calc
          (p : ℝ) ^ (-(1 : ℝ) / 8) ≤ (71 / 4 : ℝ)⁻¹ ^ 1 := by
            simpa using rpow_neg_div_le (a := 71 / 4) (n := 1) (by positivity) (by norm_num : 8 ≠ 0) hp_ge_pow
          _ = 4 / 71 := by norm_num
        have hp78_le : (p : ℝ) ^ ((7 : ℝ) / 8) ≤ (4 / 71 : ℝ) * p := by
          calc (p : ℝ) ^ ((7 : ℝ) / 8) = (p : ℝ) ^ (-(1 : ℝ) / 8 + (1 : ℝ)) := by norm_num
            _ = (p : ℝ) ^ (-(1 : ℝ) / 8) * (p : ℝ) ^ (1 : ℝ) := Real.rpow_add hp_pos _ _
            _ = (p : ℝ) ^ (-(1 : ℝ) / 8) * (p : ℝ) := by rw [Real.rpow_one]
            _ ≤ (4 / 71 : ℝ) * p := mul_le_mul_of_nonneg_right hp_neg18 hp_pos.le
        have hstep : min ((81 / 20 : ℝ) * (qstar + 1) * x) (4 * (qstar : ℝ) ^ (-(1 : ℝ) / 3) * Gcard) ≤
            (403 / 100 : ℝ) * (p : ℝ) ^ ((7 : ℝ) / 8) := by
          by_cases hq100 : qstar ≤ 100
          · have hmin1 : min ((81 / 20 : ℝ) * (qstar + 1) * x)
                (4 * (qstar : ℝ) ^ (-(1 : ℝ) / 3) * Gcard) ≤ (81 / 20 : ℝ) * (100 + 1) * x :=
              (min_le_left _ _).trans (by gcongr; exact_mod_cast hq100)
            have hp38 : (1000 : ℝ) ≤ (p : ℝ) ^ ((3 : ℝ) / 8) :=
              (by norm_num : (1000 : ℝ) = (10 : ℝ) ^ 3).trans_le
                ((rpow_natCast_div_eq (by norm_num : (0 : ℝ) ≤ 10) (by norm_num : 8 ≠ 0)).symm.trans_le
                  (Real.rpow_le_rpow (by positivity) (by linarith [show (10 : ℝ) ^ 8 ≤ 10 ^ 10 by norm_num])
                    (by norm_num)))
            have hxp_eq : (p : ℝ) ^ ((3 : ℝ) / 8) * x = (p : ℝ) ^ ((7 : ℝ) / 8) := by
              dsimp [x]; rw [Real.sqrt_eq_rpow, ← Real.rpow_add hp_pos]; congr 1; norm_num
            have : (410 : ℝ) * x ≤ (403 / 100 : ℝ) * (p : ℝ) ^ ((7 : ℝ) / 8) := by
              rw [← hxp_eq]; nlinarith
            linarith
          · have hq101 : (101 : ℝ) ≤ qstar := by exact_mod_cast (by omega : 101 ≤ qstar)
            have hq_pos : (0 : ℝ) < qstar := by positivity
            let A : ℝ := (81 / 20 : ℝ) * (102 / 101 : ℝ) * qstar * x
            let B : ℝ := 4 * (qstar : ℝ) ^ (-(1 : ℝ) / 3) * Gcard
            let M := min ((81 / 20 : ℝ) * (qstar + 1) * x) B
            have hM_nonneg : 0 ≤ M := le_min (by positivity) (by positivity)
            have hMA : M ≤ A := (min_le_left _ _).trans (by dsimp [A]; nlinarith)
            have hMB : M ≤ B := min_le_right _ _
            have hB3 : B ^ 3 = 64 * (qstar : ℝ)⁻¹ * (Gcard : ℝ) ^ 3 := by
              dsimp [B]
              rw [mul_pow, mul_pow, ← Real.rpow_mul_natCast hq_pos.le]
              norm_num [Real.rpow_neg_one]
            have hG_bound : (Gcard : ℝ) ≤ ((100001 / 100000 : ℝ) * x) ^ 2 :=
              hGle.trans (pow_le_pow_left₀ (by positivity) (by linarith) 2)
            have hx7 : x ^ 7 = ((p : ℝ) ^ ((7 : ℝ) / 8)) ^ 4 := by
              dsimp [x]
              rw [Real.sqrt_eq_rpow, ← Real.rpow_mul_natCast hp_pos.le,
                ← Real.rpow_mul_natCast hp_pos.le]
              norm_num
            have hM4 : M ^ 4 ≤ ((403 / 100 : ℝ) * (p : ℝ) ^ ((7 : ℝ) / 8)) ^ 4 := by
              calc M ^ 4 = M * M ^ 3 := by ring
                _ ≤ A * B ^ 3 := mul_le_mul hMA (pow_le_pow_left₀ hM_nonneg hMB 3)
                    (by positivity) (by positivity)
                _ = (81 / 20 * (102 / 101) * 64) * ((qstar : ℝ) * (qstar : ℝ)⁻¹) * x * (Gcard : ℝ) ^ 3 := by
                    rw [hB3]; dsimp [A]; ring
                _ = (81 / 20 * (102 / 101) * 64) * x * (Gcard : ℝ) ^ 3 := by
                    rw [mul_inv_cancel₀ hq_pos.ne', mul_one]
                _ ≤ (81 / 20 * (102 / 101) * 64) * x * (((100001 / 100000 : ℝ) * x) ^ 2) ^ 3 := by
                    gcongr
                _ = ((81 / 20 * (102 / 101) * 64 * (100001 / 100000) ^ 6) : ℝ) * x ^ 7 := by ring
                _ ≤ (403 / 100 : ℝ) ^ 4 * x ^ 7 := by gcongr; norm_num
                _ = ((403 / 100 : ℝ) * (p : ℝ) ^ ((7 : ℝ) / 8)) ^ 4 := by rw [mul_pow, ← hx7]
            exact le_of_pow_le_pow_left₀ (by norm_num) (by positivity) hM4
        exact hstep.trans (by nlinarith [hp78_le])
      rw [hsum_split]; linarith [hP'_bound, hqstar_bound]
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.sum_empty]; positivity
  have hmargin : (1 : ℝ) ≤ ((49 / 200 : ℝ) - (1 / 10000 + (81 / 20) * 16 / 16384 +
      ((27 / 7) / 316 + (403 / 100) * (4 / 71)))) * p := by
    have : (1 / 10000000000 : ℝ) ≤ (49 / 200 : ℝ) - (1 / 10000 + (81 / 20) * 16 / 16384 +
        ((27 / 7) / 316 + (403 / 100) * (4 / 71))) := by norm_num
    nlinarith [hp_real]
  linarith [hlin_le, hk_le, hsum_le, hmargin]

/-- Proposition 8.10: for `p ≥ 10^10` (`p ≡ 1 (mod 4)`), the explicit count lower bound is `≥ 1`. -/
theorem prop_8_10_count_pos {p : ℕ} (_hp : p.Prime) (hp10 : 10 ^ 10 ≤ p) (_hp4 : p % 4 = 1)
    {Gcard : ℕ} (hGpos : 0 < Gcard) (hGle : (Gcard : ℝ) ≤ (Real.sqrt p + 1) ^ 2)
    {P2odd : Finset ℕ} (hP2 : ∀ q ∈ P2odd, q.Prime ∧ 2 < q)
    (hP2dvd : 4 * (∏ q ∈ P2odd, (q : ℝ) ^ 2) ≤ Gcard) :
    let k := Nat.floor (Real.log ((Gcard : ℝ) / (4 * ∏ q ∈ P2odd, (q : ℝ) ^ 2)) / Real.log 3)
    1 ≤ (49 / 200 : ℝ) * (p + 1) - (37 / 4) * Real.sqrt p - 12 - (k : ℝ) * Real.sqrt p -
      ∑ q ∈ P2odd,
        min ((81 / 20 : ℝ) * (q + 1) * Real.sqrt p) (4 * (q : ℝ) ^ (-(1 : ℝ) / 3) * Gcard) := by
  intro k
  have hstrong := prop_8_10_count_pos_strong hp10 hGpos hGle hP2 hP2dvd
  have : 0 ≤ (k : ℝ) * Real.sqrt p := by positivity
  linarith

end Kummer
