/-
Copyright (c) 2026 Kummer Formalisation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.LinearAlgebra.Dual.Defs
public import Mathlib.NumberTheory.Height.Basic
public import Mathlib.NumberTheory.Height.NumberField
public import Mathlib.NumberTheory.NumberField.Basic
public import Mathlib.NumberTheory.NumberField.Completion.FinitePlace
public import Mathlib.NumberTheory.NumberField.InfinitePlace.Basic
public import Mathlib.RingTheory.DedekindDomain.AdicValuation.Valuation
public import TauCeti.NumberTheory.DiophantineApproximation.Subspace.ApproxProd

import Mathlib.FieldTheory.SplittingField.Construction
import Mathlib.NumberTheory.NumberField.Units.DirichletTheorem
import Mathlib.RingTheory.DedekindDomain.Ideal.Lemmas
import TauCeti.AlgebraicGeometry.EllipticCurve.FreyCurve.Basic
import TauCeti.MeasureTheory.Measure.Lebesgue.SimplexVolume.Asymptotics
import TauCeti.NumberTheory.DiophantineApproximation.Subspace.GeneralizedRothLemma
import TauCeti.NumberTheory.DiophantineApproximation.Subspace.Reduction
import TauCeti.NumberTheory.Height.FundamentalInequality
import TauCeti.NumberTheory.Height.House
import TauCeti.NumberTheory.Height.MvPolynomial
import TauCeti.NumberTheory.Height.Northcott
import TauCeti.NumberTheory.Height.Primitive
import TauCeti.NumberTheory.NumberField.FinitePlace.Basic
import TauCeti.NumberTheory.NumberField.House
import TauCeti.NumberTheory.NumberField.InfinitePlace.Basic
import TauCeti.NumberTheory.NumberField.SiegelsLemma
import TauCeti.Order.Northcott.Sequence
import TauCeti.RingTheory.DedekindDomain.SInteger.Unit
import TauCeti.RingTheory.MvPolynomial.FormIndex.Hyperplane
import TauCeti.RingTheory.MvPolynomial.HasseDeriv.BlockSubst
import TauCeti.RingTheory.MvPolynomial.HasseDeriv.Subspace

/-!
# Two-Variable Subspace Theorem, `S`-Unit Equation, and Integral-`j` Legendre Finiteness

This file proves the finiteness results over a number field needed for Serre's open-image theorem
(via the integral-`j` isogeny-chain contradiction):

1. `Kummer.Serre.subspace_two_var`: The two-variable Subspace Theorem over an arbitrary number
   field `K` (`approxProd Sinf Sfin id L x ≤ Height.mulHeight x ^ (-2 - ε)` forces `x` into finitely
   many proper `K`-subspaces).
2. `Kummer.Serre.finite_sUnit_equation`: Finiteness of solutions `(u, v)` to the `S`-unit equation
   `u + v = 1` over a number field `K`.
3. `Kummer.Serre.finite_legendre_jInvariant_of_isIntegral`: Only finitely many integral
   `j`-invariants in `K` arise from Legendre parameters `λ ∈ K \ {0, 1}`.
-/

public section

open Finset Height IsDedekindDomain Module MvPolynomial NumberField TauCeti
open TauCeti.NumberField
open scoped ENNReal NNReal Matrix

namespace Kummer.Serre

/-! ## Section 1: Multihomogeneous Polynomials on `Fin m × Fin 2` and `blockSubst` Bounds -/

section PolyHelpers

private noncomputable def monomialOf {m : ℕ} (d : Fin m → ℕ)
    (k : ∀ h : Fin m, Fin (d h + 1)) : Fin m × Fin 2 →₀ ℕ :=
  ∑ h : Fin m,
    (Finsupp.single (h, (0 : Fin 2)) (k h : ℕ) +
      Finsupp.single (h, (1 : Fin 2)) (d h - (k h : ℕ)))

private lemma monomialOf_apply_zero {m : ℕ} (d : Fin m → ℕ)
    (k : ∀ h : Fin m, Fin (d h + 1)) (h : Fin m) :
    monomialOf d k (h, 0) = k h := by
  simp only [monomialOf, Finset.sum_apply', Finsupp.coe_add, Pi.add_apply]
  rw [Finset.sum_eq_single h] <;> simp_all

private lemma monomialOf_apply_one {m : ℕ} (d : Fin m → ℕ)
    (k : ∀ h : Fin m, Fin (d h + 1)) (h : Fin m) :
    monomialOf d k (h, 1) = d h - k h := by
  simp only [monomialOf, Finset.sum_apply', Finsupp.coe_add, Pi.add_apply]
  rw [Finset.sum_eq_single h] <;> simp_all

private lemma monomialOf_sum_eq {m : ℕ} (d : Fin m → ℕ)
    (k : ∀ h : Fin m, Fin (d h + 1)) :
    (∑ p : Fin m × Fin 2, monomialOf d k p) = ∑ h : Fin m, d h := by
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun h _ ↦ ?_
  rw [Fin.sum_univ_two, monomialOf_apply_zero, monomialOf_apply_one]
  have hlt : (k h : ℕ) ≤ d h := Nat.lt_succ_iff.mp (k h).isLt
  omega

private lemma monomialOf_injective {m : ℕ} (d : Fin m → ℕ) :
    Function.Injective (monomialOf d) := by
  intro k₁ k₂ h
  ext h'
  simpa [monomialOf_apply_zero] using congrArg (fun ν : Fin m × Fin 2 →₀ ℕ ↦ ν (h', 0)) h

private lemma exists_monomialOf_of_block_sum {m : ℕ} {d : Fin m → ℕ}
    {ν : Fin m × Fin 2 →₀ ℕ} (hν : ∀ h, ν (h, 0) + ν (h, 1) = d h) :
    ∃ k : ∀ h : Fin m, Fin (d h + 1), monomialOf d k = ν := by
  refine ⟨fun h ↦ ⟨ν (h, 0), Nat.lt_succ_of_le (by have := hν h; omega)⟩, ?_⟩
  ext ⟨h, i⟩
  fin_cases i
  · exact monomialOf_apply_zero d _ h
  · change (monomialOf d fun h ↦ ⟨ν (h, 0), _⟩) (h, 1) = ν (h, 1)
    rw [monomialOf_apply_one]; dsimp only; have := hν h; omega

private noncomputable def polyOfVec {R : Type*} [CommSemiring R] {m : ℕ} (d : Fin m → ℕ)
    (p : (∀ h : Fin m, Fin (d h + 1)) → R) : MvPolynomial (Fin m × Fin 2) R :=
  ∑ k, monomial (monomialOf d k) (p k)

private lemma coeff_polyOfVec {R : Type*} [CommSemiring R] {m : ℕ} (d : Fin m → ℕ)
    (p : (∀ h : Fin m, Fin (d h + 1)) → R) (k : ∀ h : Fin m, Fin (d h + 1)) :
    (polyOfVec d p).coeff (monomialOf d k) = p k := by
  classical
  simp only [polyOfVec, coeff_sum, coeff_monomial]
  rw [Finset.sum_eq_single k]
  · simp
  · intro k' _ hne; simp [(monomialOf_injective d).ne hne]
  · intro hk; exact (hk (Finset.mem_univ k)).elim

private lemma coeff_polyOfVec_of_notMem {R : Type*} [CommSemiring R] {m : ℕ} (d : Fin m → ℕ)
    (p : (∀ h : Fin m, Fin (d h + 1)) → R) {ν : Fin m × Fin 2 →₀ ℕ}
    (hν : ∀ k, monomialOf d k ≠ ν) :
    (polyOfVec d p).coeff ν = 0 := by
  classical
  simp only [polyOfVec, coeff_sum, coeff_monomial]
  exact Finset.sum_eq_zero fun k _ ↦ ite_eq_right (hν k)

private lemma polyOfVec_ne_zero {R : Type*} [CommSemiring R] {m : ℕ} {d : Fin m → ℕ}
    {p : (∀ h : Fin m, Fin (d h + 1)) → R} (hp : p ≠ 0) :
    polyOfVec d p ≠ 0 := by
  obtain ⟨k, hk⟩ := Function.ne_iff.mp hp
  intro h0
  have := congrArg (fun f : MvPolynomial (Fin m × Fin 2) R ↦ f.coeff (monomialOf d k)) h0
  rw [coeff_polyOfVec, AddMonoidAlgebra.coeff_zero] at this
  exact hk this

private lemma isMultiHomogeneous_polyOfVec {R : Type*} [CommSemiring R] {m : ℕ}
    (d : Fin m → ℕ) (p : (∀ h : Fin m, Fin (d h + 1)) → R) :
    IsMultiHomogeneous d (polyOfVec d p) := by
  rw [isMultiHomogeneous_iff]
  intro ν hν h
  by_cases hmem : ∃ k, monomialOf d k = ν
  · obtain ⟨k, rfl⟩ := hmem
    rw [Fin.sum_univ_two, monomialOf_apply_zero, monomialOf_apply_one]
    have hlt : (k h : ℕ) ≤ d h := Nat.lt_succ_iff.mp (k h).isLt
    omega
  · exact absurd (coeff_polyOfVec_of_notMem d p fun k hk ↦ hmem ⟨k, hk⟩) hν

private lemma map_polyOfVec {R S : Type*} [CommSemiring R] [CommSemiring S] (f : R →+* S)
    {m : ℕ} (d : Fin m → ℕ) (p : (∀ h : Fin m, Fin (d h + 1)) → R) :
    (polyOfVec d p).map f = polyOfVec d (fun k ↦ f (p k)) := by
  simp [polyOfVec, map_sum, map_monomial]

private lemma map_blockSubst {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    {m : ℕ} (M : Matrix (Fin 2) (Fin 2) R) (P : MvPolynomial (Fin m × Fin 2) R) :
    MvPolynomial.map f (blockSubst M P) = blockSubst (M.map f) (MvPolynomial.map f P) := by
  induction P using MvPolynomial.induction_on with
  | C r => simp [algHom_C]
  | add _ _ hp hq => simp [map_add, hp, hq]
  | mul_X _ s hp => rcases s with ⟨h, j⟩; simp [map_mul, hp, blockSubst_X]

private lemma coeff_mul_linear_add {σ R : Type*} [CommRing R] (R_poly : MvPolynomial σ R)
    (α β : R) (u w : σ) (t : σ →₀ ℕ) :
    (R_poly * (C α * X u + C β * X w)).coeff t =
      (if 0 < t u then α * R_poly.coeff (t - Finsupp.single u 1) else 0) +
        (if 0 < t w then β * R_poly.coeff (t - Finsupp.single w 1) else 0) := by
  classical
  rw [mul_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply]
  have hterm (c : R) (s : σ) :
      (R_poly * (C c * X s)).coeff t =
        if 0 < t s then c * R_poly.coeff (t - Finsupp.single s 1) else 0 := by
    rw [← mul_assoc, mul_comm R_poly (C c), mul_assoc, coeff_C_mul]
    by_cases hs : 0 < t s
    · rw [ite_eq_left hs]
      have hts : t = Finsupp.single s 1 + (t - Finsupp.single s 1) := by
        ext x; by_cases hx : x = s
        · subst hx; simp; omega
        · simp [hx]
      conv_lhs => rw [hts]
      rw [mul_comm R_poly (X s), coeff_X_mul]
    · rw [ite_eq_right hs, coeff_mul_X',
        ite_eq_right fun hle ↦ hs (Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hle))]
      simp
  rw [hterm α u, hterm β w]

private lemma exists_monomial_decomp_of_sum_eq_succ {R : Type*} [CommRing R] {m n : ℕ}
    {e : Fin m × Fin 2 →₀ ℕ} (he : (∑ p, e p) = n + 1) :
    ∃ (h : Fin m) (j : Fin 2) (e' : Fin m × Fin 2 →₀ ℕ),
      (∑ q, e' q) = n ∧ monomial e (1 : R) = monomial e' (1 : R) * X (h, j) := by
  have hpos : ∃ p : Fin m × Fin 2, 0 < e p := by
    by_contra hnone; push Not at hnone
    have : ∑ p : Fin m × Fin 2, e p = 0 := Finset.sum_eq_zero fun p _ ↦ Nat.le_zero.mp (hnone p)
    omega
  obtain ⟨⟨h, j⟩, hp⟩ := hpos
  let e' : Fin m × Fin 2 →₀ ℕ := e - Finsupp.single (h, j) 1
  have he_eq : e = e' + Finsupp.single (h, j) 1 := by
    ext q; by_cases hq : q = (h, j)
    · subst hq; simp [e']; omega
    · simp [e', hq]
  have he'_sum : (∑ q : Fin m × Fin 2, e' q) = n := by
    have := congrArg (fun g : Fin m × Fin 2 →₀ ℕ ↦ ∑ q, g q) he_eq
    simp only [Finsupp.coe_add, Pi.add_apply, Finset.sum_add_distrib] at this
    have hsing : (∑ q : Fin m × Fin 2, Finsupp.single (h, j) 1 q) = 1 := by
      rw [Finset.sum_eq_single (h, j)] <;> simp_all
    omega
  refine ⟨h, j, e', he'_sum, ?_⟩
  conv_lhs => rw [he_eq]
  rw [← one_mul (1 : R), ← monomial_mul_monomial]; simp [X]

private lemma coeff_blockSubst_monomial_bound {K : Type*} [Field K]
    {m : ℕ} (A : Matrix (Fin 2) (Fin 2) K)
    {f : K → ℝ} (hf0 : f 0 = 0) (hf1 : f 1 ≤ 1) (hfpos : ∀ x, 0 ≤ f x)
    (hfmul : ∀ x y, f (x * y) ≤ f x * f y)
    {κ : ℝ} (hκ1 : 1 ≤ κ) (hκadd : ∀ x y, f (x + y) ≤ κ * max (f x) (f y))
    {M_A : ℝ} (hM_A : ∀ i j, f (A i j) ≤ M_A) (hM_ge1 : 1 ≤ M_A)
    (e ν : Fin m × Fin 2 →₀ ℕ) :
    f ((blockSubst A (monomial e (1 : K))).coeff ν) ≤ (κ * M_A) ^ (∑ p, e p) := by
  classical
  have main : ∀ (n : ℕ) (e : Fin m × Fin 2 →₀ ℕ),
      (∑ p, e p) = n → ∀ ν, f ((blockSubst A (monomial e (1 : K))).coeff ν) ≤ (κ * M_A) ^ n := by
    intro n
    induction n with
    | zero =>
      intro e he ν
      have he0 : e = 0 := by
        ext p; by_contra hp
        have : 0 < ∑ q : Fin m × Fin 2, e q :=
          Finset.sum_pos' (fun _ _ ↦ Nat.zero_le _) ⟨p, Finset.mem_univ p, Nat.pos_of_ne_zero hp⟩
        omega
      subst he0
      rw [monomial_zero', _root_.map_one, _root_.map_one, MvPolynomial.coeff_one, pow_zero]
      split_ifs <;> [exact hf1; (rw [hf0]; exact zero_le_one)]
    | succ n ih =>
      intro e he ν
      obtain ⟨h, j, e', he'_sum, hmon⟩ := exists_monomial_decomp_of_sum_eq_succ (R := K) he
      rw [hmon, map_mul, blockSubst_X, Fin.sum_univ_two, coeff_mul_linear_add]
      have hbound (α : K) (u : Fin m × Fin 2) (hα : f α ≤ M_A) :
          f (if 0 < ν u then α * (blockSubst A (monomial e' 1)).coeff (ν - Finsupp.single u 1) else 0) ≤
            M_A * (κ * M_A) ^ n := by
        split_ifs
        · exact (hfmul _ _).trans (mul_le_mul hα (ih e' he'_sum _) (hfpos _) (le_trans zero_le_one hM_ge1))
        · rw [hf0]; positivity
      calc f (_ + _) ≤ κ * max (f _) (f _) := hκadd _ _
        _ ≤ κ * (M_A * (κ * M_A) ^ n) :=
            mul_le_mul_of_nonneg_left (max_le (hbound _ _ (hM_A j 0)) (hbound _ _ (hM_A j 1)))
              (le_trans zero_le_one hκ1)
        _ = (κ * M_A) ^ (n + 1) := by ring
  exact main (∑ p, e p) e rfl ν

private lemma coeff_blockSubst_bound_of_subadd {K : Type*} [Field K]
    {m : ℕ} (A : Matrix (Fin 2) (Fin 2) K)
    {f : K → ℝ} (hf0 : f 0 = 0) (hf1 : f 1 ≤ 1) (hfpos : ∀ x, 0 ≤ f x)
    (hfmul : ∀ x y, f (x * y) ≤ f x * f y) (hfadd : ∀ x y, f (x + y) ≤ f x + f y)
    {M_A : ℝ} (hM_A : ∀ i j, f (A i j) ≤ M_A) (hM_ge1 : 1 ≤ M_A)
    {D_tot : ℕ} {C_P : ℝ} (hCP0 : 0 ≤ C_P)
    (P : MvPolynomial (Fin m × Fin 2) K)
    (hdeg : ∀ e ∈ P.support, (∑ p, e p) ≤ D_tot)
    (hcoeff : ∀ e ∈ P.support, f (P.coeff e) ≤ C_P)
    (ν : Fin m × Fin 2 →₀ ℕ) :
    f ((blockSubst A P).coeff ν) ≤ (P.support.card : ℝ) * C_P * (2 * M_A) ^ D_tot := by
  classical
  have hκadd (x y : K) : f (x + y) ≤ 2 * max (f x) (f y) :=
    (hfadd x y).trans (by linarith [le_max_left (f x) (f y), le_max_right (f x) (f y)])
  have hP : P = ∑ e ∈ P.support, C (P.coeff e) * monomial e (1 : K) := by
    conv_lhs => rw [P.as_sum]
    exact Finset.sum_congr rfl fun e _ ↦ by rw [C_mul_monomial, mul_one]
  conv_lhs => rw [hP, map_sum, coeff_sum]
  calc f (∑ e ∈ P.support, (blockSubst A (C (P.coeff e) * monomial e (1 : K))).coeff ν)
      ≤ ∑ e ∈ P.support, f ((blockSubst A (C (P.coeff e) * monomial e (1 : K))).coeff ν) :=
        Finset.le_sum_of_subadditive f hf0.le hfadd _ _
    _ ≤ ∑ _e ∈ P.support, C_P * (2 * M_A) ^ D_tot := Finset.sum_le_sum fun e he ↦ by
        rw [map_mul, algHom_C, algebraMap_eq, coeff_C_mul]
        refine (hfmul _ _).trans (mul_le_mul (hcoeff e he) ?_ (hfpos _) hCP0)
        exact (coeff_blockSubst_monomial_bound A hf0 hf1 hfpos hfmul
          (κ := 2) (by norm_num) hκadd hM_A hM_ge1 e ν).trans
          (pow_le_pow_right₀ (by linarith) (hdeg e he))
    _ = (P.support.card : ℝ) * C_P * (2 * M_A) ^ D_tot := by
        rw [Finset.sum_const, nsmul_eq_mul]; ring

private lemma ultrametric_sum_le {K ι : Type*} [CommRing K] {f : K → ℝ}
    (hf0 : f 0 = 0) (hfmax : ∀ x y, f (x + y) ≤ max (f x) (f y))
    (s : Finset ι) (g : ι → K) {B : ℝ} (hB0 : 0 ≤ B) (hg : ∀ i ∈ s, f (g i) ≤ B) :
    f (∑ i ∈ s, g i) ≤ B := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa [hf0] using hB0
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (hfmax _ _).trans (max_le (hg a (Finset.mem_insert_self a s))
      (ih fun i hi ↦ hg i (Finset.mem_insert_of_mem hi)))

private lemma coeff_blockSubst_bound_of_ultrametric {K : Type*} [Field K]
    {m : ℕ} (A : Matrix (Fin 2) (Fin 2) K)
    {f : K → ℝ} (hf0 : f 0 = 0) (hf1 : f 1 ≤ 1) (hfpos : ∀ x, 0 ≤ f x)
    (hfmul : ∀ x y, f (x * y) ≤ f x * f y) (hfmax : ∀ x y, f (x + y) ≤ max (f x) (f y))
    {M_A : ℝ} (hM_A : ∀ i j, f (A i j) ≤ M_A) (hM_ge1 : 1 ≤ M_A)
    {D_tot : ℕ} {C_P : ℝ} (hCP0 : 0 ≤ C_P)
    (P : MvPolynomial (Fin m × Fin 2) K)
    (hdeg : ∀ e ∈ P.support, (∑ p, e p) ≤ D_tot)
    (hcoeff : ∀ e ∈ P.support, f (P.coeff e) ≤ C_P)
    (ν : Fin m × Fin 2 →₀ ℕ) :
    f ((blockSubst A P).coeff ν) ≤ C_P * M_A ^ D_tot := by
  classical
  have hP : P = ∑ e ∈ P.support, C (P.coeff e) * monomial e (1 : K) := by
    conv_lhs => rw [P.as_sum]
    exact Finset.sum_congr rfl fun e _ ↦ by rw [C_mul_monomial, mul_one]
  conv_lhs => rw [hP, map_sum, coeff_sum]
  refine ultrametric_sum_le hf0 hfmax P.support _ (by positivity) fun e he ↦ ?_
  rw [map_mul, algHom_C, algebraMap_eq, coeff_C_mul]
  refine (hfmul _ _).trans (mul_le_mul (hcoeff e he) ?_ (hfpos _) hCP0)
  have hb := coeff_blockSubst_monomial_bound A hf0 hf1 hfpos hfmul
    (κ := 1) le_rfl (fun x y ↦ by simpa using hfmax x y) hM_A hM_ge1 e ν
  simpa only [one_mul] using hb.trans (pow_le_pow_right₀ (by simpa using hM_ge1) (hdeg e he))

private lemma hasseDeriv_polyOfVec_coeff_eq {R : Type*} [CommRing R] {m : ℕ}
    (d : Fin m → ℕ) (p : (∀ h : Fin m, Fin (d h + 1)) → R)
    (I ν : Fin m × Fin 2 →₀ ℕ) :
    (hasseDeriv I (polyOfVec d p)).coeff ν =
      (∏ q : Fin m × Fin 2, (Nat.choose (ν q + I q) (I q) : R)) *
        (polyOfVec d p).coeff (ν + I) := by
  classical
  rw [hasseDeriv_coeff]
  congr 1
  rw [Finsupp.prod_of_support_subset _ (Finset.subset_univ _) _ (fun _ _ ↦ by simp)]
  push_cast; rfl

private lemma isMultiHomogeneous_hasseDeriv_sub {R : Type*} [CommRing R] {m : ℕ}
    {d : Fin m → ℕ} {P : MvPolynomial (Fin m × Fin 2) R} (hP : IsMultiHomogeneous d P)
    (I : Fin m × Fin 2 →₀ ℕ) :
    IsMultiHomogeneous (fun h ↦ d h - (I (h, 0) + I (h, 1))) (hasseDeriv I P) := by
  rw [isMultiHomogeneous_iff] at hP ⊢
  intro ν hν h
  rw [hasseDeriv_coeff] at hν
  have hsum := hP (ν + I) (right_ne_zero_of_mul hν) h
  rw [Fin.sum_univ_two] at hsum ⊢
  simp only [Finsupp.coe_add, Pi.add_apply] at hsum
  omega

private lemma eval_smul_block_ne_zero {K : Type*} [Field K] {m : ℕ}
    {e : Fin m → ℕ} {H : MvPolynomial (Fin m × Fin 2) K} (hH : IsMultiHomogeneous e H)
    {x x' : Fin m → Fin 2 → K}
    (hx' : eval (fun p : Fin m × Fin 2 ↦ x' p.1 p.2) H ≠ 0)
    (hcol : ∀ h : Fin m, ∃ α : K, x' h = α • x h) :
    eval (fun p : Fin m × Fin 2 ↦ x p.1 p.2) H ≠ 0 := by
  classical
  choose α hα using hcol
  have he_zero (h : Fin m) (hα0 : α h = 0) : e h = 0 := by
    by_contra he0
    apply hx'
    rw [eval_eq']
    refine Finset.sum_eq_zero fun ν hν ↦ ?_
    have hdeg := (isMultiHomogeneous_iff.mp hH) ν (MvPolynomial.mem_support_iff.mp hν) h
    rw [Fin.sum_univ_two] at hdeg
    have hkill (j : Fin 2) (hj : 0 < ν (h, j)) :
        ∏ p : Fin m × Fin 2, x' p.1 p.2 ^ ν p = 0 := by
      have hzero : (x' h j) ^ ν (h, j) = 0 := by
        rw [hα h, hα0, zero_smul, Pi.zero_apply, zero_pow hj.ne']
      exact zero_dvd_iff.mp (hzero ▸ Finset.dvd_prod_of_mem _ (Finset.mem_univ (h, j)))
    rcases (by omega : 0 < ν (h, 0) ∨ 0 < ν (h, 1)) with h0 | h1 <;>
      simp [hkill _ (by assumption)]
  let β : Fin m → K := fun h ↦ if e h = 0 then 1 else α h
  have heval : eval (fun p : Fin m × Fin 2 ↦ x' p.1 p.2) H =
      (∏ h : Fin m, β h ^ e h) * eval (fun p : Fin m × Fin 2 ↦ x p.1 p.2) H := by
    rw [eval_eq', eval_eq', Finset.mul_sum]
    refine Finset.sum_congr rfl fun ν hν ↦ ?_
    have hprod : (∏ p : Fin m × Fin 2, (x' p.1 p.2) ^ ν p) =
        (∏ h : Fin m, β h ^ e h) * ∏ p : Fin m × Fin 2, (x p.1 p.2) ^ ν p := by
      rw [Fintype.prod_prod_type, Fintype.prod_prod_type, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun h _ ↦ ?_
      have hdeg := (isMultiHomogeneous_iff.mp hH) ν (MvPolynomial.mem_support_iff.mp hν) h
      rw [Fin.sum_univ_two] at hdeg
      rw [Fin.prod_univ_two, Fin.prod_univ_two]
      dsimp only [β]
      split_ifs with he0
      · have h0 : ν (h, 0) = 0 := by omega
        have h1 : ν (h, 1) = 0 := by omega
        simp [he0, h0, h1]
      · rw [hα h, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul, mul_pow, mul_pow,
          ← hdeg, pow_add]
        ring
    rw [hprod]; ring
  rw [heval] at hx'
  exact right_ne_zero_of_mul hx'

private lemma blockSubst_smul_monomial {R : Type*} [CommRing R] {m : ℕ}
    (c : R) (A : Matrix (Fin 2) (Fin 2) R) (e : Fin m × Fin 2 →₀ ℕ) :
    blockSubst (c • A) (monomial e (1 : R)) =
      C (c ^ (∑ p, e p)) * blockSubst A (monomial e (1 : R)) := by
  classical
  have main : ∀ (n : ℕ) (e : Fin m × Fin 2 →₀ ℕ), (∑ p, e p) = n →
      blockSubst (c • A) (monomial e (1 : R)) = C (c ^ n) * blockSubst A (monomial e (1 : R)) := by
    intro n
    induction n with
    | zero =>
      intro e he
      have he0 : e = 0 := by
        ext p; by_contra hp
        have : 0 < ∑ q : Fin m × Fin 2, e q :=
          Finset.sum_pos' (fun _ _ ↦ Nat.zero_le _) ⟨p, Finset.mem_univ p, Nat.pos_of_ne_zero hp⟩
        omega
      subst he0; simp
    | succ n ih =>
      intro e he
      obtain ⟨h, j, e', he'_sum, hmon⟩ := exists_monomial_decomp_of_sum_eq_succ (R := R) he
      have hX : blockSubst (c • A) (X (h, j) : MvPolynomial (Fin m × Fin 2) R) =
          C c * blockSubst A (X (h, j)) := by
        simp only [blockSubst_X, Matrix.smul_apply, smul_eq_mul, map_mul, Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ ↦ by ring
      rw [hmon, map_mul, map_mul, ih e' he'_sum, hX, pow_succ, map_mul]; ring
  exact main (∑ p, e p) e rfl

private lemma finitePlace_eval_le_one_of_int {K : Type*} [Field K] [NumberField K]
    {σ : Type*} [Finite σ] (v : FinitePlace K) (Q : MvPolynomial σ ℤ)
    {x : σ → K} (hx : ∀ s, v (x s) ≤ 1) :
    v (eval x (Q.map (Int.castRingHom K))) ≤ 1 := by
  classical
  have : Fintype σ := Fintype.ofFinite σ
  rw [eval_eq']
  refine ultrametric_sum_le (map_zero _) v.add_le _ _ zero_le_one fun ν _ ↦ ?_
  rw [map_mul, coeff_map, Int.coe_castRingHom]
  have h1 : v ((Q.coeff ν : ℤ) : K) ≤ 1 := by simpa using v.apply_le_one (Q.coeff ν : 𝓞 K)
  have h2 : v (∏ s : σ, x s ^ ν s) ≤ 1 := by
    rw [map_prod]
    exact Finset.prod_le_one₀ (fun _ _ ↦ by positivity) fun s _ ↦
      by rw [map_pow]; exact pow_le_one₀ (by positivity) (hx s)
  exact (mul_le_mul h1 h2 (by positivity) zero_le_one).trans_eq (one_mul 1)

private lemma succ_le_two_pow (n : ℕ) : n + 1 ≤ 2 ^ n := by
  induction n with
  | zero => norm_num
  | succ k ih =>
    have := Nat.one_le_two_pow (n := k)
    calc k + 1 + 1 ≤ 2 ^ k + 2 ^ k := by omega
      _ = 2 ^ (k + 1) := by ring

end PolyHelpers

/-! ## Section 2: The Two-Variable Subspace Theorem -/

section SubspaceProofHelpers

private lemma dual_pair_matrix_inv {K : Type*} [Field K]
    (f : Fin 2 → Dual K (Fin 2 → K)) (hf : LinearIndependent K f) :
    let A : Matrix (Fin 2) (Fin 2) K := Matrix.of fun i j ↦ f i (Pi.single j 1)
    IsUnit A.det ∧
      (∀ x : Fin 2 → K, ∀ i : Fin 2, (A *ᵥ x) i = f i x) ∧
      (∀ x : Fin 2 → K, ∀ j : Fin 2, (A⁻¹ *ᵥ (fun i ↦ f i x)) j = x j) := by
  intro A
  have hmul (x : Fin 2 → K) (i : Fin 2) : (A *ᵥ x) i = f i x := by
    rw [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    conv_rhs => rw [show x = x 0 • Pi.single 0 1 + x 1 • Pi.single 1 1 by
      ext j; fin_cases j <;> simp, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
    simp only [A, Matrix.of_apply]; ring
  have hinj (x : Fin 2 → K) (hfx : ∀ i : Fin 2, f i x = 0) : x = 0 := by
    have hspan : Submodule.span K (Set.range f) = ⊤ :=
      Submodule.eq_top_of_finrank_eq (by rw [finrank_span_eq_card hf]; simp)
    have hall : ∀ g ∈ Submodule.span K (Set.range f), g x = 0 := fun g hg ↦ by
      induction hg using Submodule.span_induction with
      | mem _ hg' => rcases hg' with ⟨i, rfl⟩; exact hfx i
      | zero => simp
      | add _ _ _ _ h₁ h₂ => simp [h₁, h₂]
      | smul _ _ _ hg' => simp [hg']
    ext j; exact hall (LinearMap.proj j) (by rw [hspan]; trivial)
  have hisUnit : IsUnit A.det := isUnit_iff_ne_zero.mpr fun hdet ↦ by
    rw [Matrix.det_fin_two] at hdet
    by_cases hrow0 : A 0 0 = 0 ∧ A 0 1 = 0
    · exact hf.ne_zero 0 (LinearMap.ext fun x ↦ by
        rw [← hmul x 0, Matrix.mulVec, dotProduct, Fin.sum_univ_two, hrow0.1, hrow0.2]; simp)
    · refine absurd (hinj ![A 0 1, -(A 0 0)] fun i ↦ ?_) fun h ↦
        hrow0 ⟨by simpa using congrFun h 1, by simpa using congrFun h 0⟩
      rw [← hmul _ i, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      fin_cases i
      · simp; ring
      · simp; linear_combination -hdet
  refine ⟨hisUnit, hmul, fun x j ↦ ?_⟩
  rw [show (fun i ↦ f i x) = A *ᵥ x from funext fun i ↦ (hmul x i).symm,
    Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul A hisUnit, Matrix.one_mulVec]

private lemma exists_denom_clear_matrices {K : Type*} [Field K] [NumberField K]
    {V : Type*} [Fintype V] (M : V → Matrix (Fin 2) (Fin 2) K) :
    ∃ (d₀ : 𝓞 K) (M_O : V → Matrix (Fin 2) (Fin 2) (𝓞 K)),
      d₀ ≠ 0 ∧ ∀ v i j, (d₀ : K) * M v i j = ((M_O v i j : 𝓞 K) : K) := by
  classical
  have hfrac (c : K) : ∃ (n d : 𝓞 K), d ≠ 0 ∧ (d : K) * c = (n : K) := by
    obtain ⟨⟨n, d, hd⟩, hnd⟩ := IsLocalization.surj (nonZeroDivisors (𝓞 K)) c
    exact ⟨n, d, mem_nonZeroDivisors_iff_ne_zero.mp hd, by
      rwa [RingOfIntegers.coe_eq_algebraMap, RingOfIntegers.coe_eq_algebraMap, mul_comm]⟩
  choose n d hd0 hnd using fun q : V × Fin 2 × Fin 2 ↦ hfrac (M q.1 q.2.1 q.2.2)
  let d₀ : 𝓞 K := ∏ q : V × Fin 2 × Fin 2, d q
  let rest (q : V × Fin 2 × Fin 2) : 𝓞 K := ∏ q' ∈ Finset.univ.erase q, d q'
  refine ⟨d₀, fun v i j ↦ rest (v, i, j) * n (v, i, j),
    Finset.prod_ne_zero_iff.mpr fun q _ ↦ hd0 q, fun v i j ↦ ?_⟩
  rw [show d₀ = rest (v, i, j) * d (v, i, j) from
    (Finset.prod_erase_mul Finset.univ _ (Finset.mem_univ _)).symm]
  push_cast; rw [mul_assoc, hnd (v, i, j)]

private lemma sum_mul_log_Q_bound {m : ℕ} (c : ℝ) {D m_real γ Δ : ℝ}
    {d : Fin m → ℕ} {Q N : Fin m → ℝ}
    (hD0 : 0 ≤ D) (hm_eq : m_real = m) (hd_pos : ∀ h, (0 : ℝ) < d h)
    (hQ_low : ∀ h, (1 - γ) * D ≤ (d h : ℝ) * Q h) (hQ_high : ∀ h, (d h : ℝ) * Q h ≤ D)
    (hN0 : ∀ h, 0 ≤ N h) (hN_low : m_real / 2 - Δ ≤ ∑ h, N h / d h)
    (hN_high : ∑ h, N h / d h ≤ m_real / 2 + Δ) (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) (hΔ0 : 0 ≤ Δ) :
    c * ∑ h, N h * Q h ≤ c * (m_real * D / 2) + |c| * D * (γ * m_real / 2 + Δ) := by
  have hS_high : ∑ h, N h * Q h ≤ D * (m_real / 2 + Δ) := calc
    ∑ h, N h * Q h = ∑ h, (N h / d h) * ((d h : ℝ) * Q h) :=
        Finset.sum_congr rfl fun h _ ↦ by have := (hd_pos h).ne'; field_simp
    _ ≤ ∑ h, (N h / d h) * D := Finset.sum_le_sum fun h _ ↦
        mul_le_mul_of_nonneg_left (hQ_high h) (div_nonneg (hN0 h) (hd_pos h).le)
    _ = D * ∑ h, N h / d h := by rw [← Finset.sum_mul, mul_comm]
    _ ≤ D * (m_real / 2 + Δ) := mul_le_mul_of_nonneg_left hN_high hD0
  have hS_low : D * (m_real / 2 - Δ - γ * m_real / 2) ≤ ∑ h, N h * Q h := by
    have hlow1 : (1 - γ) * D * (m_real / 2 - Δ) ≤ ∑ h, N h * Q h := calc
      (1 - γ) * D * (m_real / 2 - Δ)
          ≤ (1 - γ) * D * ∑ h, N h / d h := mul_le_mul_of_nonneg_left hN_low (mul_nonneg (sub_nonneg.mpr hγ1) hD0)
      _ = ∑ h, (N h / d h) * ((1 - γ) * D) := by rw [← Finset.sum_mul, mul_comm]
      _ ≤ ∑ h, (N h / d h) * ((d h : ℝ) * Q h) := Finset.sum_le_sum fun h _ ↦
          mul_le_mul_of_nonneg_left (hQ_low h) (div_nonneg (hN0 h) (hd_pos h).le)
      _ = ∑ h, N h * Q h := Finset.sum_congr rfl fun h _ ↦ by have := (hd_pos h).ne'; field_simp
    have hneg : 0 ≤ D * γ * Δ := mul_nonneg (mul_nonneg hD0 hγ0) hΔ0
    linarith
  rcases le_total 0 c with hc | hc
  · rw [abs_of_nonneg hc]
    have : 0 ≤ c * D * (γ * m_real / 2) := by
      have hm0 : 0 ≤ m_real := hm_eq ▸ Nat.cast_nonneg m; positivity
    linarith [mul_le_mul_of_nonneg_left hS_high hc]
  · rw [abs_of_nonpos hc]
    linarith [mul_le_mul_of_nonpos_left hS_low hc]

private lemma blockSubst_hasseDeriv_weight_bounds {K : Type*} [Field K] {m : ℕ}
    {d : Fin m → ℕ} (hd : ∀ h, 0 < d h) {A : Matrix (Fin 2) (Fin 2) K} (hA : IsUnit A.det)
    {P : MvPolynomial (Fin m × Fin 2) K} (hP : IsMultiHomogeneous d P)
    {θ δ : ℝ}
    (hvan : ∀ i : Fin 2, ∀ N : Fin m × Fin 2 →₀ ℕ,
      ∑ h : Fin m, (N (h, i) : ℝ) / d h < θ → (blockSubst A⁻¹ P).coeff N = 0)
    {I : Fin m × Fin 2 →₀ ℕ} (hI : ∑ h : Fin m, ((I (h, 0) + I (h, 1) : ℕ) : ℝ) / d h ≤ δ)
    {N : Fin m × Fin 2 →₀ ℕ} (hN : N ∈ (blockSubst A⁻¹ (hasseDeriv I P)).support) :
    (∀ h, N (h, 0) + N (h, 1) ≤ d h) ∧
      ∀ i : Fin 2,
        θ - δ ≤ ∑ h : Fin m, (N (h, i) : ℝ) / d h ∧
        ∑ h : Fin m, (N (h, i) : ℝ) / d h ≤ (m : ℝ) - (θ - δ) := by
  have hBH_hom := (isMultiHomogeneous_hasseDeriv_sub hP I).blockSubst A⁻¹
  have hsum_h (h : Fin m) : N (h, 0) + N (h, 1) = d h - (I (h, 0) + I (h, 1)) := by
    have := (isMultiHomogeneous_iff.mp hBH_hom) N (MvPolynomial.mem_support_iff.mp hN) h
    rwa [Fin.sum_univ_two] at this
  refine ⟨fun h ↦ by have := hsum_h h; omega, fun i ↦ ?_⟩
  have hlow (j : Fin 2) : θ - δ ≤ ∑ h : Fin m, (N (h, j) : ℝ) / d h := by
    by_contra hlt; push Not at hlt
    have hlt' : ∑ h : Fin m, (N (h, j) : ℝ) / d h <
        θ - ∑ h : Fin m, ((∑ l : Fin 2, I (h, l) : ℕ) : ℝ) / d h :=
      lt_of_lt_of_le hlt (sub_le_sub_left (by simpa [Fin.sum_univ_two, Nat.cast_add] using hI) θ)
    exact MvPolynomial.mem_support_iff.mp hN
      (coeff_blockSubst_hasseDeriv_eq_zero (i := j) hA (hvan j) (I := I) (J := N) hlt')
  refine ⟨hlow i, ?_⟩
  let j : Fin 2 := if i = 0 then 1 else 0
  have hsum_both : ∑ h : Fin m, (N (h, i) : ℝ) / d h + ∑ h : Fin m, (N (h, j) : ℝ) / d h ≤ m := by
    rw [← Finset.sum_add_distrib]
    calc ∑ h : Fin m, ((N (h, i) : ℝ) / d h + (N (h, j) : ℝ) / d h)
        = ∑ h : Fin m, ((N (h, 0) + N (h, 1) : ℕ) : ℝ) / d h :=
          Finset.sum_congr rfl fun h _ ↦ by fin_cases i <;> simp [j, add_div, add_comm]
      _ ≤ ∑ _h : Fin m, (1 : ℝ) := Finset.sum_le_sum fun h _ ↦ by
          rw [div_le_one (Nat.cast_pos.mpr (hd h))]
          exact_mod_cast (by have := hsum_h h; omega : N (h, 0) + N (h, 1) ≤ d h)
      _ = m := by simp
  linarith [hlow j]

private lemma exists_m_and_Dmin {r_sys : ℕ} (hr : 0 < r_sys) {η : ℝ}
    (hη_pos : 0 < η) (hη_le : η ≤ 1 / 8) :
    ∃ (m D_min : ℕ), 2 ≤ m ∧ 0 < D_min ∧
      ∀ d : Fin m → ℕ, (∀ h, D_min ≤ d h) →
        r_sys * { I : ∀ h : Fin m, Fin (d h + 1) |
          ∑ h : Fin m, (I h : ℝ) / d h < (1 / 2 - η) * m }.ncard < ∏ h : Fin m, (d h + 1) := by
  let m : ℕ := max 2 (Nat.ceil ((r_sys : ℝ) / (6 * η ^ 2)) + 1)
  have hm2 : 2 ≤ m := le_max_left _ _
  have hm_big : (r_sys : ℝ) < 6 * (m : ℝ) * η ^ 2 := by
    have h1 := Nat.le_ceil ((r_sys : ℝ) / (6 * η ^ 2))
    have h2 : (Nat.ceil ((r_sys : ℝ) / (6 * η ^ 2)) : ℝ) + 1 ≤ m := by exact_mod_cast le_max_right 2 _
    have hm_gt : (r_sys : ℝ) / (6 * η ^ 2) < m := by linarith
    nlinarith [(div_lt_iff₀ (by positivity : 0 < 6 * η ^ 2)).mp hm_gt]
  have hvol_lt : (r_sys : ℝ) * simplexVolume m ((1 / 2 - η) * m) < 1 := by
    have hexp : Real.exp (-(6 * (m : ℝ) * η ^ 2)) < (r_sys : ℝ)⁻¹ := by
      rw [Real.exp_neg]
      have hlt : (r_sys : ℝ) < Real.exp (6 * (m : ℝ) * η ^ 2) := by
        linarith [Real.add_one_le_exp (6 * (m : ℝ) * η ^ 2)]
      exact (inv_lt_inv₀ (Real.exp_pos _) (Nat.cast_pos.mpr hr)).mpr hlt
    calc (r_sys : ℝ) * simplexVolume m ((1 / 2 - η) * m)
        ≤ (r_sys : ℝ) * Real.exp (-(6 * (m : ℝ) * η ^ 2)) :=
          mul_le_mul_of_nonneg_left (simplexVolume_le_exp_neg m hη_pos.le) (Nat.cast_nonneg _)
      _ < (r_sys : ℝ) * (r_sys : ℝ)⁻¹ := mul_lt_mul_of_pos_left hexp (Nat.cast_pos.mpr hr)
      _ = 1 := mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hr.ne')
  obtain ⟨D_min, hD_pos, hD⟩ := exists_bound_sum_ncard_lt_prod r_sys
    (fun _ : Unit ↦ (1 / 2 - η) * m) (fun _ ↦ by
      have hm0 : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
      have hsub : 0 < 1 / 2 - η := by linarith
      positivity) (by simpa using hvol_lt)
  exact ⟨m, D_min, hm2, hD_pos, fun d hd ↦ by simpa using hD d hd⟩

private lemma exists_siegel_poly_on_blocks {K : Type*} [Field K] [NumberField K]
    {m : ℕ} {d : Fin m → ℕ} (_hd : ∀ h, 0 < d h)
    {V_all : Type*} [Fintype V_all]
    (A_inv : V_all → Matrix (Fin 2) (Fin 2) K)
    (d₀ : 𝓞 K) (hd₀ : d₀ ≠ 0)
    (M_O : V_all → Matrix (Fin 2) (Fin 2) (𝓞 K))
    (hM_O : ∀ v i j, (d₀ : K) * A_inv v i j = ((M_O v i j : 𝓞 K) : K))
    {M_house : ℝ} (hM_ge1 : 1 ≤ M_house)
    (hM_bound : ∀ v i j, NumberField.house ((M_O v i j : 𝓞 K) : K) ≤ M_house)
    {θ : ℝ}
    (hcount : 4 * Fintype.card V_all * finrank ℚ K *
        { I : ∀ h : Fin m, Fin (d h + 1) |
          ∑ h : Fin m, (I h : ℝ) / d h < θ }.ncard < ∏ h : Fin m, (d h + 1)) :
    ∃ p : (∀ h : Fin m, Fin (d h + 1)) → ℤ,
      p ≠ 0 ∧
      (∀ k, |(p k : ℝ)| ≤
        3 * (Fintype.card (∀ h : Fin m, Fin (d h + 1)) : ℝ) * (2 * M_house) ^ (∑ h, d h)) ∧
      (∀ (v : V_all) (i : Fin 2) (N : Fin m × Fin 2 →₀ ℕ),
        ∑ h : Fin m, (N (h, i) : ℝ) / d h < θ →
        (blockSubst (A_inv v) (polyOfVec d fun k ↦ (p k : K))).coeff N = 0) := by
  classical
  let β := ∀ h : Fin m, Fin (d h + 1)
  let α := { q : V_all × Fin 2 × β //
    ∑ h : Fin m, ((monomialOf d q.2.2 (h, q.2.1) : ℕ) : ℝ) / d h < θ }
  let mat : Matrix α β (𝓞 K) := Matrix.of fun q k ↦
    (blockSubst (M_O q.1.1) (monomial (monomialOf d k) (1 : 𝓞 K))).coeff (monomialOf d q.1.2.2)
  let A_bound : ℝ := (2 * M_house) ^ (∑ h : Fin m, d h)
  have hA_ge1 : 1 ≤ A_bound := one_le_pow₀ (by linarith)
  have hcard_α : Fintype.card α =
      2 * Fintype.card V_all * { I : β | ∑ h : Fin m, (I h : ℝ) / d h < θ }.ncard := by
    have hcard_i (i : Fin 2) :
        (Finset.univ.filter fun k : β ↦
          ∑ h : Fin m, ((monomialOf d k (h, i) : ℕ) : ℝ) / d h < θ).card =
        { I : β | ∑ h : Fin m, (I h : ℝ) / d h < θ }.ncard := by
      rw [← Set.ncard_coe_finset]
      fin_cases i
      · congr 1; ext k; simp [monomialOf_apply_zero]
      · rw [Set.ncard_coe_finset, show { I : β | ∑ h : Fin m, (I h : ℝ) / d h < θ }.ncard =
            (Finset.univ.filter fun I : β ↦ ∑ h : Fin m, (I h : ℝ) / d h < θ).card by
          rw [← Set.ncard_coe_finset]; congr 1; ext k; simp]
        refine Finset.card_bij (fun k _ h ↦ Fin.rev (k h)) ?_ ?_ ?_
        · intro k hk
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
          refine lt_of_eq_of_lt (Finset.sum_congr rfl fun h _ ↦ ?_) hk
          have hlt : (k h : ℕ) ≤ d h := Nat.lt_succ_iff.mp (k h).isLt
          change ((k h).rev : ℝ) / (d h : ℝ) = ((monomialOf d k (h, 1) : ℕ) : ℝ) / (d h : ℝ)
          rw [monomialOf_apply_one, Fin.val_rev]; congr 2; omega
        · intro _ _ _ _ h12; exact funext fun h ↦ Fin.rev_inj.mp (congrFun h12 h)
        · intro k hk
          refine ⟨fun h ↦ Fin.rev (k h), ?_, funext fun h ↦ Fin.rev_rev (k h)⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
          refine lt_of_eq_of_lt (Finset.sum_congr rfl fun h _ ↦ ?_) hk
          have hlt : (k h : ℕ) ≤ d h := Nat.lt_succ_iff.mp (k h).isLt
          change ((monomialOf d (fun h ↦ Fin.rev (k h)) (h, 1) : ℕ) : ℝ) / (d h : ℝ) = _
          rw [monomialOf_apply_one, Fin.val_rev]; congr 2; omega
    rw [Fintype.card_subtype]
    have hfib : (Finset.univ.filter fun q : V_all × Fin 2 × β ↦
          ∑ h : Fin m, ((monomialOf d q.2.2 (h, q.2.1) : ℕ) : ℝ) / d h < θ).card =
        ((Finset.univ : Finset V_all).sigma fun _ ↦
          (Finset.univ : Finset (Fin 2)).sigma fun i ↦
            Finset.univ.filter fun k : β ↦
              ∑ h : Fin m, ((monomialOf d k (h, i) : ℕ) : ℝ) / d h < θ).card :=
      Finset.card_bij (fun q _ ↦ ⟨q.1, q.2.1, q.2.2⟩)
        (fun _ hk ↦ by simp_all) (by rintro ⟨_,_,_⟩ _ ⟨_,_,_⟩ _ h; cases h; rfl)
        (by rintro ⟨v, i, k⟩ hk; simp only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_filter,
          true_and] at hk; exact ⟨(v, i, k), by simp [hk], rfl⟩)
    rw [hfib, Finset.card_sigma]
    simp only [Finset.card_sigma, hcard_i, Finset.sum_const, Finset.card_univ, smul_eq_mul,
      Fintype.card_fin]
    ring
  have hcard_β : Fintype.card β = ∏ h : Fin m, (d h + 1) := by simp [β, Fintype.card_pi]
  have hlt_half : 2 * (finrank ℚ K * Fintype.card α) < Fintype.card β := by
    rw [hcard_α, hcard_β]; linarith
  have hlt : finrank ℚ K * Fintype.card α < Fintype.card β := by omega
  have hmap_coeff (v : V_all) (k k_row : β) :
      ((blockSubst (M_O v) (monomial (monomialOf d k) (1 : 𝓞 K))).coeff (monomialOf d k_row) : K) =
        (blockSubst (fun i j ↦ ((M_O v i j : 𝓞 K) : K))
          (monomial (monomialOf d k) (1 : K))).coeff (monomialOf d k_row) := by
    rw [RingOfIntegers.coe_eq_algebraMap, ← coeff_map, map_blockSubst, map_monomial, map_one]; rfl
  have hmat_house (q : α) (k : β) : NumberField.house ((mat q k : 𝓞 K) : K) ≤ A_bound := by
    dsimp only [mat, Matrix.of_apply, A_bound]
    rw [hmap_coeff]
    have hκadd (x y : K) : NumberField.house (x + y) ≤ 2 * max (NumberField.house x) (NumberField.house y) :=
      (NumberField.house_add_le x y).trans (by
        linarith [le_max_left (NumberField.house x) (NumberField.house y),
          le_max_right (NumberField.house x) (NumberField.house y)])
    have hb := coeff_blockSubst_monomial_bound
      (fun i j ↦ ((M_O q.1.1 i j : 𝓞 K) : K)) (by simpa using NumberField.house_intCast (K := K) 0)
      (by simpa using (NumberField.house_intCast (K := K) 1).le) NumberField.house_nonneg
      NumberField.house_mul_le (κ := 2) (by norm_num) hκadd (hM_bound q.1.1) hM_ge1
      (monomialOf d k) (monomialOf d q.1.2.2)
    rwa [monomialOf_sum_eq] at hb
  obtain ⟨p, hp0, hmat_p, hp_bound⟩ :=
    NumberField.exists_ne_zero_int_vec_abs_le_of_house_le mat hA_ge1 hlt hmat_house
  refine ⟨p, hp0, fun k ↦ ?_, fun v i N hN ↦ ?_⟩
  · have hbase : 1 ≤ 3 * (Fintype.card β : ℝ) * A_bound := by
      have : (1 : ℝ) ≤ Fintype.card β := by exact_mod_cast Fintype.card_pos (α := β)
      nlinarith
    have hexp_le : (finrank ℚ K * Fintype.card α : ℝ) / (Fintype.card β - finrank ℚ K * Fintype.card α) ≤ 1 := by
      have hnum : (finrank ℚ K * Fintype.card α : ℝ) ≤ (Fintype.card β : ℝ) - finrank ℚ K * Fintype.card α := by
        have : (2 : ℝ) * (finrank ℚ K * Fintype.card α : ℝ) ≤ Fintype.card β := by exact_mod_cast hlt_half.le
        linarith
      have hden : (0 : ℝ) < (Fintype.card β : ℝ) - finrank ℚ K * Fintype.card α := by
        have : (finrank ℚ K * Fintype.card α : ℝ) < (Fintype.card β : ℝ) := by exact_mod_cast hlt
        linarith
      exact (div_le_one hden).mpr hnum
    exact (hp_bound k).trans ((Real.rpow_le_rpow_of_exponent_le hbase hexp_le).trans_eq (Real.rpow_one _))
  · by_cases hN_mem : ∃ k_row : β, monomialOf d k_row = N
    · obtain ⟨k_row, rfl⟩ := hN_mem
      have hrow_zero : ∑ k : β, (mat ⟨(v, i, k_row), hN⟩ k : 𝓞 K) * (p k : 𝓞 K) = 0 := by
        simpa [Matrix.mulVec, dotProduct] using congrFun hmat_p ⟨(v, i, k_row), hN⟩
      have hrowK : ∑ k : β, ((mat ⟨(v, i, k_row), hN⟩ k : 𝓞 K) : K) * (p k : K) = 0 := by
        simpa [map_sum, map_mul, RingOfIntegers.coe_eq_algebraMap] using congrArg (algebraMap (𝓞 K) K) hrow_zero
      have hM_O_eq : (d₀ : K) • A_inv v = Matrix.of fun i j ↦ ((M_O v i j : 𝓞 K) : K) := by
        ext i j; simp [hM_O v i j]
      have hpoly : polyOfVec d (fun k ↦ (p k : K)) =
          ∑ k : β, C (p k : K) * monomial (monomialOf d k) (1 : K) :=
        Finset.sum_congr rfl fun _ _ ↦ by rw [C_mul_monomial, mul_one]
      have hK_zero : ((d₀ : K) ^ (∑ h : Fin m, d h)) *
          (blockSubst (A_inv v) (polyOfVec d fun k ↦ (p k : K))).coeff (monomialOf d k_row) = 0 := by
        rw [hpoly, map_sum, coeff_sum, Finset.mul_sum, ← hrowK]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [map_mul, algHom_C, algebraMap_eq, coeff_C_mul]
        have hs := congrArg (fun f : MvPolynomial (Fin m × Fin 2) K ↦ f.coeff (monomialOf d k_row))
          (blockSubst_smul_monomial (d₀ : K) (A_inv v) (monomialOf d k))
        rw [monomialOf_sum_eq, coeff_C_mul] at hs
        rw [mul_left_comm, ← hs, hM_O_eq, show (Matrix.of fun i j ↦ ((M_O v i j : 𝓞 K) : K)) =
          (fun i j ↦ ((M_O v i j : 𝓞 K) : K)) from rfl, ← hmap_coeff v k k_row, mul_comm]
        rfl
      exact (mul_eq_zero.mp hK_zero).resolve_left (pow_ne_zero _ (RingOfIntegers.coe_ne_zero_iff.mpr hd₀))
    · have hhom := (isMultiHomogeneous_polyOfVec d fun k ↦ (p k : K)).blockSubst (A_inv v)
      by_contra hc0
      exact hN_mem (exists_monomialOf_of_block_sum fun h ↦ by
        simpa [Fin.sum_univ_two] using (isMultiHomogeneous_iff.mp hhom) N hc0 h)

private lemma finite_projectivization_mulHeight_le {K : Type*} [Field K] [NumberField K] (B : ℝ) :
    { p : Projectivization K (Fin 2 → K) | Height.mulHeight p.rep ≤ B }.Finite := by
  classical
  have hfinK : { r : K | Height.mulHeight₁ r ≤ B }.Finite :=
    Northcott.finite_le (h := Height.mulHeight₁ (K := K)) B
  let f : Projectivization K (Fin 2 → K) → Option K := fun p ↦
    if p.rep 1 = 0 then none else some (p.rep 0 / p.rep 1)
  have hf_inj : Function.Injective f := fun p₁ p₂ h ↦ by
    by_cases h1 : p₁.rep 1 = 0 <;> by_cases h2 : p₂.rep 1 = 0 <;> simp [f, h1, h2] at h
    · have mk_inf (p : Projectivization K (Fin 2 → K)) (hp1 : p.rep 1 = 0) :
          p = Projectivization.mk K ![1, 0] (fun h0 ↦ by simpa using congrFun h0 0) := by
        rw [← Projectivization.mk_rep p, Projectivization.mk_eq_mk_iff]
        have hp0 : p.rep 0 ≠ 0 := fun h0 ↦ p.rep_ne_zero (funext fun i ↦ by fin_cases i <;> simp [h0, hp1])
        exact ⟨Units.mk0 (p.rep 0) hp0, funext fun i ↦ by fin_cases i <;> simp [hp1]⟩
      rw [mk_inf p₁ h1, mk_inf p₂ h2]
    · rw [← Projectivization.mk_rep p₁, ← Projectivization.mk_rep p₂, Projectivization.mk_eq_mk_iff]
      refine ⟨Units.mk0 (p₁.rep 1 / p₂.rep 1) (div_ne_zero h1 h2), funext fun i ↦ ?_⟩
      fin_cases i
      · simp only [Units.smul_mk0, Pi.smul_apply, smul_eq_mul]
        have hcr := (div_eq_div_iff h1 h2).mp h
        change (p₁.rep 1 / p₂.rep 1) * p₂.rep 0 = p₁.rep 0
        field_simp [h2]; linear_combination hcr.symm
      · simp [div_mul_cancel₀ _ h2]
  have himg : (f '' { p : Projectivization K (Fin 2 → K) | Height.mulHeight p.rep ≤ B }) ⊆
      insert none (some '' { r : K | Height.mulHeight₁ r ≤ B }) := by
    rintro _ ⟨p, hp, rfl⟩; dsimp only [f]; split_ifs with h1
    · exact Set.mem_insert _ _
    · exact Set.mem_insert_of_mem _
        ⟨p.rep 0 / p.rep 1, (Height.mulHeight₁_div_le_mulHeight p.rep 0 1).trans hp, rfl⟩
  exact ((((hfinK.image some).insert none).subset himg).preimage hf_inj.injOn).subset
    (Set.subset_preimage_image f _)

end SubspaceProofHelpers

private lemma card_pi_fin_le_two_pow {m : ℕ} (d : Fin m → ℕ) :
    (Fintype.card (∀ h : Fin m, Fin (d h + 1)) : ℝ) ≤ 2 ^ (∑ h : Fin m, d h) := by
  rw [Fintype.card_pi]; simp_rw [Fintype.card_fin]
  rw [Nat.cast_prod, ← Finset.prod_pow_eq_pow_sum]
  exact Finset.prod_le_prod₀ (fun _ _ ↦ by positivity) fun h _ ↦
    by exact_mod_cast succ_le_two_pow (d h)

private lemma subspace_two_var_local_eval_bound {K : Type*} [Field K] [NumberField K]
    (S₀ : Finset (FinitePlace K)) (L' : AbsoluteValue K ℝ → Fin 2 → Dual K (Fin 2 → K))
    (c : AbsoluteValue K ℝ → Fin 2 → ℝ)
    {m : ℕ} (d : Fin m → ℕ) (hd_pos : ∀ h : Fin m, 0 < d h)
    (L_of : (InfinitePlace K ⊕ { v : FinitePlace K // v ∈ S₀ }) → Fin 2 → Dual K (Fin 2 → K))
    (hL_of_def : ∀ v, L_of v = L' (Sum.elim (fun w : InfinitePlace K ↦ w.1)
      (fun w : { w : FinitePlace K // w ∈ S₀ } ↦ w.1.1) v))
    (hL_of_LI : ∀ v, LinearIndependent K (L_of v))
    (A : (InfinitePlace K ⊕ { v : FinitePlace K // v ∈ S₀ }) → Matrix (Fin 2) (Fin 2) K)
    (hA_def : ∀ v, A v = Matrix.of fun i j ↦ L_of v i (Pi.single j 1))
    (hA_unit : ∀ v, IsUnit (A v).det)
    (A_inv : (InfinitePlace K ⊕ { v : FinitePlace K // v ∈ S₀ }) → Matrix (Fin 2) (Fin 2) K)
    (hA_inv_eq : ∀ v, A_inv v = (A v)⁻¹)
    (M_house M_place : ℝ) (hM_house_ge1 : 1 ≤ M_house) (hM_place_ge1 : 1 ≤ M_place)
    (hM_place_bound : ∀ v i j,
      (Sum.elim (fun w : InfinitePlace K ↦ w.1) (fun w : { w : FinitePlace K // w ∈ S₀ } ↦ w.1.1) v)
        (A_inv v i j) ≤ M_place)
    (γ η θ δ D Δ : ℝ) (hγ_pos : 0 < γ) (hγ_le : γ ≤ 1 / 4) (hD_pos : 0 < D)
    (hΔ_nonneg : 0 ≤ Δ) (hθ_eq : θ = (1 / 2 - η) * m) (hΔ_eq : Δ = η * m + δ)
    (Q : Fin m → ℝ) (hQ_pos : ∀ h, 0 < Q h)
    (hd_log_low : ∀ h, (1 - γ) * D ≤ (d h : ℝ) * Real.log (Q h))
    (hd_log_high : ∀ h, (d h : ℝ) * Real.log (Q h) ≤ D)
    (x : Fin m → Fin 2 → K) (hx_dom : ∀ h, x h ∈ approxDomain S₀ L' c (Q h))
    (p : (∀ h : Fin m, Fin (d h + 1)) → ℤ)
    (hp_bound : ∀ k, |(p k : ℝ)| ≤ 3 * (Fintype.card (∀ h : Fin m, Fin (d h + 1)) : ℝ) *
      (2 * M_house) ^ (∑ h : Fin m, d h))
    (P_int : MvPolynomial (Fin m × Fin 2) ℤ) (hP_int : P_int = polyOfVec d p)
    (P : MvPolynomial (Fin m × Fin 2) K) (hP_map : P_int.map (Int.castRingHom K) = P)
    (hP_hom : IsMultiHomogeneous d P)
    (hP_van : ∀ v (i : Fin 2) (N : Fin m × Fin 2 →₀ ℕ),
      ∑ h : Fin m, (N (h, i) : ℝ) / d h < θ → (blockSubst (A_inv v) P).coeff N = 0)
    (I : Fin m × Fin 2 →₀ ℕ)
    (hI_le_δ : ∑ h : Fin m, ((I (h, 0) + I (h, 1) : ℕ) : ℝ) / d h ≤ δ)
    (H : MvPolynomial (Fin m × Fin 2) K) (hH_eq : H = hasseDeriv I P)
    (hH_hom : IsMultiHomogeneous (fun h ↦ d h - (I (h, 0) + I (h, 1))) H)
    (v : InfinitePlace K ⊕ { v : FinitePlace K // v ∈ S₀ }) :
    (Sum.elim (fun w : InfinitePlace K ↦ w.1) (fun w : { w : FinitePlace K // w ∈ S₀ } ↦ w.1.1) v)
      (eval (fun p : Fin m × Fin 2 ↦ x p.1 p.2) H) ≤
      (if v.isLeft then 3 * (64 * M_house * M_place) ^ (∑ h : Fin m, d h)
        else M_place ^ (∑ h : Fin m, d h)) *
        Real.exp ((∑ i : Fin 2, c (Sum.elim (fun w : InfinitePlace K ↦ w.1)
            (fun w : { w : FinitePlace K // w ∈ S₀ } ↦ w.1.1) v) i) * (m * D / 2) +
          (∑ i : Fin 2, |c (Sum.elim (fun w : InfinitePlace K ↦ w.1)
            (fun w : { w : FinitePlace K // w ∈ S₀ } ↦ w.1.1) v) i|) * D * (γ * m / 2 + Δ)) := by
  classical
  let abvOf : (InfinitePlace K ⊕ { v : FinitePlace K // v ∈ S₀ }) → AbsoluteValue K ℝ :=
    Sum.elim (fun w ↦ w.1) (fun w ↦ w.1.1)
  change abvOf v (eval (fun p : Fin m × Fin 2 ↦ x p.1 p.2) H) ≤ _
  let u_v : Fin m × Fin 2 → K := fun p ↦ L_of v p.2 (x p.1)
  have hz_eq : eval (fun p : Fin m × Fin 2 ↦ x p.1 p.2) H = eval u_v (blockSubst (A_inv v) H) := by
    rw [eval_blockSubst]
    refine congrArg (fun f ↦ eval f H) (funext fun ⟨h, j⟩ ↦ ?_)
    symm; rw [hA_inv_eq v, hA_def v]
    exact (dual_pair_matrix_inv (L_of v) (hL_of_LI v)).2.2 (x h) j
  rw [hz_eq, eval_eq']
  have hu_bound (h : Fin m) (i : Fin 2) : abvOf v (u_v (h, i)) ≤ (Q h) ^ (c (abvOf v) i) := by
    dsimp only [u_v]; rw [hL_of_def v]
    rcases v with w | ⟨u, hu⟩
    · exact (mem_approxDomain.mp (hx_dom h)).1 w i
    · exact (mem_approxDomain.mp (hx_dom h)).2.1 u hu i
  have hmon_bound (N : Fin m × Fin 2 →₀ ℕ) (hN : N ∈ (blockSubst (A_inv v) H).support) :
      abvOf v (∏ q : Fin m × Fin 2, u_v q ^ N q) ≤
        Real.exp ((∑ i : Fin 2, c (abvOf v) i) * (m * D / 2) +
          (∑ i : Fin 2, |c (abvOf v) i|) * D * (γ * m / 2 + Δ)) := by
    have hPv := hP_van v
    simp_rw [hA_inv_eq v] at hPv hN
    rw [hH_eq] at hN
    have hwb := blockSubst_hasseDeriv_weight_bounds hd_pos (hA_unit v) hP_hom hPv hI_le_δ hN
    rw [map_prod, Fintype.prod_prod_type, Finset.prod_comm]
    simp_rw [map_pow]
    have hprod_le : ∏ i : Fin 2, ∏ h : Fin m, abvOf v (u_v (h, i)) ^ N (h, i) ≤
        Real.exp (∑ i : Fin 2, c (abvOf v) i * ∑ h : Fin m, (N (h, i) : ℝ) * Real.log (Q h)) := calc
      ∏ i : Fin 2, ∏ h : Fin m, abvOf v (u_v (h, i)) ^ N (h, i)
          ≤ ∏ i : Fin 2, ∏ h : Fin m, ((Q h) ^ (c (abvOf v) i)) ^ N (h, i) :=
            Finset.prod_le_prod₀ (fun _ _ ↦ by positivity) fun i _ ↦
              Finset.prod_le_prod₀ (fun _ _ ↦ by positivity) fun h _ ↦
                pow_le_pow_left₀ (by positivity) (hu_bound h i) _
      _ = ∏ i : Fin 2, ∏ h : Fin m, Real.exp (c (abvOf v) i * ((N (h, i) : ℝ) * Real.log (Q h))) :=
            Finset.prod_congr rfl fun i _ ↦ Finset.prod_congr rfl fun h _ ↦ by
              rw [← Real.rpow_natCast, ← Real.rpow_mul (hQ_pos h).le, Real.rpow_def_of_pos (hQ_pos h)]; ring_nf
      _ = Real.exp (∑ i : Fin 2, c (abvOf v) i * ∑ h : Fin m, (N (h, i) : ℝ) * Real.log (Q h)) := by
            simp only [← Real.exp_sum, Finset.mul_sum]
    refine hprod_le.trans (Real.exp_le_exp.mpr ?_)
    rw [Finset.sum_mul, Finset.sum_mul, Finset.sum_mul, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have hNi := hwb.2 i
    exact sum_mul_log_Q_bound (c (abvOf v) i) hD_pos.le rfl (fun h ↦ Nat.cast_pos.mpr (hd_pos h))
      hd_log_low hd_log_high (fun _ ↦ Nat.cast_nonneg _)
      (by rw [hθ_eq] at hNi; rw [hΔ_eq]; linarith [hNi.1])
      (by rw [hθ_eq] at hNi; rw [hΔ_eq]; linarith [hNi.2])
      hγ_pos.le (by linarith [hγ_le]) hΔ_nonneg
  have hH_int (ν : Fin m × Fin 2 →₀ ℕ) :
      (H.coeff ν : K) = (((hasseDeriv I P_int).coeff ν : ℤ) : K) := by
    rw [hH_eq, ← hP_map, hasseDeriv_coeff, hasseDeriv_coeff, coeff_map]; simp
  have hH_deg (ν : Fin m × Fin 2 →₀ ℕ) (hν : ν ∈ H.support) :
      (∑ q : Fin m × Fin 2, ν q) ≤ ∑ h : Fin m, d h := by
    rw [Fintype.sum_prod_type]
    refine Finset.sum_le_sum fun h _ ↦ ?_
    have := (isMultiHomogeneous_iff.mp hH_hom) ν (MvPolynomial.mem_support_iff.mp hν) h
    rw [Fin.sum_univ_two] at this ⊢; omega
  rcases v with w | ⟨u, hu⟩
  · simp only [Sum.isLeft_inl, ↓reduceIte]
    have hH_coeff_w (ν : Fin m × Fin 2 →₀ ℕ) (_ : ν ∈ H.support) :
        w (H.coeff ν) ≤ 3 * (8 * M_house) ^ (∑ h : Fin m, d h) := by
      rw [hH_int ν, ← InfinitePlace.norm_embedding_eq, map_intCast, Complex.norm_intCast,
        hP_int, hasseDeriv_polyOfVec_coeff_eq]
      by_cases hmem : ∃ k, monomialOf d k = ν + I
      · obtain ⟨k, hk⟩ := hmem
        rw [← hk, coeff_polyOfVec, Int.cast_mul, abs_mul]
        have hchoose_le : |(∏ q : Fin m × Fin 2, ((Nat.choose (ν q + I q) (I q) : ℤ) : ℝ))| ≤
            2 ^ (∑ h : Fin m, d h) := by
          push_cast
          rw [abs_of_nonneg (Finset.prod_nonneg fun _ _ ↦ Nat.cast_nonneg _)]
          calc ∏ q : Fin m × Fin 2, (Nat.choose (ν q + I q) (I q) : ℝ)
              ≤ ∏ q : Fin m × Fin 2, (2 : ℝ) ^ (ν q + I q) :=
                Finset.prod_le_prod₀ (fun _ _ ↦ Nat.cast_nonneg _) fun q _ ↦
                  by exact_mod_cast Nat.choose_le_two_pow _ _
            _ = 2 ^ (∑ q : Fin m × Fin 2, (ν q + I q)) := by rw [Finset.prod_pow_eq_pow_sum]
            _ = 2 ^ (∑ h : Fin m, d h) := by
                congr 1; rw [← monomialOf_sum_eq d k]
                exact Finset.sum_congr rfl fun q _ ↦ by simpa using (congrFun (congrArg DFunLike.coe hk) q).symm
        have hp_le : |(p k : ℝ)| ≤ 3 * (4 * M_house) ^ (∑ h : Fin m, d h) := calc
          |(p k : ℝ)| ≤ 3 * (Fintype.card (∀ h : Fin m, Fin (d h + 1)) : ℝ) * (2 * M_house) ^ (∑ h, d h) := hp_bound k
          _ ≤ 3 * (2 ^ (∑ h : Fin m, d h) : ℝ) * (2 * M_house) ^ (∑ h, d h) := by
              gcongr; exact card_pi_fin_le_two_pow d
          _ = 3 * (4 * M_house) ^ (∑ h : Fin m, d h) := by rw [mul_assoc, ← mul_pow]; ring_nf
        push_cast
        calc |(∏ q : Fin m × Fin 2, ((Nat.choose (ν q + I q) (I q) : ℤ) : ℝ))| * |(p k : ℝ)|
            ≤ 2 ^ (∑ h : Fin m, d h) * (3 * (4 * M_house) ^ (∑ h : Fin m, d h)) :=
              mul_le_mul hchoose_le hp_le (abs_nonneg _) (by positivity)
          _ = 3 * (8 * M_house) ^ (∑ h : Fin m, d h) := by rw [mul_left_comm, ← mul_pow]; ring_nf
      · rw [coeff_polyOfVec_of_notMem d p fun k hk ↦ hmem ⟨k, hk⟩, mul_zero, Int.cast_zero, abs_zero]
        positivity
    have hBS_supp : ((blockSubst (A_inv (Sum.inl w)) H).support.card : ℝ) ≤ 2 ^ (∑ h : Fin m, d h) := by
      have hBS_hom := hH_hom.blockSubst (A_inv (Sum.inl w))
      let f_inj : (Fin m × Fin 2 →₀ ℕ) → (∀ h : Fin m, Fin (d h + 1)) := fun N h ↦
        ⟨min (N (h, 0)) (d h), Nat.lt_succ_of_le (min_le_right _ _)⟩
      refine (Nat.cast_le.mpr (Finset.card_le_card_of_injOn f_inj
          (fun _ _ ↦ Finset.mem_coe.mpr (Finset.mem_univ _)) fun N₁ hN₁ N₂ hN₂ hfeq ↦ ?_)).trans
        (card_pi_fin_le_two_pow d)
      have hhom1 := (isMultiHomogeneous_iff.mp hBS_hom) N₁ (MvPolynomial.mem_support_iff.mp (Finset.mem_coe.mp hN₁))
      have hhom2 := (isMultiHomogeneous_iff.mp hBS_hom) N₂ (MvPolynomial.mem_support_iff.mp (Finset.mem_coe.mp hN₂))
      have h0 (h : Fin m) : N₁ (h, 0) = N₂ (h, 0) := by
        have hh1 := hhom1 h; rw [Fin.sum_univ_two] at hh1
        have hh2 := hhom2 h; rw [Fin.sum_univ_two] at hh2
        have heqh := congrArg Fin.val (congrFun hfeq h)
        dsimp only [f_inj] at heqh
        rwa [min_eq_left (by omega : N₁ (h, 0) ≤ d h), min_eq_left (by omega : N₂ (h, 0) ≤ d h)] at heqh
      ext ⟨h, i⟩; fin_cases i
      · exact h0 h
      · have hh1 := hhom1 h; have hh2 := hhom2 h; rw [Fin.sum_univ_two] at hh1 hh2; have := h0 h; dsimp; omega
    calc w (∑ N ∈ (blockSubst (A_inv (Sum.inl w)) H).support,
          (blockSubst (A_inv (Sum.inl w)) H).coeff N * ∏ q : Fin m × Fin 2, u_v q ^ N q)
        ≤ ∑ N ∈ (blockSubst (A_inv (Sum.inl w)) H).support,
          w ((blockSubst (A_inv (Sum.inl w)) H).coeff N * ∏ q : Fin m × Fin 2, u_v q ^ N q) :=
            Finset.le_sum_of_subadditive w.1 (map_zero _).le w.1.add_le _ _
      _ ≤ ∑ _N ∈ (blockSubst (A_inv (Sum.inl w)) H).support,
          (2 ^ (∑ h : Fin m, d h) * (3 * (8 * M_house) ^ (∑ h : Fin m, d h)) *
            (2 * M_place) ^ (∑ h : Fin m, d h)) *
            Real.exp ((∑ i : Fin 2, c (abvOf (Sum.inl w)) i) * (m * D / 2) +
              (∑ i : Fin 2, |c (abvOf (Sum.inl w)) i|) * D * (γ * m / 2 + Δ)) :=
            Finset.sum_le_sum fun N hN ↦ by
              rw [map_mul]
              refine mul_le_mul ?_ (hmon_bound N hN) (by positivity) (by positivity)
              have hcb := coeff_blockSubst_bound_of_subadd (A_inv (Sum.inl w)) (map_zero w.1)
                (map_one w.1).le w.1.nonneg (fun a b ↦ (map_mul w.1 a b).le)
                w.1.add_le (hM_place_bound (Sum.inl w)) hM_place_ge1
                (by positivity) H hH_deg hH_coeff_w N
              refine hcb.trans ?_; gcongr
              have hsub_supp : H.support ⊆ Finset.univ.image fun k : ∀ h : Fin m, Fin (d h + 1) ↦
                  monomialOf d k - I := fun ν hν ↦ by
                rw [MvPolynomial.mem_support_iff, hH_eq, hasseDeriv_coeff] at hν
                have hk_mem : ∀ h, (ν + I) (h, 0) + (ν + I) (h, 1) = d h := fun h ↦
                  isMultiHomogeneous_iff.mp hP_hom (ν + I) (right_ne_zero_of_mul hν) h
                obtain ⟨k, hk⟩ := exists_monomialOf_of_block_sum hk_mem
                refine Finset.mem_image.mpr ⟨k, Finset.mem_univ k, ?_⟩
                ext q
                have hpk := congrFun (congrArg DFunLike.coe hk) q
                rw [Finsupp.add_apply] at hpk
                rw [Finsupp.tsub_apply]
                omega
              exact (Nat.cast_le.mpr ((Finset.card_le_card hsub_supp).trans Finset.card_image_le)).trans
                (card_pi_fin_le_two_pow d)
      _ ≤ 3 * (64 * M_house * M_place) ^ (∑ h : Fin m, d h) *
          Real.exp ((∑ i : Fin 2, c (abvOf (Sum.inl w)) i) * (m * D / 2) +
            (∑ i : Fin 2, |c (abvOf (Sum.inl w)) i|) * D * (γ * m / 2 + Δ)) := by
            rw [Finset.sum_const, nsmul_eq_mul, ← mul_assoc]
            refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
            calc ((blockSubst (A_inv (Sum.inl w)) H).support.card : ℝ) *
                  (2 ^ (∑ h : Fin m, d h) * (3 * (8 * M_house) ^ (∑ h : Fin m, d h)) *
                    (2 * M_place) ^ (∑ h : Fin m, d h))
                ≤ 2 ^ (∑ h : Fin m, d h) * (2 ^ (∑ h : Fin m, d h) *
                    (3 * (8 * M_house) ^ (∑ h : Fin m, d h)) * (2 * M_place) ^ (∑ h : Fin m, d h)) := by gcongr
              _ = 3 * ((2 : ℝ) ^ (∑ h : Fin m, d h) * 2 ^ (∑ h : Fin m, d h) *
                    (8 * M_house) ^ (∑ h : Fin m, d h) * (2 * M_place) ^ (∑ h : Fin m, d h)) := by ring
              _ = 3 * (64 * M_house * M_place) ^ (∑ h : Fin m, d h) := by
                  rw [← mul_pow, ← mul_pow, ← mul_pow]; congr 1; ring_nf
  · simp only [Sum.isLeft_inr, Bool.false_eq_true, ↓reduceIte]
    refine ultrametric_sum_le (map_zero u.1) u.add_le _ _ (by positivity) fun N hN ↦ ?_
    rw [map_mul]
    refine mul_le_mul ?_ (hmon_bound N hN) (by positivity) (by positivity)
    refine coeff_blockSubst_bound_of_ultrametric (A_inv (Sum.inr ⟨u, hu⟩)) (map_zero u.1)
      (map_one u.1).le u.1.nonneg (fun a b ↦ (map_mul u.1 a b).le) u.add_le
      (hM_place_bound (Sum.inr ⟨u, hu⟩)) hM_place_ge1 zero_le_one H hH_deg (fun ν _ ↦ ?_) N |>.trans_eq (one_mul _)
    rw [hH_int ν, ← map_intCast (algebraMap (𝓞 K) K)]; exact u.apply_le_one _

private lemma subspace_two_var_prod_contradiction {K : Type*} [Field K] [NumberField K]
    (S₀ : Finset (FinitePlace K)) (c : AbsoluteValue K ℝ → Fin 2 → ℝ)
    {ε : ℝ} (hε : 0 < ε) (hc_weight : approxWeight S₀ c ≤ -(ε / 2))
    (M_house M_place C_coeff C_log W_abs γ : ℝ)
    (hM_house_ge1 : 1 ≤ M_house) (hM_place_ge1 : 1 ≤ M_place)
    (hC_coeff_eq : C_coeff = 3 * (64 * M_house * M_place)) (hC_coeff_ge1 : 1 ≤ C_coeff)
    (hC_log_eq : C_log = (finrank ℚ K : ℝ) * (1 + S₀.card) * Real.log C_coeff)
    (hW_abs_le : approxAbsWeight S₀ c ≤ W_abs) (hW_abs_ge1 : 1 ≤ W_abs)
    (hγ_pos : 0 < γ) (hγ_W : γ ≤ ε / (64 * W_abs))
    {m : ℕ} [NeZero m] (D Q_min : ℝ) (hD_pos : 0 < D)
    (hQ_min_ge_two : 2 ≤ Q_min) (hlog_Qmin_pos : 0 < Real.log Q_min)
    (hlog_Qmin_eps : 32 * C_log / ε < Real.log Q_min)
    (Q : Fin m → ℝ) (hQ_ge_Qmin : ∀ h, Q_min < Q h) (hlogQ_pos : ∀ h, 0 < Real.log (Q h))
    (hQ_mono : ∀ ⦃a b : Fin m⦄, (a : ℕ) ≤ b → Real.log (Q a) ≤ Real.log (Q b))
    (d : Fin m → ℕ) (hd_pos : ∀ h, 0 < d h) (hd_le_div : ∀ h, (d h : ℝ) ≤ D / Real.log (Q h))
    (z : K) (Δ : ℝ) (hΔ_nonneg : 0 ≤ Δ) (hΔ_W : Δ ≤ (2 * ε / (64 * W_abs)) * m)
    (hprod_ge_one : 1 ≤ (∏ w : InfinitePlace K, w z ^ w.mult) * (∏ u ∈ S₀, u z))
    (hz_bound : ∀ v : InfinitePlace K ⊕ { v : FinitePlace K // v ∈ S₀ },
      (Sum.elim (fun w : InfinitePlace K ↦ w.1) (fun w : { w : FinitePlace K // w ∈ S₀ } ↦ w.1.1) v) z ≤
        (if v.isLeft then 3 * (64 * M_house * M_place) ^ (∑ h : Fin m, d h)
          else M_place ^ (∑ h : Fin m, d h)) *
          Real.exp ((∑ i : Fin 2, c (Sum.elim (fun w : InfinitePlace K ↦ w.1)
              (fun w : { w : FinitePlace K // w ∈ S₀ } ↦ w.1.1) v) i) * (m * D / 2) +
            (∑ i : Fin 2, |c (Sum.elim (fun w : InfinitePlace K ↦ w.1)
              (fun w : { w : FinitePlace K // w ∈ S₀ } ↦ w.1.1) v) i|) * D *
              (γ * m / 2 + Δ))) : False := by
  let s_deg : ℕ := ∑ h : Fin m, d h
  have hs_deg_pos : 1 ≤ s_deg := (hd_pos 0).trans_le (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ 0))
  have hpre_inf (w : InfinitePlace K) :
      (3 * (64 * M_house * M_place) ^ s_deg) ^ w.mult ≤ C_coeff ^ (w.mult * (1 + s_deg)) := by
    have h1 : 3 ≤ C_coeff := by rw [hC_coeff_eq]; nlinarith
    have h2 : 64 * M_house * M_place ≤ C_coeff := by rw [hC_coeff_eq]; nlinarith
    rw [mul_pow, ← pow_mul]
    calc 3 ^ w.mult * (64 * M_house * M_place) ^ (s_deg * w.mult)
        ≤ C_coeff ^ w.mult * C_coeff ^ (s_deg * w.mult) := by gcongr
      _ = C_coeff ^ (w.mult * (1 + s_deg)) := by rw [← pow_add]; congr 1; ring
  have hpre_fin : ∀ u ∈ S₀, M_place ^ s_deg ≤ C_coeff ^ (1 + s_deg) := fun _ _ ↦
    (pow_le_pow_left₀ (by linarith) (by rw [hC_coeff_eq]; nlinarith) _).trans
      (pow_le_pow_right₀ hC_coeff_ge1 (Nat.le_add_left _ _))
  have hinf_prod : ∏ w : InfinitePlace K, w z ^ w.mult ≤
      (∏ w : InfinitePlace K, C_coeff ^ (w.mult * (1 + s_deg))) *
        Real.exp ((∑ w : InfinitePlace K, w.mult * ∑ i : Fin 2, c w.1 i) * (m * D / 2) +
          (∑ w : InfinitePlace K, w.mult * ∑ i : Fin 2, |c w.1 i|) * D * (γ * m / 2 + Δ)) := calc
    ∏ w : InfinitePlace K, w z ^ w.mult
        ≤ ∏ w : InfinitePlace K, ((3 * (64 * M_house * M_place) ^ s_deg) *
            Real.exp ((∑ i : Fin 2, c w.1 i) * (m * D / 2) +
              (∑ i : Fin 2, |c w.1 i|) * D * (γ * m / 2 + Δ))) ^ w.mult :=
          Finset.prod_le_prod₀ (fun _ _ ↦ by positivity) fun w _ ↦
            pow_le_pow_left₀ (w.1.nonneg z)
              (by simpa only [Sum.elim_inl, Sum.isLeft_inl, ↓reduceIte] using hz_bound (Sum.inl w)) w.mult
    _ = (∏ w : InfinitePlace K, (3 * (64 * M_house * M_place) ^ s_deg) ^ w.mult) *
          ∏ w : InfinitePlace K, Real.exp ((w.mult : ℝ) * ((∑ i : Fin 2, c w.1 i) * (m * D / 2) +
            (∑ i : Fin 2, |c w.1 i|) * D * (γ * m / 2 + Δ))) := by
        simp only [mul_pow, Finset.prod_mul_distrib, ← Real.exp_nat_mul]
    _ ≤ _ := mul_le_mul (Finset.prod_le_prod₀ (fun _ _ ↦ by positivity) fun w _ ↦ hpre_inf w)
        (le_of_eq (by rw [← Real.exp_sum]; exact congrArg Real.exp (by
          simp only [mul_add, Finset.sum_add_distrib, Finset.sum_mul, mul_assoc]))) (by positivity) (by positivity)
  have hfin_prod : ∏ u ∈ S₀, u z ≤
      (∏ _u ∈ S₀, C_coeff ^ (1 + s_deg)) *
        Real.exp ((∑ u ∈ S₀, ∑ i : Fin 2, c u.1 i) * (m * D / 2) +
          (∑ u ∈ S₀, ∑ i : Fin 2, |c u.1 i|) * D * (γ * m / 2 + Δ)) := calc
    ∏ u ∈ S₀, u z
        ≤ ∏ u ∈ S₀, (M_place ^ s_deg * Real.exp ((∑ i : Fin 2, c u.1 i) * (m * D / 2) +
            (∑ i : Fin 2, |c u.1 i|) * D * (γ * m / 2 + Δ))) :=
          Finset.prod_le_prod₀ (fun _ _ ↦ by positivity) fun u hu ↦ by
            have hz := hz_bound (Sum.inr ⟨u, hu⟩)
            dsimp only [Sum.elim_inr] at hz
            exact hz
    _ = (∏ _u ∈ S₀, M_place ^ s_deg) * ∏ u ∈ S₀, Real.exp ((∑ i : Fin 2, c u.1 i) * (m * D / 2) +
          (∑ i : Fin 2, |c u.1 i|) * D * (γ * m / 2 + Δ)) := Finset.prod_mul_distrib
    _ ≤ _ := mul_le_mul (Finset.prod_le_prod₀ (fun _ _ ↦ by positivity) hpre_fin)
        (le_of_eq (by rw [← Real.exp_sum]; exact congrArg Real.exp (by
          simp only [Finset.sum_add_distrib, Finset.sum_mul]))) (by positivity) (by positivity)
  have hpre_all :
      (∏ w : InfinitePlace K, C_coeff ^ (w.mult * (1 + s_deg))) * (∏ _u ∈ S₀, C_coeff ^ (1 + s_deg)) =
        Real.exp (((finrank ℚ K : ℝ) + S₀.card) * (1 + s_deg) * Real.log C_coeff) := by
    have hpow_eq : (∏ w : InfinitePlace K, C_coeff ^ (w.mult * (1 + s_deg))) *
        (∏ _u ∈ S₀, C_coeff ^ (1 + s_deg)) = C_coeff ^ ((finrank ℚ K + S₀.card) * (1 + s_deg)) := by
      rw [Finset.prod_pow_eq_pow_sum, Finset.prod_const, ← pow_mul, ← pow_add,
        ← Finset.sum_mul, InfinitePlace.sum_mult_eq]; congr 1; ring
    rw [hpow_eq, ← Real.rpow_natCast, Real.rpow_def_of_pos (by linarith)]; congr 1; push_cast; ring
  have hprod_upper : (∏ w : InfinitePlace K, w z ^ w.mult) * (∏ u ∈ S₀, u z) ≤
      Real.exp ((finrank ℚ K + S₀.card) * (1 + s_deg) * Real.log C_coeff +
        approxWeight S₀ c * (m * D / 2) + approxAbsWeight S₀ c * D * (γ * m / 2 + Δ)) := calc
    _ ≤ _ := mul_le_mul hinf_prod hfin_prod (by positivity) (by positivity)
    _ = ((∏ w : InfinitePlace K, C_coeff ^ (w.mult * (1 + s_deg))) * (∏ _u ∈ S₀, C_coeff ^ (1 + s_deg))) *
          Real.exp (approxWeight S₀ c * (m * D / 2) + approxAbsWeight S₀ c * D * (γ * m / 2 + Δ)) := by
        rw [mul_mul_mul_comm, ← Real.exp_add, approxWeight_def, approxAbsWeight_def]; congr 2; ring
    _ = _ := by rw [hpre_all, ← Real.exp_add]; ring_nf
  have hexp_neg : ((finrank ℚ K : ℝ) + S₀.card) * (1 + s_deg) * Real.log C_coeff +
      approxWeight S₀ c * (m * D / 2) + approxAbsWeight S₀ c * D * (γ * m / 2 + Δ) < 0 := by
    have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (NeZero.pos m)
    have hK_ge1 : (1 : ℝ) ≤ finrank ℚ K := by exact_mod_cast finrank_pos (R := ℚ) (M := K)
    have hKS : (finrank ℚ K : ℝ) + S₀.card ≤ (finrank ℚ K : ℝ) * (1 + S₀.card) := by nlinarith
    have hlogC0 : 0 ≤ Real.log C_coeff := Real.log_nonneg hC_coeff_ge1
    have hs_deg_le : (1 + (s_deg : ℝ)) ≤ 2 * (m : ℝ) * D / Real.log (Q 0) := by
      have h1 : (s_deg : ℝ) ≤ (m : ℝ) * (D / Real.log (Q 0)) := calc
        (s_deg : ℝ) = ∑ h : Fin m, (d h : ℝ) := by simp [s_deg]
        _ ≤ ∑ _h : Fin m, D / Real.log (Q 0) := Finset.sum_le_sum fun h _ ↦
            (hd_le_div h).trans (div_le_div_of_nonneg_left hD_pos.le (hlogQ_pos 0) (hQ_mono (Nat.zero_le _)))
        _ = (m : ℝ) * (D / Real.log (Q 0)) := by simp
      have h2 : (1 : ℝ) ≤ s_deg := by exact_mod_cast hs_deg_pos
      linarith [show 2 * (m : ℝ) * D / Real.log (Q 0) = 2 * ((m : ℝ) * (D / Real.log (Q 0))) by ring]
    have hlogQ0_gt : 32 * C_log / ε < Real.log (Q 0) :=
      lt_of_lt_of_le hlog_Qmin_eps (Real.log_le_log (by linarith) (hQ_ge_Qmin 0).le)
    have hterm1 : ((finrank ℚ K : ℝ) + S₀.card) * (1 + s_deg) * Real.log C_coeff ≤ (ε / 16) * m * D := by
      have hle : 2 * C_log / Real.log (Q 0) ≤ ε / 16 := by
        rw [div_le_iff₀ (hlog_Qmin_pos.trans_le (Real.log_le_log (by linarith) (hQ_ge_Qmin 0).le))]
        linarith [(div_lt_iff₀ hε).mp hlogQ0_gt]
      calc ((finrank ℚ K : ℝ) + S₀.card) * (1 + s_deg) * Real.log C_coeff
          = ((finrank ℚ K : ℝ) + S₀.card) * ((1 + (s_deg : ℝ)) * Real.log C_coeff) := by ring
        _ ≤ ((finrank ℚ K : ℝ) * (1 + S₀.card)) * ((1 + (s_deg : ℝ)) * Real.log C_coeff) :=
            mul_le_mul_of_nonneg_right hKS (by positivity)
        _ = C_log * (1 + s_deg) := by rw [hC_log_eq]; ring
        _ ≤ C_log * (2 * (m : ℝ) * D / Real.log (Q 0)) := mul_le_mul_of_nonneg_left hs_deg_le (by rw [hC_log_eq]; positivity)
        _ = (2 * C_log / Real.log (Q 0)) * m * D := by ring
        _ ≤ (ε / 16) * m * D := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hle hm_pos.le) hD_pos.le
    have hterm2 : approxWeight S₀ c * (m * D / 2) ≤ -(ε / 4) * m * D := by
      linarith [mul_le_mul_of_nonneg_right hc_weight (by positivity : 0 ≤ (m : ℝ) * D / 2)]
    have hterm3 : approxAbsWeight S₀ c * D * (γ * m / 2 + Δ) ≤ (5 / 128) * ε * m * D := by
      have hsum_W : γ * m / 2 + Δ ≤ (5 / 128) * (ε / W_abs) * m := by
        have h1 : γ * m / 2 ≤ (ε / (128 * W_abs)) * m := by
          calc γ * m / 2 ≤ (ε / (64 * W_abs)) * m / 2 :=
                div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hγ_W hm_pos.le) (by norm_num)
            _ = (ε / (128 * W_abs)) * m := by ring
        calc γ * m / 2 + Δ ≤ (ε / (128 * W_abs)) * m + (2 * ε / (64 * W_abs)) * m := add_le_add h1 hΔ_W
          _ = (5 / 128) * (ε / W_abs) * m := by ring
      calc approxAbsWeight S₀ c * D * (γ * m / 2 + Δ)
          ≤ W_abs * D * ((5 / 128) * (ε / W_abs) * m) :=
            mul_le_mul (mul_le_mul_of_nonneg_right hW_abs_le hD_pos.le) hsum_W (by positivity) (by positivity)
        _ = (5 / 128) * ε * m * D := by
            have hW0 : W_abs ≠ 0 := by linarith
            field_simp
    have hmD_pos : 0 < ε * m * D := by positivity
    linarith
  linarith [hprod_ge_one, hprod_upper.trans_lt (Real.exp_lt_one_iff.mpr hexp_neg)]

private lemma subspace_two_var_poly_logHeight {K : Type*} [Field K] [NumberField K]
    {m : ℕ} (d : Fin m → ℕ)
    (M_house : ℝ) (hM_house_ge1 : 1 ≤ M_house)
    (p : (∀ h : Fin m, Fin (d h + 1)) → ℤ)
    (hp_bound : ∀ k, |(p k : ℝ)| ≤ 3 * (Fintype.card (∀ h : Fin m, Fin (d h + 1)) : ℝ) *
      (2 * M_house) ^ (∑ h : Fin m, d h))
    (P_int : MvPolynomial (Fin m × Fin 2) ℤ) (hP_int_eq : P_int = polyOfVec d p)
    (P : MvPolynomial (Fin m × Fin 2) K) (hP_map : P_int.map (Int.castRingHom K) = P)
    (hP_ne : P ≠ 0) :
    P.logHeight ≤
      (finrank ℚ K : ℝ) * ((∑ h : Fin m, (d h : ℝ)) * Real.log (4 * M_house) + Real.log 3) := by
  classical
  rw [MvPolynomial.logHeight_eq_of_numberField P]
  let B_p : ℝ := 3 * (4 * M_house) ^ (∑ h : Fin m, d h)
  have hBp_ge1 : 1 ≤ B_p := by
    have h4M : 1 ≤ 4 * M_house := by linarith only [hM_house_ge1]
    nlinarith only [one_le_pow₀ h4M (n := ∑ h : Fin m, d h)]
  have hcoeff_real (ν : Fin m × Fin 2 →₀ ℕ) : |(P_int.coeff ν : ℝ)| ≤ B_p := by
    by_cases hν : ∃ k : ∀ h : Fin m, Fin (d h + 1), monomialOf d k = ν
    · obtain ⟨k, rfl⟩ := hν
      rw [hP_int_eq, coeff_polyOfVec]
      calc |(p k : ℝ)| ≤ 3 * (Fintype.card (∀ h : Fin m, Fin (d h + 1)) : ℝ) * (2 * M_house) ^ (∑ h, d h) := hp_bound k
        _ ≤ 3 * (2 ^ (∑ h : Fin m, d h) : ℝ) * (2 * M_house) ^ (∑ h, d h) := by
            gcongr; exact card_pi_fin_le_two_pow d
        _ = B_p := by dsimp only [B_p]; rw [mul_assoc, ← mul_pow]; ring_nf
    · rw [hP_int_eq, coeff_polyOfVec_of_notMem d p fun k hk ↦ hν ⟨k, hk⟩]
      simpa using zero_le_one.trans hBp_ge1
  have hlogBp : Real.log B_p = (∑ h : Fin m, (d h : ℝ)) * Real.log (4 * M_house) + Real.log 3 := by
    dsimp only [B_p]; rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow, Nat.cast_sum]; ring
  have hinf_le : (∑ v : InfinitePlace K, v.mult * Real.log (⨆ ν, v (P.coeff ν))) ≤
      (finrank ℚ K : ℝ) * ((∑ h : Fin m, (d h : ℝ)) * Real.log (4 * M_house) + Real.log 3) := by
    rw [← hlogBp]
    calc (∑ v : InfinitePlace K, v.mult * Real.log (⨆ ν, v (P.coeff ν)))
        ≤ ∑ v : InfinitePlace K, (v.mult : ℝ) * Real.log B_p :=
          Finset.sum_le_sum fun v _ ↦ mul_le_mul_of_nonneg_left (by
            have hv_le (ν : Fin m × Fin 2 →₀ ℕ) : v (P.coeff ν) ≤ B_p := by
              rw [← hP_map, coeff_map, Int.coe_castRingHom, ← InfinitePlace.norm_embedding_eq,
                map_intCast, Complex.norm_intCast]
              exact hcoeff_real ν
            obtain ⟨ν₀, hν₀⟩ := support_nonempty.mpr hP_ne
            exact Real.log_le_log ((v.1.pos_iff.mpr (MvPolynomial.mem_support_iff.mp hν₀)).trans_le
              (le_ciSup ⟨B_p, Set.forall_mem_range.mpr hv_le⟩ ν₀)) (ciSup_le hv_le)) (Nat.cast_nonneg _)
      _ = (finrank ℚ K : ℝ) * Real.log B_p := by
          rw [← Finset.sum_mul, ← Nat.cast_sum, InfinitePlace.sum_mult_eq]
  have hfin_nonpos : (∑ᶠ v : FinitePlace K, Real.log (⨆ ν, v (P.coeff ν))) ≤ 0 := by
    by_cases hfin : (Function.support fun v : FinitePlace K ↦ Real.log (⨆ ν, v (P.coeff ν))).Finite
    · rw [finsum_eq_sum _ hfin]
      refine Finset.sum_nonpos fun v _ ↦ Real.log_nonpos (Real.iSup_nonneg fun _ ↦ v.1.nonneg _)
        (ciSup_le fun ν ↦ by rw [← hP_map, coeff_map, Int.coe_castRingHom]; simpa using v.apply_le_one (P_int.coeff ν : 𝓞 K))
    · rw [finsum_of_infinite_support hfin]
  linarith only [hinf_le, hfin_nonpos]

private lemma subspace_two_var_roth_bound {K : Type*} [Field K] [NumberField K]
    {m : ℕ} [NeZero m] (M_house γ σ C_roth Q_min D : ℝ)
    (hM_house_ge1 : 1 ≤ M_house) (hγ_le : γ ≤ 1 / 4) (hσ_pos : 0 < σ)
    (hC_roth_eq : C_roth = σ⁻¹ * ((finrank ℚ K : ℝ) * Real.log (12 * M_house) + 4 * finrank ℚ K) * m / (1 - γ))
    (hQ_min_ge_two : 2 ≤ Q_min) (hlog_Qmin_roth : C_roth ≤ Real.log Q_min)
    (Q : Fin m → ℝ) (hQ_ge_Qmin : ∀ h, Q_min < Q h) (hlogQ_pos : ∀ h, 0 < Real.log (Q h))
    (hQ_mono : ∀ ⦃a b : Fin m⦄, (a : ℕ) ≤ b → Real.log (Q a) ≤ Real.log (Q b))
    (hD_pos : 0 < D) (d : Fin m → ℕ) (hd_apply : ∀ h, d h = Nat.floor (D / Real.log (Q h)))
    (hd_pos : ∀ h, 0 < d h) (hd_log_low : ∀ h, (1 - γ) * D ≤ (d h : ℝ) * Real.log (Q h))
    (P : MvPolynomial (Fin m × Fin 2) K)
    (hP_logHeight : P.logHeight ≤
      (finrank ℚ K : ℝ) * ((∑ h : Fin m, (d h : ℝ)) * Real.log (4 * M_house) + Real.log 3))
    (M : Fin m → Fin 2 → K) (hM_height : ∀ h : Fin m, Height.logHeight (M h) = Real.log (Q h))
    (h : Fin m) :
    (Fintype.card (Fin 2) - 1 : ℝ) * σ⁻¹ * (P.logHeight + 4 * m * d 0 * finrank ℚ K) ≤
      d h * Height.logHeight (M h) := by
  have hd_sum_le : ∑ h' : Fin m, (d h' : ℝ) ≤ (m : ℝ) * d 0 := calc
    ∑ h' : Fin m, (d h' : ℝ) ≤ ∑ _h' : Fin m, (d 0 : ℝ) := Finset.sum_le_sum fun h' _ ↦ by
        rw [hd_apply h', hd_apply 0]
        exact_mod_cast Nat.floor_mono (div_le_div_of_nonneg_left hD_pos.le (hlogQ_pos 0) (hQ_mono (Nat.zero_le _)))
    _ = (m : ℝ) * d 0 := by simp
  have hP_sim : P.logHeight + 4 * (m : ℝ) * d 0 * finrank ℚ K ≤
      ((finrank ℚ K : ℝ) * Real.log (12 * M_house) + 4 * finrank ℚ K) * m * d 0 := by
    have hlog_split : Real.log (12 * M_house) = Real.log 3 + Real.log (4 * M_house) := by
      rw [show 12 * M_house = 3 * (4 * M_house) by ring, Real.log_mul (by norm_num) (by linarith)]
    have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast Nat.succ_le_of_lt (NeZero.pos m)
    have hK0 : (0 : ℝ) ≤ finrank ℚ K := Nat.cast_nonneg _
    have hlog4_ge : 0 ≤ Real.log (4 * M_house) := Real.log_nonneg (by linarith)
    have hlog3_nonneg : 0 ≤ Real.log 3 := Real.log_nonneg (by norm_num)
    have hmul_log3 : Real.log 3 ≤ (m : ℝ) * d 0 * Real.log 3 := by
      calc Real.log 3 = 1 * 1 * Real.log 3 := by ring
        _ ≤ (m : ℝ) * d 0 * Real.log 3 := by gcongr; exact_mod_cast hd_pos 0
    calc P.logHeight + 4 * (m : ℝ) * d 0 * finrank ℚ K
        ≤ (finrank ℚ K : ℝ) * ((∑ h' : Fin m, (d h' : ℝ)) * Real.log (4 * M_house) + Real.log 3) +
            4 * (m : ℝ) * d 0 * finrank ℚ K := add_le_add hP_logHeight le_rfl
      _ ≤ (finrank ℚ K : ℝ) * (((m : ℝ) * d 0) * Real.log (4 * M_house) + (m : ℝ) * d 0 * Real.log 3) +
            4 * (m : ℝ) * d 0 * finrank ℚ K := by gcongr
      _ = ((finrank ℚ K : ℝ) * Real.log (12 * M_house) + 4 * finrank ℚ K) * m * d 0 := by
          rw [hlog_split]; ring
  have hd0_le : (d 0 : ℝ) ≤ D / Real.log (Q 0) := by
    rw [hd_apply]; exact Nat.floor_le (div_nonneg hD_pos.le (hlogQ_pos 0).le)
  have hlogQ0_ge : C_roth ≤ Real.log (Q 0) :=
    hlog_Qmin_roth.trans (Real.log_le_log (by linarith only [hQ_min_ge_two]) (hQ_ge_Qmin 0).le)
  rw [hM_height h]; simp only [Fintype.card_fin, Nat.cast_ofNat]; norm_num
  have hlog12 : 0 ≤ Real.log (12 * M_house) := Real.log_nonneg (by linarith only [hM_house_ge1])
  have h1γ : 0 < 1 - γ := by linarith only [hγ_le]
  calc σ⁻¹ * (P.logHeight + 4 * (m : ℝ) * d 0 * finrank ℚ K)
      ≤ σ⁻¹ * (((finrank ℚ K : ℝ) * Real.log (12 * M_house) + 4 * finrank ℚ K) * m * d 0) := by gcongr
    _ ≤ σ⁻¹ * (((finrank ℚ K : ℝ) * Real.log (12 * M_house) + 4 * finrank ℚ K) * m * (D / Real.log (Q 0))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hd0_le (by positivity)) (by positivity)
    _ = ((1 - γ) * D) * (C_roth / Real.log (Q 0)) := by rw [hC_roth_eq]; field_simp
    _ ≤ ((1 - γ) * D) * 1 := mul_le_mul_of_nonneg_left ((div_le_one (hlogQ_pos 0)).mpr hlogQ0_ge)
        (mul_nonneg h1γ.le hD_pos.le)
    _ = (1 - γ) * D := mul_one _
    _ ≤ (d h : ℝ) * Real.log (Q h) := hd_log_low h

private lemma subspace_two_var_siegel_roth_contradiction {K : Type*} [Field K] [NumberField K]
    (S₀ : Finset (FinitePlace K)) (L' : AbsoluteValue K ℝ → Fin 2 → Dual K (Fin 2 → K))
    {ε : ℝ} (hε : 0 < ε) (c : AbsoluteValue K ℝ → Fin 2 → ℝ)
    (hc_weight : approxWeight S₀ c ≤ -(ε / 2))
    (L_of : (InfinitePlace K ⊕ { v : FinitePlace K // v ∈ S₀ }) → Fin 2 → Dual K (Fin 2 → K))
    (hL_of_def : ∀ v, L_of v = L' (Sum.elim (fun w : InfinitePlace K ↦ w.1)
      (fun w : { w : FinitePlace K // w ∈ S₀ } ↦ w.1.1) v))
    (hL_of_LI : ∀ v, LinearIndependent K (L_of v))
    (A : (InfinitePlace K ⊕ { v : FinitePlace K // v ∈ S₀ }) → Matrix (Fin 2) (Fin 2) K)
    (hA_def : ∀ v, A v = Matrix.of fun i j ↦ L_of v i (Pi.single j 1))
    (hA_unit : ∀ v, IsUnit (A v).det)
    (A_inv : (InfinitePlace K ⊕ { v : FinitePlace K // v ∈ S₀ }) → Matrix (Fin 2) (Fin 2) K)
    (hA_inv_v : ∀ v, A_inv v = (A v)⁻¹)
    (d₀ : 𝓞 K) (M_O : (InfinitePlace K ⊕ { v : FinitePlace K // v ∈ S₀ }) → Matrix (Fin 2) (Fin 2) (𝓞 K))
    (hd₀_ne : d₀ ≠ 0) (hM_O : ∀ v i j, (d₀ : K) * A_inv v i j = M_O v i j)
    (M_house M_place : ℝ) (hM_house_ge1 : 1 ≤ M_house)
    (hM_house_bound : ∀ v i j, NumberField.house (((M_O v i j : 𝓞 K) : K)) ≤ M_house)
    (hM_place_ge1 : 1 ≤ M_place)
    (hM_place_bound : ∀ v i j,
      (Sum.elim (fun w : InfinitePlace K ↦ w.1) (fun w : { w : FinitePlace K // w ∈ S₀ } ↦ w.1.1) v)
        (A_inv v i j) ≤ M_place)
    (W_abs : ℝ) (hW_abs_eq : W_abs = approxAbsWeight S₀ c + 1) (hW_abs_ge1 : 1 ≤ W_abs)
    (η γ : ℝ) (hη_eq : η = min (1 / 8) (ε / (64 * W_abs)))
    (hγ_pos : 0 < γ) (hγ_le : γ ≤ 1 / 4) (hγ_W : γ ≤ ε / (64 * W_abs))
    {m D_min : ℕ} [NeZero m]
    (hDmin : ∀ d : Fin m → ℕ, (∀ h, D_min ≤ d h) →
      4 * Fintype.card (InfinitePlace K ⊕ { v : FinitePlace K // v ∈ S₀ }) * finrank ℚ K *
        Set.ncard { I : ∀ h : Fin m, Fin (d h + 1) |
          ∑ h : Fin m, ((I h : ℕ) : ℝ) / d h < (1 / 2 - η) * m } <
        ∏ h : Fin m, (d h + 1))
    (σ : ℝ) (hσ_pos : 0 < σ) (hσ_le : σ ≤ 1 / 2)
    (hδ_bound : 2 * (m : ℝ) * σ ^ ((1 : ℝ) / 2 ^ (m - 1)) ≤ (ε / (64 * W_abs)) * m)
    (C_coeff C_log C_roth Q_min : ℝ)
    (hC_coeff_eq : C_coeff = 3 * (64 * M_house * M_place)) (hC_coeff_ge1 : 1 ≤ C_coeff)
    (hC_log_eq : C_log = (finrank ℚ K : ℝ) * (1 + S₀.card) * Real.log C_coeff)
    (hC_roth_eq : C_roth = σ⁻¹ * ((finrank ℚ K : ℝ) * Real.log (12 * M_house) + 4 * finrank ℚ K) * m / (1 - γ))
    (hQ_min_ge_two : 2 ≤ Q_min) (hlog_Qmin_pos : 0 < Real.log Q_min)
    (hlog_Qmin_roth : C_roth ≤ Real.log Q_min) (hlog_Qmin_eps : 32 * C_log / ε < Real.log Q_min)
    (Q : Fin m → ℝ) (hQ_ge_Qmin : ∀ h, Q_min < Q h) (hlogQ_pos : ∀ h, 0 < Real.log (Q h))
    (hQ_mono : ∀ ⦃a b : Fin m⦄, (a : ℕ) ≤ b → Real.log (Q a) ≤ Real.log (Q b))
    (x : Fin m → Fin 2 → K) (hx_dom : ∀ h, x h ∈ approxDomain S₀ L' c (Q h))
    (hx_ne : ∀ h, x h ≠ 0) (hx_height : ∀ h, Height.mulHeight (x h) = Q h)
    (D : ℝ) (hD_pos : 0 < D) (d : Fin m → ℕ) (hd_apply : ∀ h, d h = Nat.floor (D / Real.log (Q h)))
    (hd_ge_Dmin : ∀ h, D_min ≤ d h) (hd_pos : ∀ h, 0 < d h)
    (hd_log_low : ∀ h, (1 - γ) * D ≤ (d h : ℝ) * Real.log (Q h))
    (hd_log_high : ∀ h, (d h : ℝ) * Real.log (Q h) ≤ D)
    (hd_ratio : ∀ h h' : Fin m, (h' : ℕ) = h + 1 → (d h' : ℝ) ≤ σ * d h) : False := by
  classical
  let V_all := InfinitePlace K ⊕ { v : FinitePlace K // v ∈ S₀ }
  let abvOf : V_all → AbsoluteValue K ℝ := Sum.elim (fun w ↦ w.1) (fun w ↦ w.1.1)
  let θ : ℝ := (1 / 2 - η) * m
  obtain ⟨p, hp0, hp_bound, hP_van⟩ := exists_siegel_poly_on_blocks hd_pos A_inv d₀ hd₀_ne M_O hM_O
    hM_house_ge1 hM_house_bound (θ := θ) (hDmin d hd_ge_Dmin)
  let P_int : MvPolynomial (Fin m × Fin 2) ℤ := polyOfVec d p
  let P : MvPolynomial (Fin m × Fin 2) K := polyOfVec d fun k ↦ (p k : K)
  have hP_map : P_int.map (Int.castRingHom K) = P := map_polyOfVec (Int.castRingHom K) d p
  have hP_ne : P ≠ 0 := polyOfVec_ne_zero fun h0 ↦ hp0 (funext fun k ↦ Int.cast_eq_zero.mp (congrFun h0 k))
  have hP_hom : IsMultiHomogeneous d P := isMultiHomogeneous_polyOfVec d _
  let M : Fin m → Fin 2 → K := fun h ↦ ![-(x h 1), x h 0]
  have hM_ne (h : Fin m) : M h ≠ 0 := fun h0 ↦ hx_ne h (funext fun i ↦ by
    fin_cases i
    · simpa [M] using congrFun h0 1
    · simpa [M] using neg_eq_zero.mp (congrFun h0 0))
  have hM_height (h : Fin m) : Height.logHeight (M h) = Real.log (Q h) := by
    have hiSup_eq (f : AbsoluteValue K ℝ) : (⨆ j : Fin 2, f (M h j)) = ⨆ j : Fin 2, f (x h j) :=
      le_antisymm (ciSup_le fun j ↦ by
        fin_cases j
        · simpa [M, map_neg] using Finite.le_ciSup_of_le (f := fun i : Fin 2 ↦ f (x h i)) 1 le_rfl
        · simpa [M] using Finite.le_ciSup_of_le (f := fun i : Fin 2 ↦ f (x h i)) 0 le_rfl)
      (ciSup_le fun j ↦ by
        fin_cases j
        · simpa [M] using Finite.le_ciSup_of_le (f := fun i : Fin 2 ↦ f (M h i)) 1 le_rfl
        · simpa [M, map_neg] using Finite.le_ciSup_of_le (f := fun i : Fin 2 ↦ f (M h i)) 0 le_rfl)
    have hmul : Height.mulHeight (M h) = Height.mulHeight (x h) := by
      rw [NumberField.mulHeight_eq (hM_ne h), NumberField.mulHeight_eq (hx_ne h)]
      congr 1
      · refine Finset.prod_congr rfl fun v _ ↦ congrArg (· ^ v.mult) ?_
        change (⨆ i, v.1 (M h i)) = ⨆ i, v.1 (x h i); exact hiSup_eq v.1
      · refine finprod_congr fun v ↦ ?_
        change (⨆ i, v.1 (M h i)) = ⨆ i, v.1 (x h i); exact hiSup_eq v.1
    rw [Height.logHeight_eq_log_mulHeight, hmul, hx_height h]
  have hP_logHeight := subspace_two_var_poly_logHeight d M_house hM_house_ge1 p hp_bound P_int rfl P hP_map hP_ne
  have hRoth := formIndex_le_of_degree_ratio hP_ne hP_hom (fun _ ↦ le_rfl) hd_pos hσ_pos hσ_le hd_ratio
    (subspace_two_var_roth_bound M_house γ σ C_roth Q_min D hM_house_ge1 hγ_le hσ_pos hC_roth_eq
      hQ_min_ge_two hlog_Qmin_roth Q hQ_ge_Qmin hlogQ_pos hQ_mono hD_pos d hd_apply hd_pos
      hd_log_low P hP_logHeight M hM_height)
  obtain ⟨I, x', hI_eq, hx'_ker, hx'_eval⟩ :=
    exists_sum_div_eq_formIndex_and_eval_hasseDeriv_ne_zero hM_ne (fun h ↦ (hd_pos h).ne') hP_ne
  let H : MvPolynomial (Fin m × Fin 2) K := hasseDeriv I P
  have hH_hom : IsMultiHomogeneous (fun h ↦ d h - (I (h, 0) + I (h, 1))) H :=
    isMultiHomogeneous_hasseDeriv_sub hP_hom I
  have hcol (h : Fin m) : ∃ α : K, (fun j ↦ x' (h, j)) = α • x h := by
    have hker := hx'_ker h
    rw [Fin.sum_univ_two] at hker
    simp only [M, Matrix.cons_val_zero, Matrix.cons_val_one] at hker
    by_cases hx0 : x h 0 ≠ 0
    · refine ⟨x' (h, 0) / x h 0, funext fun j ↦ ?_⟩
      fin_cases j
      · simp [div_mul_cancel₀ _ hx0]
      · simp; apply mul_left_cancel₀ hx0
        calc x h 0 * x' (h, 1) = x' (h, 0) * x h 1 := by linear_combination hker
          _ = x h 0 * (x' (h, 0) / x h 0 * x h 1) := by rw [← mul_assoc, mul_div_cancel₀ _ hx0]
    · push Not at hx0
      have hx1 : x h 1 ≠ 0 := fun h1 ↦ hx_ne h (funext fun j ↦ by fin_cases j <;> assumption)
      have hx'0 : x' (h, 0) = 0 :=
        eq_zero_of_ne_zero_of_mul_left_eq_zero (neg_ne_zero.mpr hx1) (by simpa [hx0] using hker)
      refine ⟨x' (h, 1) / x h 1, funext fun j ↦ by fin_cases j <;> simp [hx0, hx'0, div_mul_cancel₀ _ hx1]⟩
  let z : K := eval (fun p : Fin m × Fin 2 ↦ x p.1 p.2) H
  have hz_ne' : z ≠ 0 := eval_smul_block_ne_zero (x := x) (x' := fun h j ↦ x' (h, j)) hH_hom hx'_eval hcol
  have hz_out (v : FinitePlace K) (hv : v ∉ S₀) : v z ≤ 1 := by
    have hH_map : H = (hasseDeriv I P_int).map (Int.castRingHom K) := by
      ext ν; change ((hasseDeriv I) P).coeff ν = _
      rw [← hP_map, hasseDeriv_coeff, coeff_map, coeff_map, hasseDeriv_coeff, map_mul, map_natCast]
    change v (eval (fun p : Fin m × Fin 2 ↦ x p.1 p.2) H) ≤ 1
    rw [hH_map]
    exact finitePlace_eval_le_one_of_int v _ fun p ↦ (mem_approxDomain.mp (hx_dom p.1)).2.2 v hv p.2
  have hprod_ge_one := NumberField.one_le_prod_apply_of_forall_le_one S₀ hz_ne' hz_out
  let δ : ℝ := 2 * (m : ℝ) * σ ^ ((1 : ℝ) / 2 ^ (m - 1))
  have hI_le_δ : ∑ h : Fin m, ((I (h, 0) + I (h, 1) : ℕ) : ℝ) / d h ≤ δ := by
    have hle_enn := hRoth
    rw [← hI_eq] at hle_enn
    have hcast : ∑ h : Fin m, (∑ i : Fin 2, I (h, i) : ℝ≥0∞) / d h =
        ENNReal.ofReal (∑ h : Fin m, ((I (h, 0) + I (h, 1) : ℕ) : ℝ) / d h) := by
      rw [ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ by positivity]
      exact Finset.sum_congr rfl fun h _ ↦ by
        rw [Fin.sum_univ_two, ENNReal.ofReal_div_of_pos (Nat.cast_pos.mpr (hd_pos h)),
          Nat.cast_add, ENNReal.ofReal_add (Nat.cast_nonneg _) (Nat.cast_nonneg _),
          ENNReal.ofReal_natCast, ENNReal.ofReal_natCast, ENNReal.ofReal_natCast]
    rw [hcast] at hle_enn
    exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hle_enn
  let Δ : ℝ := η * m + δ
  have hη_pos : 0 < η := by rw [hη_eq]; positivity
  have hΔ_nonneg : 0 ≤ Δ := by positivity
  have hz_bound (v : V_all) := subspace_two_var_local_eval_bound S₀ L' c d hd_pos L_of hL_of_def hL_of_LI
    A hA_def hA_unit A_inv hA_inv_v M_house M_place hM_house_ge1 hM_place_ge1
    hM_place_bound γ η θ δ D Δ hγ_pos hγ_le hD_pos hΔ_nonneg rfl rfl Q
    (fun h ↦ by linarith only [hQ_ge_Qmin h, hQ_min_ge_two]) hd_log_low hd_log_high x hx_dom p hp_bound
    P_int rfl P hP_map hP_hom hP_van I hI_le_δ H rfl hH_hom v
  have hΔ_W : Δ ≤ (2 * ε / (64 * W_abs)) * m := by
    have hη_W : η ≤ ε / (64 * W_abs) := hη_eq ▸ min_le_right _ _
    have h1 : η * m ≤ (ε / (64 * W_abs)) * m := mul_le_mul_of_nonneg_right hη_W (Nat.cast_nonneg m)
    have h2 : (2 * ε / (64 * W_abs)) * m = (ε / (64 * W_abs)) * m + (ε / (64 * W_abs)) * m := by ring
    rw [h2]; dsimp only [Δ, δ] at *; linarith only [h1, hδ_bound]
  exact subspace_two_var_prod_contradiction S₀ c hε hc_weight M_house M_place C_coeff C_log W_abs γ
    hM_house_ge1 hM_place_ge1 hC_coeff_eq hC_coeff_ge1 hC_log_eq (by linarith only [hW_abs_eq])
    hW_abs_ge1 hγ_pos hγ_W D Q_min hD_pos hQ_min_ge_two hlog_Qmin_pos hlog_Qmin_eps Q
    hQ_ge_Qmin hlogQ_pos hQ_mono d hd_pos
    (fun h ↦ by rw [hd_apply]; exact Nat.floor_le (div_nonneg hD_pos.le (hlogQ_pos h).le))
    z Δ hΔ_nonneg hΔ_W hprod_ge_one hz_bound

private lemma subspace_two_var_no_infinite_goodBad {K : Type*} [Field K] [NumberField K]
    (S₀ : Finset (FinitePlace K)) (L' : AbsoluteValue K ℝ → Fin 2 → Dual K (Fin 2 → K))
    {ε : ℝ} (hε : 0 < ε) (Q_red : ℝ)
    (hLI_inf : ∀ v : InfinitePlace K, LinearIndependent K (L' v.1))
    (hLI_fin : ∀ v ∈ S₀, LinearIndependent K (L' v.1))
    (c : AbsoluteValue K ℝ → Fin 2 → ℝ) (hc_weight : approxWeight S₀ c ≤ -(ε / 2))
    (Good : Set (Projectivization K (Fin 2 → K))) (hGoodInf : Good.Infinite)
    (hGood_spec : ∀ p ∈ Good,
      ∃ a : K, a ≠ 0 ∧ a • p.rep ∈ approxDomain S₀ L' c (Height.mulHeight p.rep)) :
    False := by
  classical
  let V_all := InfinitePlace K ⊕ { v : FinitePlace K // v ∈ S₀ }
  let abvOf : V_all → AbsoluteValue K ℝ := Sum.elim (fun v ↦ v.1) (fun v ↦ v.1.1)
  let L_of : V_all → Fin 2 → Dual K (Fin 2 → K) := fun v ↦ L' (abvOf v)
  have hL_of_LI : ∀ v : V_all, LinearIndependent K (L_of v) := by
    rintro (v | ⟨v, hv⟩) <;> [exact hLI_inf v; exact hLI_fin v hv]
  let A : V_all → Matrix (Fin 2) (Fin 2) K := fun v ↦ Matrix.of fun i j ↦ L_of v i (Pi.single j 1)
  have hA_unit (v : V_all) : IsUnit (A v).det := (dual_pair_matrix_inv (L_of v) (hL_of_LI v)).1
  let A_inv : V_all → Matrix (Fin 2) (Fin 2) K := fun v ↦ (A v)⁻¹
  obtain ⟨d₀, M_O, hd₀_ne, hM_O⟩ := exists_denom_clear_matrices A_inv
  let M_house : ℝ := max 1 (Finset.univ.sup' Finset.univ_nonempty fun q : V_all × Fin 2 × Fin 2 ↦
    NumberField.house ((M_O q.1 q.2.1 q.2.2 : 𝓞 K) : K))
  have hM_house_ge1 : 1 ≤ M_house := le_max_left _ _
  have hM_house_bound (v : V_all) (i j : Fin 2) : NumberField.house (((M_O v i j : 𝓞 K) : K)) ≤ M_house :=
    (Finset.le_sup' (fun q : V_all × Fin 2 × Fin 2 ↦
      NumberField.house ((M_O q.1 q.2.1 q.2.2 : 𝓞 K) : K)) (Finset.mem_univ (v, i, j))).trans (le_max_right _ _)
  let M_place : ℝ := max 1 (Finset.univ.sup' Finset.univ_nonempty fun q : V_all × Fin 2 × Fin 2 ↦
    abvOf q.1 (A_inv q.1 q.2.1 q.2.2))
  have hM_place_ge1 : 1 ≤ M_place := le_max_left _ _
  have hM_place_bound (v : V_all) (i j : Fin 2) : abvOf v (A_inv v i j) ≤ M_place :=
    (Finset.le_sup' (fun q : V_all × Fin 2 × Fin 2 ↦ abvOf q.1 (A_inv q.1 q.2.1 q.2.2))
      (Finset.mem_univ (v, i, j))).trans (le_max_right _ _)
  let W_abs : ℝ := approxAbsWeight S₀ c + 1
  have hW_abs_ge1 : 1 ≤ W_abs := by linarith only [approxAbsWeight_nonneg S₀ c]
  let η : ℝ := min (1 / 8) (ε / (64 * W_abs))
  have hη_pos : 0 < η := by positivity
  let γ : ℝ := min (1 / 4) (ε / (64 * W_abs))
  have hγ_pos : 0 < γ := by positivity
  have hγ_le : γ ≤ 1 / 4 := min_le_left _ _
  let r_sys : ℕ := 4 * Fintype.card V_all * finrank ℚ K
  have hr_pos : 0 < r_sys := by
    have : 0 < Fintype.card V_all := by rw [Fintype.card_sum]; exact Nat.add_pos_left Fintype.card_pos _
    have := finrank_pos (R := ℚ) (M := K); positivity
  obtain ⟨m, D_min, hm2, hDmin_pos, hDmin⟩ := exists_m_and_Dmin hr_pos hη_pos (min_le_left _ _)
  have : NeZero m := ⟨by omega⟩
  let σ : ℝ := min (1 / 2) ((ε / (128 * W_abs)) ^ (2 ^ (m - 1)))
  have hσ_pos : 0 < σ := by positivity
  have hσ_le : σ ≤ 1 / 2 := min_le_left _ _
  have hδ_bound : 2 * (m : ℝ) * σ ^ ((1 : ℝ) / 2 ^ (m - 1)) ≤ (ε / (64 * W_abs)) * m := by
    have hpow : σ ^ ((1 : ℝ) / 2 ^ (m - 1)) ≤ ε / (128 * W_abs) := by
      have hcast2 : ((2 ^ (m - 1) : ℕ) : ℝ) = (2 : ℝ) ^ (m - 1) := by push_cast; rfl
      calc σ ^ ((1 : ℝ) / 2 ^ (m - 1))
          = σ ^ ((1 : ℝ) / ((2 ^ (m - 1) : ℕ) : ℝ)) := by rw [hcast2]
        _ ≤ (((ε / (128 * W_abs)) ^ (2 ^ (m - 1)))) ^ ((1 : ℝ) / ((2 ^ (m - 1) : ℕ) : ℝ)) :=
            Real.rpow_le_rpow hσ_pos.le (min_le_right _ _) (by positivity)
        _ = ((ε / (128 * W_abs)) ^ ((2 ^ (m - 1) : ℕ) : ℝ)) ^ ((1 : ℝ) / ((2 ^ (m - 1) : ℕ) : ℝ)) := by
            rw [Real.rpow_natCast]
        _ = ε / (128 * W_abs) := by
            rw [← Real.rpow_mul (by positivity), mul_one_div_cancel (by positivity), Real.rpow_one]
    calc 2 * (m : ℝ) * σ ^ ((1 : ℝ) / 2 ^ (m - 1))
        ≤ 2 * (m : ℝ) * (ε / (128 * W_abs)) := mul_le_mul_of_nonneg_left hpow (by positivity)
      _ = (ε / (64 * W_abs)) * m := by field_simp; ring
  let C_coeff : ℝ := 3 * (64 * M_house * M_place)
  have hC_coeff_ge1 : 1 ≤ C_coeff := by dsimp only [C_coeff]; nlinarith only [hM_house_ge1, hM_place_ge1]
  let C_log : ℝ := (finrank ℚ K : ℝ) * (1 + S₀.card) * Real.log C_coeff
  let C_roth : ℝ := σ⁻¹ * ((finrank ℚ K : ℝ) * Real.log (12 * M_house) + 4 * finrank ℚ K) * m / (1 - γ)
  let Q_min : ℝ := max (max Q_red 2) (Real.exp (max C_roth (32 * C_log / ε + 1)))
  have hQ_min_ge_two : 2 ≤ Q_min := (le_max_right _ _).trans (le_max_left _ _)
  have hlog_Qmin_pos : 0 < Real.log Q_min := Real.log_pos (by linarith only [hQ_min_ge_two])
  have hlog_Qmin_roth : C_roth ≤ Real.log Q_min :=
    (le_max_left _ _).trans ((Real.log_exp _).symm.trans_le (Real.log_le_log (Real.exp_pos _) (le_max_right _ _)))
  have hlog_Qmin_eps : 32 * C_log / ε < Real.log Q_min :=
    ((lt_add_one _).trans_le (le_max_right _ _)).trans_le
      ((Real.log_exp _).symm.trans_le (Real.log_le_log (Real.exp_pos _) (le_max_right _ _)))
  have hstep (B : ℝ) : ∃ p ∈ Good, B < Height.mulHeight p.rep := by
    by_contra hnone; push Not at hnone
    exact hGoodInf ((finite_projectivization_mulHeight_le (K := K) B).subset hnone)
  choose next_p hnext_mem hnext_gt using hstep
  let p_seq : ℕ → Projectivization K (Fin 2 → K) :=
    Nat.rec (next_p Q_min) fun _ prev ↦ next_p (Real.exp ((2 / σ) * Real.log (Height.mulHeight prev.rep)))
  have hp_mem (n : ℕ) : p_seq n ∈ Good := by
    induction n with | zero => exact hnext_mem Q_min | succ n _ => exact hnext_mem _
  have hQ0_ge : Q_min < Height.mulHeight (p_seq 0).rep := hnext_gt Q_min
  have hQ_step (n : ℕ) :
      (2 / σ) * Real.log (Height.mulHeight (p_seq n).rep) <
        Real.log (Height.mulHeight (p_seq (n + 1)).rep) := by
    have hlt : Real.exp ((2 / σ) * Real.log (Height.mulHeight (p_seq n).rep)) <
        Height.mulHeight (p_seq (n + 1)).rep := hnext_gt _
    exact (Real.log_exp _).symm.trans_lt (Real.log_lt_log (Real.exp_pos _) hlt)
  let Q : Fin m → ℝ := fun h ↦ Height.mulHeight (p_seq h).rep
  have h2σ : 1 ≤ 2 / σ := (le_div_iff₀ hσ_pos).mpr (by linarith only [hσ_le])
  have hQ_seq_mono : ∀ ⦃a b : ℕ⦄, a ≤ b →
      Real.log (Height.mulHeight (p_seq a).rep) ≤ Real.log (Height.mulHeight (p_seq b).rep) := by
    intro a b hab
    induction b generalizing a with
    | zero => rw [Nat.le_zero.mp hab]
    | succ b ih =>
      rcases eq_or_lt_of_le hab with rfl | hlt
      · exact le_rfl
      · have hih := ih (Nat.lt_succ_iff.mp hlt)
        have hpos0 : 0 < Real.log (Height.mulHeight (p_seq 0).rep) :=
          hlog_Qmin_pos.trans (Real.log_lt_log (by linarith only [hQ_min_ge_two]) hQ0_ge)
        have hposb : 0 < Real.log (Height.mulHeight (p_seq b).rep) := hpos0.trans_le (ih (Nat.zero_le b))
        exact hih.trans ((le_mul_of_one_le_left hposb.le h2σ).trans (hQ_step b).le)
  have hQ_mono : ∀ ⦃a b : Fin m⦄, (a : ℕ) ≤ b → Real.log (Q a) ≤ Real.log (Q b) := fun _ _ h ↦ hQ_seq_mono h
  have hQ_ge_Qmin (h : Fin m) : Q_min < Q h := by
    have hlog0 : Real.log Q_min < Real.log (Q h) :=
      (Real.log_lt_log (by linarith only [hQ_min_ge_two]) hQ0_ge).trans_le (hQ_seq_mono (Nat.zero_le h))
    have hQ_pos : 0 < Q h := by
      rcases eq_or_lt_of_le (Nat.zero_le (h : ℕ)) with h0 | hpos
      · exact (by linarith only [hQ_min_ge_two] : 0 < Q_min).trans_le (by
          show Q_min ≤ Height.mulHeight (p_seq h).rep; rw [← h0]; exact hQ0_ge.le)
      · obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hpos.ne'
        have hk_gt := (hnext_gt (Real.exp ((2 / σ) * Real.log (Height.mulHeight (p_seq k).rep)))).le
        exact (Real.exp_pos _).trans_le (by simpa [Q, hk] using hk_gt)
    exact (Real.log_lt_log_iff (by linarith only [hQ_min_ge_two]) hQ_pos).mp hlog0
  have hlogQ_pos (h : Fin m) : 0 < Real.log (Q h) :=
    hlog_Qmin_pos.trans (Real.log_lt_log (by linarith only [hQ_min_ge_two]) (hQ_ge_Qmin h))
  let x : Fin m → Fin 2 → K := fun h ↦ (hGood_spec _ (hp_mem h)).choose • (p_seq h).rep
  have hx_dom (h : Fin m) : x h ∈ approxDomain S₀ L' c (Q h) := (hGood_spec _ (hp_mem h)).choose_spec.2
  have hx_ne (h : Fin m) : x h ≠ 0 :=
    smul_ne_zero (hGood_spec _ (hp_mem h)).choose_spec.1 (Projectivization.rep_ne_zero _)
  have hx_height (h : Fin m) : Height.mulHeight (x h) = Q h :=
    mulHeight_smul_eq_mulHeight _ (hGood_spec _ (hp_mem h)).choose_spec.1
  let last : Fin m := ⟨m - 1, by omega⟩
  let D_base : ℝ := max (D_min : ℝ) (max (1 / γ) (2 / σ)) + 1
  let D : ℝ := D_base * Real.log (Q last)
  have hD_base_ge : 1 ≤ D_base := by linarith only [show (0 : ℝ) ≤ max (D_min : ℝ) (max (1 / γ) (2 / σ)) by positivity]
  have hD_pos : 0 < D := mul_pos (by positivity) (hlogQ_pos last)
  have hD_div_ge (h : Fin m) : D_base ≤ D / Real.log (Q h) :=
    (le_div_iff₀ (hlogQ_pos h)).mpr (mul_le_mul_of_nonneg_left (hQ_mono (Nat.le_pred_of_lt h.isLt)) (by positivity))
  let d : Fin m → ℕ := fun h ↦ Nat.floor (D / Real.log (Q h))
  have hd_ge_Dmin (h : Fin m) : D_min ≤ d h := Nat.le_floor
    (((le_max_left _ _).trans (le_add_of_le_of_nonneg le_rfl zero_le_one)).trans (hD_div_ge h))
  have hd_pos (h : Fin m) : 0 < d h := hDmin_pos.trans_le (hd_ge_Dmin h)
  have hd_log_high (h : Fin m) : (d h : ℝ) * Real.log (Q h) ≤ D :=
    (le_div_iff₀ (hlogQ_pos h)).mp (Nat.floor_le (div_nonneg hD_pos.le (hlogQ_pos h).le))
  have hd_log_low (h : Fin m) : (1 - γ) * D ≤ (d h : ℝ) * Real.log (Q h) := by
    have hfl := Nat.sub_one_lt_floor (D / Real.log (Q h))
    have h1 : D - Real.log (Q h) < (d h : ℝ) * Real.log (Q h) := by
      have := mul_lt_mul_of_pos_right hfl (hlogQ_pos h)
      rwa [sub_mul, one_mul, div_mul_cancel₀ _ (hlogQ_pos h).ne'] at this
    have hd_inv_γ : 1 / γ ≤ d h := by
      have hγ_base : 1 / γ + 1 ≤ D_base := by
        linarith only [(le_max_left (1 / γ) (2 / σ)).trans (le_max_right (D_min : ℝ) _)]
      linarith only [hγ_base, hD_div_ge h, hfl]
    have hγdh : 1 ≤ γ * (d h : ℝ) := by
      simpa [mul_inv_cancel₀ hγ_pos.ne'] using mul_le_mul_of_nonneg_left hd_inv_γ hγ_pos.le
    have h2 : Real.log (Q h) ≤ γ * D := calc
      Real.log (Q h) ≤ (γ * (d h : ℝ)) * Real.log (Q h) := le_mul_of_one_le_left (hlogQ_pos h).le hγdh
      _ = γ * ((d h : ℝ) * Real.log (Q h)) := by ring
      _ ≤ γ * D := mul_le_mul_of_nonneg_left (hd_log_high h) hγ_pos.le
    linarith only [h1, h2]
  have hd_ratio (h h' : Fin m) (hh' : (h' : ℕ) = h + 1) : (d h' : ℝ) ≤ σ * d h := by
    have hstep_log : (2 / σ) * Real.log (Q h) ≤ Real.log (Q h') := by
      simpa [Q, hh'] using (hQ_step h.1).le
    have hd_half : (D / Real.log (Q h)) / 2 ≤ d h := by
      have h2σ_D : 2 / σ ≤ D / Real.log (Q h) :=
        (((le_max_right _ _).trans (le_max_right _ _)).trans
          (le_add_of_le_of_nonneg le_rfl zero_le_one)).trans (hD_div_ge h)
      have h2_le : 2 ≤ D / Real.log (Q h) :=
        ((le_div_iff₀ hσ_pos).mpr (by nlinarith only [hσ_le])).trans h2σ_D
      linarith only [h2_le, Nat.sub_one_lt_floor (D / Real.log (Q h))]
    calc (d h' : ℝ) ≤ D / Real.log (Q h') := Nat.floor_le (div_nonneg hD_pos.le (hlogQ_pos h').le)
      _ ≤ D / ((2 / σ) * Real.log (Q h)) :=
          div_le_div_of_nonneg_left hD_pos.le (mul_pos (div_pos (by norm_num) hσ_pos) (hlogQ_pos h)) hstep_log
      _ = σ * ((D / Real.log (Q h)) / 2) := by field_simp
      _ ≤ σ * d h := mul_le_mul_of_nonneg_left hd_half hσ_pos.le
  exact subspace_two_var_siegel_roth_contradiction S₀ L' hε c hc_weight L_of (fun _ ↦ rfl) hL_of_LI
    A (fun _ ↦ rfl) hA_unit A_inv (fun _ ↦ rfl) d₀ M_O hd₀_ne hM_O M_house M_place hM_house_ge1
    hM_house_bound hM_place_ge1 hM_place_bound W_abs rfl hW_abs_ge1 η γ rfl hγ_pos hγ_le
    (min_le_right _ _) hDmin σ hσ_pos hσ_le hδ_bound C_coeff C_log C_roth Q_min rfl hC_coeff_ge1
    rfl rfl hQ_min_ge_two hlog_Qmin_pos hlog_Qmin_roth hlog_Qmin_eps Q hQ_ge_Qmin
    hlogQ_pos hQ_mono x hx_dom hx_ne hx_height D hD_pos d (fun _ ↦ rfl) hd_ge_Dmin hd_pos hd_log_low
    hd_log_high hd_ratio

/-- **Two-variable Subspace Theorem** over an arbitrary number field `K`.
If `L` is a family of linearly independent pairs of linear forms at the finite sets `Sinf` of
infinite places and `Sfin` of finite places of `K`, and `ε > 0`, then all nonzero vectors
`x : Fin 2 → K` satisfying `L v i x ≠ 0` (for `v ∈ Sinf ∪ Sfin`) and
`approxProd Sinf Sfin id L x ≤ Height.mulHeight x ^ (-2 - ε)` lie in a finite union of proper
`K`-subspaces of `Fin 2 → K`. -/
theorem subspace_two_var {K : Type*} [Field K] [NumberField K]
    (Sinf : Finset (InfinitePlace K)) (Sfin : Finset (FinitePlace K))
    (L : AbsoluteValue K ℝ → Fin 2 → Dual K (Fin 2 → K))
    (hLinf : ∀ v ∈ Sinf, LinearIndependent K (L v.1))
    (hLfin : ∀ v ∈ Sfin, LinearIndependent K (L v.1))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ T : Finset (Submodule K (Fin 2 → K)),
      (∀ W ∈ T, W < ⊤) ∧
      ∀ x : Fin 2 → K, x ≠ 0 →
        (∀ v ∈ Sinf, ∀ i, L v.1 i x ≠ 0) →
        (∀ v ∈ Sfin, ∀ i, L v.1 i x ≠ 0) →
        approxProd Sinf Sfin id L x ≤ Height.mulHeight x ^ (-2 - ε) →
        ∃ W ∈ T, x ∈ W := by
  classical
  obtain ⟨S₀, L', T_c, Q_red, hSfin_sub, hL'inf, hL'fin, hL'inf_out, hL'fin_out, hweight_c, hred⟩ :=
    exists_forall_approxProd_le_imp Sinf Sfin L hε
  have hproj_LI : LinearIndependent K (LinearMap.proj : Fin 2 → Dual K (Fin 2 → K)) :=
    Fintype.linearIndependent_iff.mpr fun g hg i ↦ by
      have h := LinearMap.congr_fun hg (Pi.single i 1)
      fin_cases i <;> simpa [Fin.sum_univ_two] using h
  have hLI_inf (v : InfinitePlace K) : LinearIndependent K (L' v.1) := by
    by_cases hv : v ∈ Sinf
    · rw [hL'inf v hv]; exact hLinf v hv
    · rw [show L' v.1 = LinearMap.proj from funext fun i ↦ hL'inf_out v hv i]; exact hproj_LI
  have hLI_fin (v : FinitePlace K) (hv : v ∈ S₀) : LinearIndependent K (L' v.1) := by
    by_cases hv' : v ∈ Sfin
    · rw [hL'fin v hv']; exact hLfin v hv'
    · rw [show L' v.1 = LinearMap.proj from funext fun i ↦ hL'fin_out v hv hv' i]; exact hproj_LI
  let hypInf := (Finset.univ ×ˢ (Finset.univ : Finset (Fin 2))).image
    fun q : InfinitePlace K × Fin 2 ↦ LinearMap.ker (L' q.1.1 q.2)
  let hypFin := (S₀ ×ˢ (Finset.univ : Finset (Fin 2))).image
    fun q : FinitePlace K × Fin 2 ↦ LinearMap.ker (L' q.1.1 q.2)
  let T₀ : Finset (Submodule K (Fin 2 → K)) := hypInf ∪ hypFin
  have hT₀_lt : ∀ W ∈ T₀, W < ⊤ := by
    intro W hW
    rcases Finset.mem_union.mp hW with hW | hW
    · obtain ⟨⟨v, i⟩, _, rfl⟩ := Finset.mem_image.mp hW
      exact lt_top_iff_ne_top.mpr fun hker ↦ (hLI_inf v).ne_zero i (LinearMap.ker_eq_top.mp hker)
    · obtain ⟨⟨v, i⟩, hmem, rfl⟩ := Finset.mem_image.mp hW
      exact lt_top_iff_ne_top.mpr fun hker ↦
        (hLI_fin v (Finset.mem_product.mp hmem).1).ne_zero i (LinearMap.ker_eq_top.mp hker)
  let Bad : Set (Projectivization K (Fin 2 → K)) :=
    { p | (∀ W ∈ T₀, p.rep ∉ W) ∧
      approxProd Sinf Sfin id L p.rep ≤ Height.mulHeight p.rep ^ (-2 - ε) }
  by_cases hBad_fin : Bad.Finite
  · refine ⟨T₀ ∪ hBad_fin.toFinset.image (fun p ↦ Submodule.span K {p.rep}), ?_, ?_⟩
    · intro W hW
      rcases Finset.mem_union.mp hW with hW | hW
      · exact hT₀_lt W hW
      · obtain ⟨p, _, rfl⟩ := Finset.mem_image.mp hW
        refine lt_top_iff_ne_top.mpr fun htop ↦ ?_
        have hfin : Module.finrank K (Submodule.span K ({p.rep} : Set (Fin 2 → K))) ≤ 1 :=
          (finrank_span_le_card ({p.rep} : Set (Fin 2 → K))).trans (by simp)
        rw [htop, finrank_top, Module.finrank_fin_fun] at hfin; omega
    · intro x hx0 _ _ happrox
      by_cases hx_hyp : ∃ W ∈ T₀, x ∈ W
      · obtain ⟨W, hW, hxW⟩ := hx_hyp; exact ⟨W, Finset.mem_union_left _ hW, hxW⟩
      · push Not at hx_hyp
        let p := Projectivization.mk K x hx0
        obtain ⟨c_sc, hc_eq⟩ := (Projectivization.mk_eq_mk_iff K p.rep x _ _).mp (Projectivization.mk_rep p)
        have hc_ne : (c_sc : K) ≠ 0 := Units.ne_zero c_sc
        have hx_eq : x = (c_sc⁻¹ : Kˣ) • p.rep := by rw [← hc_eq, inv_smul_smul]
        have hp_bad : p ∈ Bad := ⟨fun W hW hxW ↦ hx_hyp W hW (hx_eq ▸ Submodule.smul_mem W _ hxW), by
          have hid : ∀ v : AbsoluteValue K ℝ, (id v).LiesOver v := fun _ ↦ ⟨by ext; simp⟩
          rwa [← hc_eq, Units.smul_def, approxProd_smul (fun v _ ↦ hid v.1) (fun v _ ↦ hid v.1) hc_ne,
            mulHeight_smul_eq_mulHeight x hc_ne]⟩
        exact ⟨Submodule.span K {p.rep},
          Finset.mem_union_right _ (Finset.mem_image_of_mem _ (hBad_fin.mem_toFinset.mpr hp_bad)),
          hx_eq ▸ Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton _))⟩
  exfalso
  let GoodBad (c : AbsoluteValue K ℝ → Fin 2 → ℝ) : Set (Projectivization K (Fin 2 → K)) :=
    { p | p ∈ Bad ∧ Q_red ≤ Height.mulHeight p.rep ∧
      ∃ a : K, a ≠ 0 ∧ a • p.rep ∈ approxDomain S₀ L' c (Height.mulHeight p.rep) }
  have hcover : (Bad ∩ { p | Q_red ≤ Height.mulHeight p.rep }) ⊆ ⋃ c ∈ T_c, GoodBad c := by
    intro p ⟨hpBad, hpQ⟩
    have hker_inf (v : InfinitePlace K) (i : Fin 2) : L' v.1 i p.rep ≠ 0 := fun hi ↦
      hpBad.1 _ (Finset.mem_union_left hypFin (Finset.mem_image.mpr ⟨(v, i), by simp, rfl⟩)) hi
    have hker_fin (v : FinitePlace K) (hv : v ∈ S₀) (i : Fin 2) : L' v.1 i p.rep ≠ 0 := fun hi ↦
      hpBad.1 _ (Finset.mem_union_right hypInf (Finset.mem_image.mpr ⟨(v, i), by simp [hv], rfl⟩)) hi
    obtain ⟨a, ha, c, hcT, hdom⟩ :=
      hred p.rep (Projectivization.rep_ne_zero p) hpQ hker_inf hker_fin (by simpa using hpBad.2)
    exact Set.mem_iUnion₂.mpr ⟨c, hcT, hpBad, hpQ, a, ha, hdom⟩
  have hinf_above : (Bad ∩ { p | Q_red ≤ Height.mulHeight p.rep }).Infinite := fun hfin ↦ hBad_fin <| by
    have hfin_lt : { p : Projectivization K (Fin 2 → K) | Height.mulHeight p.rep < Q_red }.Finite :=
      (finite_projectivization_mulHeight_le (K := K) Q_red).subset fun p (hp : Height.mulHeight p.rep < Q_red) ↦ hp.le
    exact (hfin.union hfin_lt).subset fun p hp ↦ by
      by_cases hq : Q_red ≤ Height.mulHeight p.rep
      · exact Or.inl ⟨hp, hq⟩
      · exact Or.inr (lt_of_not_ge hq)
  obtain ⟨c, hcT, hGoodInf⟩ : ∃ c ∈ T_c, (GoodBad c).Infinite := by
    by_contra hnone; push Not at hnone
    exact hinf_above ((Set.Finite.biUnion (Finset.finite_toSet T_c) hnone).subset hcover)
  exact subspace_two_var_no_infinite_goodBad S₀ L' hε Q_red hLI_inf hLI_fin c (hweight_c c hcT)
    (GoodBad c) hGoodInf fun p hp ↦ hp.2.2

/-! ## Section 3: Finiteness of Solutions to the `S`-Unit Equation -/

private lemma exists_finset_cube_reps {G : Type*} [CommGroup G] [Group.FG G] :
    ∃ R : Finset G, ∀ g : G, ∃ r ∈ R, ∃ y : G, g = r * y ^ 3 := by
  classical
  obtain ⟨_, S_gen, -, hS_gen⟩ := Group.fg_iff'.mp (‹Group.FG G›)
  let R : Finset G := (Finset.univ : Finset (S_gen → Fin 3)).image fun e ↦
    ∏ s : S_gen, (s : G) ^ (e s : ℕ)
  have hmul_eq (e₁ e₂ : S_gen → Fin 3) (y₁ y₂ : G) :
      ((∏ s : S_gen, (s : G) ^ (e₁ s : ℕ)) * y₁ ^ 3) *
        ((∏ s : S_gen, (s : G) ^ (e₂ s : ℕ)) * y₂ ^ 3) =
        (∏ s : S_gen, (s : G) ^ (((e₁ s : ℕ) + (e₂ s : ℕ)) % 3)) *
          ((∏ s : S_gen, (s : G) ^ (((e₁ s : ℕ) + (e₂ s : ℕ)) / 3)) * y₁ * y₂) ^ 3 := calc
    _ = (∏ s : S_gen, (s : G) ^ ((e₁ s : ℕ) + (e₂ s : ℕ))) * (y₁ * y₂) ^ 3 := by
        simp only [pow_add, Finset.prod_mul_distrib, mul_pow]; ac_rfl
    _ = (∏ s : S_gen, ((s : G) ^ (((e₁ s : ℕ) + (e₂ s : ℕ)) % 3) *
          ((s : G) ^ (((e₁ s : ℕ) + (e₂ s : ℕ)) / 3)) ^ 3)) * (y₁ * y₂) ^ 3 := by
        congr 1; exact Finset.prod_congr rfl fun s _ ↦ by
          rw [← pow_mul, ← pow_add, mul_comm _ 3, Nat.mod_add_div]
    _ = _ := by simp only [Finset.prod_mul_distrib, Finset.prod_pow, mul_pow]; ac_rfl
  let H : Subgroup G :=
    { carrier := { x : G | ∃ e : S_gen → Fin 3, ∃ y : G,
        x = (∏ s : S_gen, (s : G) ^ (e s : ℕ)) * y ^ 3 }
      one_mem' := ⟨fun _ ↦ 0, 1, by simp⟩
      mul_mem' := by
        rintro _ _ ⟨e₁, y₁, rfl⟩ ⟨e₂, y₂, rfl⟩
        exact ⟨fun s ↦ ⟨((e₁ s : ℕ) + (e₂ s : ℕ)) % 3, Nat.mod_lt _ (by norm_num)⟩,
          _, hmul_eq e₁ e₂ y₁ y₂⟩
      inv_mem' := by
        rintro a ⟨e, y, ha⟩
        refine ⟨fun s ↦ ⟨((e s : ℕ) + (e s : ℕ)) % 3, Nat.mod_lt _ (by norm_num)⟩,
          (∏ s : S_gen, (s : G) ^ (((e s : ℕ) + (e s : ℕ)) / 3)) * y * y * a⁻¹, ?_⟩
        calc a⁻¹ = (a * a) * (a⁻¹) ^ 3 := by group
          _ = ((∏ s : S_gen, (s : G) ^ (((e s : ℕ) + (e s : ℕ)) % 3)) *
                ((∏ s : S_gen, (s : G) ^ (((e s : ℕ) + (e s : ℕ)) / 3)) * y * y) ^ 3) * (a⁻¹) ^ 3 := by
              rw [ha, hmul_eq e e y y]
          _ = _ := by rw [mul_assoc, ← mul_pow] }
  have hclosure : (⊤ : Subgroup G) ≤ H := by
    rw [← hS_gen, Subgroup.closure_le]
    intro s hs
    refine ⟨fun t ↦ if (t : G) = s then ⟨1, by norm_num⟩ else 0, 1, ?_⟩
    rw [one_pow, mul_one, eq_comm, Finset.prod_eq_single ⟨s, hs⟩] <;> simp_all [Subtype.ext_iff]
  exact ⟨R, fun g ↦ let ⟨e, y, hy⟩ := hclosure (Subgroup.mem_top g)
    ⟨_, Finset.mem_image_of_mem _ (Finset.mem_univ e), y, hy⟩⟩

private lemma cubic_approxProd_bound {F : Type*} [Field F] [NumberField F]
    (S_F : Finset (FinitePlace F)) (α : Fin 3 → F)
    (hα_diff_ne : ∀ i j : Fin 3, i ≠ j → α i - α j ≠ 0)
    (aF b_div_a : F) (haF : aF ≠ 0)
    (hα_prod : ∀ x y : F, x ^ 3 + b_div_a * y ^ 3 = ∏ j : Fin 3, (x - α j * y))
    (f_idx : (InfinitePlace F ⊕ { v : FinitePlace F // v ∈ S_F }) → Fin 3)
    (L_f : AbsoluteValue F ℝ → Fin 2 → Dual F (Fin 2 → F))
    (hL_inf0 : ∀ v : InfinitePlace F, L_f v.1 0 = LinearMap.proj 0 - α (f_idx (Sum.inl v)) • LinearMap.proj 1)
    (hL_inf1 : ∀ v : InfinitePlace F, L_f v.1 1 = LinearMap.proj 1)
    (hL_fin0 : ∀ v : { w : FinitePlace F // w ∈ S_F }, L_f v.1.1 0 = LinearMap.proj 0 - α (f_idx (Sum.inr v)) • LinearMap.proj 1)
    (hL_fin1 : ∀ v : { w : FinitePlace F // w ∈ S_F }, L_f v.1.1 1 = LinearMap.proj 1)
    (c_place : (InfinitePlace F ⊕ { v : FinitePlace F // v ∈ S_F }) → ℝ)
    (hc_def : ∀ v, c_place v =
      ((Sum.elim (fun w : InfinitePlace F ↦ w.1) (fun w : { v : FinitePlace F // v ∈ S_F } ↦ w.1.1) v) aF)⁻¹ *
        (Finset.univ.sup' Finset.univ_nonempty fun k : Fin 3 × Fin 3 ↦
          if k.1 = k.2 then 1
          else ((Sum.elim (fun w : InfinitePlace F ↦ w.1) (fun w : { v : FinitePlace F // v ∈ S_F } ↦ w.1.1) v)
            (α k.2 - α k.1))⁻¹ *
            max 2 ((Sum.elim (fun w : InfinitePlace F ↦ w.1) (fun w : { v : FinitePlace F // v ∈ S_F } ↦ w.1.1) v) (α k.2) +
              (Sum.elim (fun w : InfinitePlace F ↦ w.1) (fun w : { v : FinitePlace F // v ∈ S_F } ↦ w.1.1) v) (α k.1))) ^ 2)
    (hc_place_pos : ∀ v, 0 < c_place v)
    (C_prod : ℝ)
    (hC_def : C_prod = (∏ w : InfinitePlace F, c_place (Sum.inl w) ^ w.mult) *
      ∏ w ∈ S_F.attach, c_place (Sum.inr ⟨w.1, w.2⟩))
    (hC_prod_pos : 0 < C_prod)
    (x' y' : F) (hy'0 : y' ≠ 0) (hcubic : aF * (x' ^ 3 + b_div_a * y' ^ 3) = 1)
    (hmulH_eq : Height.mulHeight ![x', y'] =
      (∏ w : InfinitePlace F, (⨆ j : Fin 2, w ((![x', y'] : Fin 2 → F) j)) ^ w.mult) *
        ∏ w ∈ S_F, ⨆ j : Fin 2, w ((![x', y'] : Fin 2 → F) j))
    (hy'_prod : (∏ w : InfinitePlace F, w y' ^ w.mult) * ∏ w ∈ S_F, w y' = 1)
    (hp_min : ∀ v : InfinitePlace F ⊕ { w : FinitePlace F // w ∈ S_F }, ∀ k : Fin 3,
      (Sum.elim (fun w : InfinitePlace F ↦ w.1) (fun w : { w : FinitePlace F // w ∈ S_F } ↦ w.1.1) v)
        (x' - α (f_idx v) * y') ≤
      (Sum.elim (fun w : InfinitePlace F ↦ w.1) (fun w : { w : FinitePlace F // w ∈ S_F } ↦ w.1.1) v)
        (x' - α k * y'))
    (hH_ge : max 1 (C_prod ^ (2 / 3 : ℝ)) ≤ Height.mulHeight ![x', y']) :
    approxProd Finset.univ S_F id L_f ![x', y'] ≤
      Height.mulHeight ![x', y'] ^ (-2 - (1 / 2 : ℝ)) := by
  let V_F := InfinitePlace F ⊕ { v : FinitePlace F // v ∈ S_F }
  let abvF : V_F → AbsoluteValue F ℝ :=
    Sum.elim (fun w : InfinitePlace F ↦ w.1) (fun w : { v : FinitePlace F // v ∈ S_F } ↦ w.1.1)
  let z : Fin 2 → F := ![x', y']
  have hfac (v : V_F) :
      abvF v (x' - α (f_idx v) * y') ≤ c_place v * (⨆ j : Fin 2, abvF v (z j)) ^ (-2 : ℝ) := by
    let j₀ := f_idx v
    let C_sup : ℝ := Finset.univ.sup' Finset.univ_nonempty fun k : Fin 3 × Fin 3 ↦
      if k.1 = k.2 then (1 : ℝ)
      else (abvF v (α k.2 - α k.1))⁻¹ * max 2 (abvF v (α k.2) + abvF v (α k.1))
    have hC_sup_pos : 0 < C_sup := lt_of_lt_of_le zero_lt_one
      (Finset.le_sup'_of_le _ (Finset.mem_univ ((0, 0) : Fin 3 × Fin 3)) (by simp))
    have hk_le (k : Fin 3) (hk : k ∈ Finset.univ.erase j₀) :
        ⨆ j : Fin 2, abvF v (z j) ≤ C_sup * abvF v (x' - α k * y') := by
      have hne : j₀ ≠ k := (Finset.mem_erase.mp hk).1.symm
      have hdiff_pos : 0 < abvF v (α k - α j₀) := (abvF v).pos_iff.mpr (hα_diff_ne k j₀ hne.symm)
      have hmin_k : abvF v (x' - α j₀ * y') ≤ abvF v (x' - α k * y') := hp_min v k
      have hy_bound : abvF v ((α k - α j₀) * y') ≤ 2 * abvF v (x' - α k * y') := by
        rw [show (α k - α j₀) * y' = (x' - α j₀ * y') + -(x' - α k * y') by ring]
        calc abvF v ((x' - α j₀ * y') + -(x' - α k * y'))
            ≤ abvF v (x' - α j₀ * y') + abvF v (-(x' - α k * y')) := (abvF v).add_le _ _
          _ = abvF v (x' - α j₀ * y') + abvF v (x' - α k * y') := by rw [(abvF v).map_neg]
          _ ≤ 2 * abvF v (x' - α k * y') := by linarith
      have hx_bound : abvF v ((α k - α j₀) * x') ≤
          (abvF v (α k) + abvF v (α j₀)) * abvF v (x' - α k * y') := by
        rw [show (α k - α j₀) * x' = α k * (x' - α j₀ * y') + -(α j₀ * (x' - α k * y')) by ring]
        calc abvF v (α k * (x' - α j₀ * y') + -(α j₀ * (x' - α k * y')))
            ≤ abvF v (α k * (x' - α j₀ * y')) + abvF v (-(α j₀ * (x' - α k * y'))) := (abvF v).add_le _ _
          _ = abvF v (α k) * abvF v (x' - α j₀ * y') + abvF v (α j₀) * abvF v (x' - α k * y') := by
              rw [(abvF v).map_neg, map_mul, map_mul]
          _ ≤ abvF v (α k) * abvF v (x' - α k * y') + abvF v (α j₀) * abvF v (x' - α k * y') := by gcongr
          _ = (abvF v (α k) + abvF v (α j₀)) * abvF v (x' - α k * y') := by ring
      have hC_k : (abvF v (α k - α j₀))⁻¹ * max 2 (abvF v (α k) + abvF v (α j₀)) ≤ C_sup :=
        (le_of_eq (by simp [hne])).trans (Finset.le_sup' (fun q : Fin 3 × Fin 3 ↦
          if q.1 = q.2 then (1 : ℝ)
          else (abvF v (α q.2 - α q.1))⁻¹ * max 2 (abvF v (α q.2) + abvF v (α q.1)))
          (Finset.mem_univ (j₀, k)))
      refine ciSup_le fun j ↦ ?_
      fin_cases j
      · rw [map_mul] at hx_bound
        calc abvF v (z 0) = (abvF v (α k - α j₀))⁻¹ * (abvF v (α k - α j₀) * abvF v x') := by simp [z]; field_simp
          _ ≤ (abvF v (α k - α j₀))⁻¹ * ((abvF v (α k) + abvF v (α j₀)) * abvF v (x' - α k * y')) :=
              mul_le_mul_of_nonneg_left hx_bound (by positivity)
          _ = ((abvF v (α k - α j₀))⁻¹ * (abvF v (α k) + abvF v (α j₀))) * abvF v (x' - α k * y') := by ring
          _ ≤ ((abvF v (α k - α j₀))⁻¹ * max 2 (abvF v (α k) + abvF v (α j₀))) * abvF v (x' - α k * y') := by
              gcongr; exact le_max_right _ _
          _ ≤ C_sup * abvF v (x' - α k * y') := by gcongr
      · rw [map_mul] at hy_bound
        calc abvF v (z 1) = (abvF v (α k - α j₀))⁻¹ * (abvF v (α k - α j₀) * abvF v y') := by simp [z]; field_simp
          _ ≤ (abvF v (α k - α j₀))⁻¹ * (2 * abvF v (x' - α k * y')) :=
              mul_le_mul_of_nonneg_left hy_bound (by positivity)
          _ = ((abvF v (α k - α j₀))⁻¹ * 2) * abvF v (x' - α k * y') := by ring
          _ ≤ ((abvF v (α k - α j₀))⁻¹ * max 2 (abvF v (α k) + abvF v (α j₀))) * abvF v (x' - α k * y') := by
              gcongr; exact le_max_left _ _
          _ ≤ C_sup * abvF v (x' - α k * y') := by gcongr
    have hprod_eq1 : aF * (x' - α j₀ * y') * ∏ k ∈ Finset.univ.erase j₀, (x' - α k * y') = 1 := by
      rw [mul_assoc, Finset.mul_prod_erase Finset.univ (fun j ↦ x' - α j * y') (Finset.mem_univ j₀),
        ← hα_prod x' y', hcubic]
    have hprod_abv : abvF v aF * abvF v (x' - α j₀ * y') *
        ∏ k ∈ Finset.univ.erase j₀, abvF v (x' - α k * y') = 1 := by
      simpa [map_mul, map_prod, map_one] using congrArg (abvF v) hprod_eq1
    have hsup_pos : 0 < ⨆ j : Fin 2, abvF v (z j) :=
      ((abvF v).pos_iff.mpr hy'0).trans_le (Finite.le_ciSup_of_le (f := fun j : Fin 2 ↦ abvF v (z j)) 1 le_rfl)
    have hcard2 : (Finset.univ.erase j₀).card = 2 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ j₀), Finset.card_fin]
    have hrest_ge : (⨆ j : Fin 2, abvF v (z j)) ^ 2 ≤
        C_sup ^ 2 * ∏ k ∈ Finset.univ.erase j₀, abvF v (x' - α k * y') := calc
      (⨆ j : Fin 2, abvF v (z j)) ^ 2
          = ∏ _k ∈ Finset.univ.erase j₀, ⨆ j : Fin 2, abvF v (z j) := by rw [Finset.prod_const, hcard2]
        _ ≤ ∏ k ∈ Finset.univ.erase j₀, (C_sup * abvF v (x' - α k * y')) :=
            Finset.prod_le_prod₀ (fun _ _ ↦ hsup_pos.le) hk_le
        _ = C_sup ^ 2 * ∏ k ∈ Finset.univ.erase j₀, abvF v (x' - α k * y') := by
            rw [Finset.prod_mul_distrib, Finset.prod_const, hcard2]
    have ha_pos : 0 < abvF v aF := (abvF v).pos_iff.mpr haF
    have hmul_le1 : abvF v aF * abvF v (x' - α j₀ * y') *
        (C_sup⁻¹ ^ 2 * (⨆ j : Fin 2, abvF v (z j)) ^ 2) ≤ 1 := by
      rw [← hprod_abv]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      rw [inv_pow, mul_comm, ← div_eq_mul_inv, div_le_iff₀ (pow_pos hC_sup_pos 2)]
      linarith
    rw [hc_def v, show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg hsup_pos.le,
      Real.rpow_natCast, ← div_eq_mul_inv, le_div_iff₀ (pow_pos hsup_pos 2)]
    have ha_ne : abvF v aF ≠ 0 := ha_pos.ne'
    have hC_ne : C_sup ≠ 0 := hC_sup_pos.ne'
    calc abvF v (x' - α j₀ * y') * (⨆ j : Fin 2, abvF v (z j)) ^ 2
        = (abvF v aF)⁻¹ * C_sup ^ 2 *
            (abvF v aF * abvF v (x' - α j₀ * y') *
              (C_sup⁻¹ ^ 2 * (⨆ j : Fin 2, abvF v (z j)) ^ 2)) := by field_simp
      _ ≤ (abvF v aF)⁻¹ * C_sup ^ 2 * 1 := mul_le_mul_of_nonneg_left hmul_le1 (by positivity)
      _ = (abvF v aF)⁻¹ * C_sup ^ 2 := mul_one _
  have hL_eval (v : V_F) (h0 : L_f (abvF v) 0 z = x' - α (f_idx v) * y')
      (h1 : L_f (abvF v) 1 z = y') :
      ∏ i : Fin 2, (abvF v) (L_f (abvF v) i fun j ↦ z j) / ⨆ j : Fin 2, (abvF v) (z j) ≤
        (c_place v * (abvF v) y') / (⨆ j : Fin 2, (abvF v) (z j)) ^ 4 := by
    rw [Fin.prod_univ_two]
    change ((abvF v) (L_f (abvF v) 0 z) / ⨆ j : Fin 2, (abvF v) (z j)) *
        ((abvF v) (L_f (abvF v) 1 z) / ⨆ j : Fin 2, (abvF v) (z j)) ≤ _
    rw [h0, h1]
    have hsup_pos : 0 < ⨆ j : Fin 2, (abvF v) (z j) :=
      ((abvF v).pos_iff.mpr hy'0).trans_le (Finite.le_ciSup_of_le (f := fun j : Fin 2 ↦ (abvF v) (z j)) 1 le_rfl)
    have hv0 := hfac v
    rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg hsup_pos.le, Real.rpow_natCast] at hv0
    calc ((abvF v) (x' - α (f_idx v) * y') / ⨆ j : Fin 2, (abvF v) (z j)) *
          ((abvF v) y' / ⨆ j : Fin 2, (abvF v) (z j))
        ≤ ((c_place v * ((⨆ j : Fin 2, (abvF v) (z j)) ^ 2)⁻¹) /
            ⨆ j : Fin 2, (abvF v) (z j)) * ((abvF v) y' / ⨆ j : Fin 2, (abvF v) (z j)) := by gcongr
      _ = (c_place v * (abvF v) y') / (⨆ j : Fin 2, (abvF v) (z j)) ^ 4 := by field_simp
  have hmul_pos : 0 < Height.mulHeight z := (le_max_left 1 _).trans hH_ge |>.trans_lt' zero_lt_one
  have happrox_le : approxProd Finset.univ S_F id L_f z ≤ C_prod * Height.mulHeight z ^ (-4 : ℝ) := by
    rw [approxProd_def]; simp only [id_eq, Algebra.algebraMap_self, RingHom.id_apply]
    have hterm_nn (w : AbsoluteValue F ℝ) (i : Fin 2) :
        0 ≤ w (L_f w i fun j ↦ z j) / ⨆ j : Fin 2, w (z j) :=
      div_nonneg (w.nonneg _) (Real.iSup_nonneg fun _ ↦ w.nonneg _)
    have hinf_prod : ∏ v : InfinitePlace F,
          (∏ i : Fin 2, v.1 (L_f v.1 i fun j ↦ z j) / ⨆ j : Fin 2, v (z j)) ^ v.mult ≤
        ∏ v : InfinitePlace F, ((c_place (Sum.inl v) * v y') / (⨆ j : Fin 2, v (z j)) ^ 4) ^ v.mult :=
      Finset.prod_le_prod₀ (fun v _ ↦ pow_nonneg (Finset.prod_nonneg fun i _ ↦ hterm_nn v.1 i) _)
        fun v _ ↦ pow_le_pow_left₀ (Finset.prod_nonneg fun i _ ↦ hterm_nn v.1 i)
          (hL_eval (Sum.inl v) (by simp [abvF, hL_inf0 v, z]) (by simp [abvF, hL_inf1 v, z])) v.mult
    have hfin_prod : ∏ v ∈ S_F.attach,
          (∏ i : Fin 2, v.1.1 (L_f v.1.1 i fun j ↦ z j) / ⨆ j : Fin 2, v.1 (z j)) ≤
        ∏ v ∈ S_F.attach, (c_place (Sum.inr ⟨v.1, v.2⟩) * v.1 y') / (⨆ j : Fin 2, v.1 (z j)) ^ 4 :=
      Finset.prod_le_prod₀ (fun v _ ↦ Finset.prod_nonneg fun i _ ↦ hterm_nn v.1.1 i) fun v _ ↦
        hL_eval (Sum.inr ⟨v.1, v.2⟩) (by simp [abvF, hL_fin0 ⟨v.1, v.2⟩, z]) (by simp [abvF, hL_fin1 ⟨v.1, v.2⟩, z])
    rw [← Finset.prod_attach S_F fun v : FinitePlace F ↦
      ∏ i : Fin 2, v.1 (L_f v.1 i fun j ↦ z j) / ⨆ j : Fin 2, v (z j)]
    refine (mul_le_mul hinf_prod hfin_prod
      (Finset.prod_nonneg fun v _ ↦ Finset.prod_nonneg fun i _ ↦ hterm_nn v.1.1 i)
      (Finset.prod_nonneg fun v _ ↦ pow_nonneg (div_nonneg (mul_nonneg (hc_place_pos _).le (v.1.nonneg _))
        (pow_nonneg (Real.iSup_nonneg fun j ↦ v.1.nonneg _) _)) _)).trans_eq ?_
    simp only [div_pow, mul_pow, ← pow_mul, Finset.prod_div_distrib, Finset.prod_mul_distrib]
    have hsup_attach : (∏ v ∈ S_F.attach, (⨆ j : Fin 2, v.1 (z j)) ^ 4) =
        (∏ v ∈ S_F, ⨆ j : Fin 2, v (z j)) ^ 4 := by
      rw [← Finset.prod_pow]; exact Finset.prod_attach S_F fun v : FinitePlace F ↦ (⨆ j : Fin 2, v (z j)) ^ 4
    have hsup_inf : (∏ v : InfinitePlace F, (⨆ j : Fin 2, v (z j)) ^ (4 * v.mult)) =
        (∏ v : InfinitePlace F, (⨆ j : Fin 2, v (z j)) ^ v.mult) ^ 4 := by
      rw [← Finset.prod_pow]; exact Finset.prod_congr rfl fun v _ ↦ by rw [← pow_mul, mul_comm]
    rw [Finset.prod_attach S_F fun v ↦ v y', hsup_attach, hsup_inf]
    have hm_four : (∏ v : InfinitePlace F, (⨆ j : Fin 2, v (z j)) ^ v.mult) ^ 4 *
        (∏ v ∈ S_F, ⨆ j : Fin 2, v (z j)) ^ 4 = Height.mulHeight z ^ 4 := by rw [← mul_pow, ← hmulH_eq]
    rw [show (-4 : ℝ) = -((4 : ℕ) : ℝ) by norm_num, Real.rpow_neg hmul_pos.le,
      Real.rpow_natCast, div_mul_div_comm, hm_four]
    have hC_num : ((∏ w : InfinitePlace F, c_place (Sum.inl w) ^ w.mult) *
            (∏ w : InfinitePlace F, w y' ^ w.mult)) *
          ((∏ w ∈ S_F.attach, c_place (Sum.inr ⟨w.1, w.2⟩)) * ∏ w ∈ S_F, w y') =
        C_prod * ((∏ w : InfinitePlace F, w y' ^ w.mult) * ∏ w ∈ S_F, w y') := by rw [hC_def]; ring
    rw [hC_num, hy'_prod, mul_one, div_eq_mul_inv]
  have hC_le : C_prod ≤ Height.mulHeight z ^ (3 / 2 : ℝ) := calc
    C_prod = (C_prod ^ (2 / 3 : ℝ)) ^ (3 / 2 : ℝ) := by rw [← Real.rpow_mul hC_prod_pos.le]; norm_num
    _ ≤ Height.mulHeight z ^ (3 / 2 : ℝ) :=
        Real.rpow_le_rpow (Real.rpow_pos_of_pos hC_prod_pos _).le ((le_max_right _ _).trans hH_ge) (by norm_num)
  calc approxProd Finset.univ S_F id L_f z
      ≤ C_prod * Height.mulHeight z ^ (-4 : ℝ) := happrox_le
    _ ≤ Height.mulHeight z ^ (3 / 2 : ℝ) * Height.mulHeight z ^ (-4 : ℝ) := by gcongr
    _ = Height.mulHeight z ^ (-2 - (1 / 2 : ℝ)) := by rw [← Real.rpow_add hmul_pos]; norm_num

private lemma finite_sUnit_cubic_fixed (K : Type*) [Field K] [NumberField K]
    (S : Finset (HeightOneSpectrum (𝓞 K))) {a b : K} (ha : a ≠ 0) (hb : b ≠ 0) :
    { p : K × K | p.1 ≠ 0 ∧ p.2 ≠ 0 ∧
      (∀ 𝔭 ∉ S, 𝔭.valuation K p.1 = 1) ∧
      (∀ 𝔭 ∉ S, 𝔭.valuation K p.2 = 1) ∧
      a * p.1 ^ 3 + b * p.2 ^ 3 = 1 }.Finite := by
  classical
  let Sol : Set (K × K) := { p : K × K | p.1 ≠ 0 ∧ p.2 ≠ 0 ∧
    (∀ 𝔭 ∉ S, 𝔭.valuation K p.1 = 1) ∧
    (∀ 𝔭 ∉ S, 𝔭.valuation K p.2 = 1) ∧
    a * p.1 ^ 3 + b * p.2 ^ 3 = 1 }
  let poly : Polynomial K := Polynomial.X ^ 3 + Polynomial.C (b / a)
  let F := poly.SplittingField
  have : NumberField F := NumberField.of_module_finite K F
  let ι : K →+* F := algebraMap K F
  have hι_inj : Function.Injective ι := ι.injective
  have hι_nz {u : K} (hu : u ≠ 0) : ι u ≠ 0 := fun h0 ↦ hu (hι_inj (h0.trans ι.map_zero.symm))
  let polyF : Polynomial F := poly.map ι
  have hpolyF_eq : polyF = Polynomial.X ^ 3 + Polynomial.C (ι (b / a)) := by simp [polyF, poly]
  have hsplits : polyF.Splits := by simpa [polyF] using Polynomial.SplittingField.splits poly
  have hdeg : polyF.natDegree = 3 := by rw [hpolyF_eq, Polynomial.natDegree_X_pow_add_C]
  have hsep : polyF.Separable := by
    simpa [hpolyF_eq, sub_neg_eq_add] using Polynomial.separable_X_pow_sub_C
      (-(ι (b / a))) (by norm_num) (neg_ne_zero.mpr (hι_nz (div_ne_zero hb ha)))
  have hcard_roots : polyF.roots.card = 3 := by rw [← hdeg]; exact Polynomial.splits_iff_card_roots.mp hsplits
  let roots_list : List F := polyF.roots.toList
  have hlen : roots_list.length = 3 := by rw [Multiset.length_toList, hcard_roots]
  let α : Fin 3 → F := fun j ↦ roots_list.get ⟨j.1, by rw [hlen]; exact j.2⟩
  have hα_inj : Function.Injective α := fun i j hij ↦ Fin.ext <| by
    have hnd : roots_list.Nodup := Multiset.coe_nodup.mp (by simpa [roots_list] using Polynomial.nodup_roots hsep)
    simpa using congrArg Fin.val (List.nodup_iff_injective_get.mp hnd hij)
  have hα_prod (x y : F) : x ^ 3 + ι (b / a) * y ^ 3 = ∏ j : Fin 3, (x - α j * y) := by
    by_cases hy : y = 0
    · subst hy; simp
    · have hfac := hsplits.eq_prod_roots_of_monic (by
        rw [hpolyF_eq]; exact Polynomial.monic_X_pow_add_C _ (by norm_num : (3 : ℕ) ≠ 0))
      have hmult : polyF.roots = Multiset.ofList (List.ofFn α) :=
        (Multiset.coe_toList polyF.roots).symm.trans (congrArg Multiset.ofList
          (List.ext_getElem (by rw [hlen, List.length_ofFn]) fun i hi1 hi2 ↦ by
            have hi3 : i < 3 := by rw [← hlen]; exact hi1
            rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2) with rfl | rfl | rfl <;> rfl))
      have heval := congrArg (Polynomial.eval (x / y)) hfac
      rw [hmult, hpolyF_eq] at heval
      simp only [Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C,
        Multiset.map_coe, List.map_ofFn, Multiset.prod_coe, List.prod_ofFn, Function.comp_def,
        Polynomial.eval_sub, Polynomial.eval_prod] at heval
      have hpow3 : y ^ 3 ≠ 0 := pow_ne_zero 3 hy
      calc x ^ 3 + ι (b / a) * y ^ 3
          = y ^ 3 * ((x / y) ^ 3 + ι (b / a)) := by field_simp
        _ = y ^ 3 * ∏ j : Fin 3, (x / y - α j) := by rw [heval]
        _ = ∏ j : Fin 3, (y * (x / y - α j)) := by rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_fin]
        _ = ∏ j : Fin 3, (x - α j * y) := Finset.prod_congr rfl fun _ _ ↦ by field_simp
  have hfin_over : { v : FinitePlace F | v.maximalIdeal.under (𝓞 K) ∈ S }.Finite := by
    have hfib : ∀ 𝔭 ∈ S, (Set.preimage (HeightOneSpectrum.under (𝓞 K) : HeightOneSpectrum (𝓞 F) → _) {𝔭}).Finite :=
      fun 𝔭 _ ↦ ((IsDedekindDomain.primesOver_finite 𝔭.asIdeal (𝓞 F)).preimage
        fun _ _ _ _ h ↦ HeightOneSpectrum.ext h).subset fun 𝔓 h𝔓 ↦ ⟨𝔓.isPrime, ⟨by
          simpa [HeightOneSpectrum.under] using (congrArg HeightOneSpectrum.asIdeal (Set.mem_singleton_iff.mp h𝔓)).symm⟩⟩
    let pre : Set (HeightOneSpectrum (𝓞 F)) :=
      { 𝔓 : HeightOneSpectrum (𝓞 F) | 𝔓.under (𝓞 K) ∈ S }
    have hpre : pre.Finite := (Set.Finite.biUnion (Finset.finite_toSet S) hfib).subset fun _ h ↦
      Set.mem_biUnion h rfl
    change { v : FinitePlace F | (FinitePlace.equivHeightOneSpectrum (K := F) v) ∈ pre }.Finite
    exact hpre.preimage (FinitePlace.equivHeightOneSpectrum (K := F)).injective.injOn
  have hα_ne (j : Fin 3) : α j ≠ 0 := fun hj ↦ by
    have hprod0 := hα_prod (α j) 1
    rw [Finset.prod_eq_zero (Finset.mem_univ j) (by ring), hj] at hprod0
    simp only [zero_pow (by norm_num : 3 ≠ 0), zero_add, one_pow, mul_one] at hprod0
    exact hι_nz (div_ne_zero hb ha) hprod0
  have hα_diff_ne (i j : Fin 3) (hij : i ≠ j) : α i - α j ≠ 0 := fun h0 ↦ hij (hα_inj (sub_eq_zero.mp h0))
  let S_F : Finset (FinitePlace F) :=
    hfin_over.toFinset ∪ (FinitePlace.hasFiniteMulSupport (hι_nz ha)).toFinset ∪
      (FinitePlace.hasFiniteMulSupport (hι_nz hb)).toFinset ∪
      (Finset.univ.biUnion fun j : Fin 3 ↦ (FinitePlace.hasFiniteMulSupport (hα_ne j)).toFinset) ∪
      (Finset.univ.biUnion fun q : Fin 3 × Fin 3 ↦
        if h : q.1 ≠ q.2 then (FinitePlace.hasFiniteMulSupport (hα_diff_ne q.1 q.2 h)).toFinset else ∅)
  have hratio_fin : (Set.image (fun p : K × K ↦ p.1 / p.2) Sol).Finite := by
    have hratio_F_fin : (Set.image (fun p : K × K ↦ ι (p.1 / p.2)) Sol).Finite := by
      let V_F := InfinitePlace F ⊕ { v : FinitePlace F // v ∈ S_F }
      let abvF : V_F → AbsoluteValue F ℝ :=
        Sum.elim (fun w : InfinitePlace F ↦ w.1) (fun w : { v : FinitePlace F // v ∈ S_F } ↦ w.1.1)
      let piece (f_idx : V_F → Fin 3) : Set F :=
        { r : F | ∃ p ∈ Sol, r = ι (p.1 / p.2) ∧
          ∀ v : V_F, ∀ k : Fin 3, abvF v (ι p.1 - α (f_idx v) * ι p.2) ≤ abvF v (ι p.1 - α k * ι p.2) }
      suffices hpiece_fin : ∀ f_idx : V_F → Fin 3, (piece f_idx).Finite by
        refine (Set.Finite.biUnion (Set.toFinite (Set.univ : Set (V_F → Fin 3)))
          fun f_idx _ ↦ hpiece_fin f_idx).subset ?_
        rintro _ ⟨p, hp, rfl⟩
        have hmin : ∀ v : V_F, ∃ j : Fin 3, ∀ k : Fin 3,
            abvF v (ι p.1 - α j * ι p.2) ≤ abvF v (ι p.1 - α k * ι p.2) := fun v ↦ by
          obtain ⟨j, _, hj⟩ := Finset.exists_min_image Finset.univ
            (fun j : Fin 3 ↦ abvF v (ι p.1 - α j * ι p.2)) Finset.univ_nonempty
          exact ⟨j, fun k ↦ hj k (Finset.mem_univ k)⟩
        choose f_idx hf_idx using hmin
        exact Set.mem_biUnion (Set.mem_univ f_idx) ⟨p, hp, rfl, hf_idx⟩
      intro f_idx
      let L_f : AbsoluteValue F ℝ → Fin 2 → Dual F (Fin 2 → F) := fun v ↦
        if hinf : ∃ w : InfinitePlace F, w.1 = v then
          ![LinearMap.proj 0 - α (f_idx (Sum.inl hinf.choose)) • LinearMap.proj 1, LinearMap.proj 1]
        else if hfin : ∃ w : { w : FinitePlace F // w ∈ S_F }, w.1.1 = v then
          ![LinearMap.proj 0 - α (f_idx (Sum.inr hfin.choose)) • LinearMap.proj 1, LinearMap.proj 1]
        else LinearMap.proj
      have hL_f_LI (j_idx : Fin 3) : LinearIndependent F
          (![LinearMap.proj (R := F) (φ := fun _ : Fin 2 ↦ F) 0 -
              α j_idx • LinearMap.proj 1, LinearMap.proj 1] : Fin 2 → Dual F (Fin 2 → F)) :=
        Fintype.linearIndependent_iff.mpr fun g hg i ↦ by
          have h0 := LinearMap.congr_fun hg ![1, 0]
          have h1 := LinearMap.congr_fun hg ![α j_idx, 1]
          fin_cases i
          · simpa [Fin.sum_univ_two] using h0
          · simpa [Fin.sum_univ_two] using h1
      have hL_inf (v : InfinitePlace F) :
          L_f v.1 = ![LinearMap.proj 0 - α (f_idx (Sum.inl v)) • LinearMap.proj 1, LinearMap.proj 1] := by
        have hif : ∃ w : InfinitePlace F, w.1 = v.1 := ⟨v, rfl⟩
        have hc : f_idx (Sum.inl hif.choose) = f_idx (Sum.inl v) := by congr 2; exact Subtype.ext hif.choose_spec
        dsimp only [L_f]; rw [dite_eq_left hif, hc]
      have hL_fin (v : { w : FinitePlace F // w ∈ S_F }) :
          L_f v.1.1 = ![LinearMap.proj 0 - α (f_idx (Sum.inr v)) • LinearMap.proj 1, LinearMap.proj 1] := by
        have hno : ¬ ∃ w : InfinitePlace F, w.1 = v.1.1 := fun ⟨w, hw⟩ ↦
          NumberField.InfinitePlace.not_isNonarchimedean w (hw ▸ v.1.add_le)
        have hif : ∃ w : { w : FinitePlace F // w ∈ S_F }, w.1.1 = v.1.1 := ⟨v, rfl⟩
        have hc : f_idx (Sum.inr hif.choose) = f_idx (Sum.inr v) := by congr 2; exact Subtype.ext (Subtype.ext hif.choose_spec)
        dsimp only [L_f]; rw [dite_eq_right hno, dite_eq_left hif, hc]
      obtain ⟨T_sub, hT_lt, hT_cov⟩ := subspace_two_var (K := F) Finset.univ S_F L_f
        (fun v _ ↦ by rw [hL_inf v]; exact hL_f_LI _)
        (fun v hv ↦ by rw [hL_fin ⟨v, hv⟩]; exact hL_f_LI _) (ε := 1 / 2) (by norm_num)
      let c_place : V_F → ℝ := fun v ↦ (abvF v (ι a))⁻¹ *
        (Finset.univ.sup' Finset.univ_nonempty fun k : Fin 3 × Fin 3 ↦
          if k.1 = k.2 then 1 else (abvF v (α k.2 - α k.1))⁻¹ * max 2 (abvF v (α k.2) + abvF v (α k.1))) ^ 2
      have hc_place_pos (v : V_F) : 0 < c_place v := by
        have ha_pos : 0 < abvF v (ι a) := (abvF v).pos_iff.mpr (hι_nz ha)
        have hsup_pos : 0 < Finset.univ.sup' Finset.univ_nonempty fun k : Fin 3 × Fin 3 ↦
            if k.1 = k.2 then (1 : ℝ) else (abvF v (α k.2 - α k.1))⁻¹ * max 2 (abvF v (α k.2) + abvF v (α k.1)) :=
          lt_of_lt_of_le zero_lt_one (Finset.le_sup'_of_le _ (Finset.mem_univ ((0, 0) : Fin 3 × Fin 3)) (by simp))
        dsimp only [c_place]; positivity
      let C_prod : ℝ := (∏ w : InfinitePlace F, c_place (Sum.inl w) ^ w.mult) *
        ∏ w ∈ S_F.attach, c_place (Sum.inr ⟨w.1, w.2⟩)
      have hC_prod_pos : 0 < C_prod := mul_pos (Finset.prod_pos fun _ _ ↦ pow_pos (hc_place_pos _) _)
        (Finset.prod_pos fun _ _ ↦ hc_place_pos _)
      let B_f : ℝ := max 1 (C_prod ^ (2 / 3 : ℝ))
      have hW_unique (W : Submodule F (Fin 2 → F)) (hW : W < ⊤) :
          { r : F | ∃ z ∈ W, z 1 ≠ 0 ∧ r = z 0 / z 1 }.Finite := by
        by_cases hex : ∃ z₀ ∈ W, z₀ 1 ≠ 0
        · obtain ⟨z₀, hz₀W, hz₀1⟩ := hex
          refine (Set.finite_singleton (z₀ 0 / z₀ 1)).subset ?_
          rintro r ⟨z, hzW, hz1, rfl⟩
          rw [Set.mem_singleton_iff]
          have hfr : Module.finrank F W ≤ 1 := by
            have := Submodule.finrank_lt hW.ne; rw [Module.finrank_fin_fun] at this; omega
          have hdep : ¬ LinearIndependent F ![z, z₀] := fun hli ↦ by
            have hspan : Submodule.span F {z, z₀} ≤ W :=
              Submodule.span_le.mpr fun u hu ↦ by rcases hu with rfl | rfl <;> assumption
            have hcard : Module.finrank F (Submodule.span F {z, z₀}) = 2 := by
              rw [show ({z, z₀} : Set (Fin 2 → F)) = Set.range ![z, z₀] by ext u; simp [or_comm],
                finrank_span_eq_card hli, Fintype.card_fin]
            have := Submodule.finrank_mono hspan; omega
          rw [Fintype.linearIndependent_iff] at hdep; push Not at hdep
          obtain ⟨g, hg0, i0, hi0⟩ := hdep
          rw [Fin.sum_univ_two] at hg0; simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hg0
          have hc0 := congrFun hg0 0; have hc1 := congrFun hg0 1
          simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hc0 hc1
          have hg0_ne : g 0 ≠ 0 := fun h0 ↦ by
            rw [h0, zero_mul, zero_add] at hc1
            have hg1 : g 1 = 0 := (mul_eq_zero.mp hc1).resolve_right hz₀1
            fin_cases i0 <;> exact hi0 (by simp [h0, hg1])
          have hprod0 : g 0 * (z 0 * z₀ 1 - z₀ 0 * z 1) = 0 := calc
            g 0 * (z 0 * z₀ 1 - z₀ 0 * z 1)
                = z₀ 1 * (g 0 * z 0 + g 1 * z₀ 0) - z₀ 0 * (g 0 * z 1 + g 1 * z₀ 1) := by ring
              _ = 0 := by rw [hc0, hc1]; ring
          exact (div_eq_div_iff hz1 hz₀1).mpr (sub_eq_zero.mp ((mul_eq_zero.mp hprod0).resolve_left hg0_ne))
        · push Not at hex
          rw [show { r : F | ∃ z ∈ W, z 1 ≠ 0 ∧ r = z 0 / z 1 } = ∅ from
            Set.eq_empty_of_forall_notMem fun _ ⟨z, hzW, hz1, _⟩ ↦ hz1 (hex z hzW)]
          exact Set.finite_empty
      have hhigh_fin : (⋃ W ∈ T_sub, { r : F | ∃ z ∈ W, z 1 ≠ 0 ∧ r = z 0 / z 1 }).Finite :=
        Set.Finite.biUnion (Finset.finite_toSet T_sub) fun W hW ↦ hW_unique W (hT_lt W hW)
      have hlow_set : { pr : Projectivization F (Fin 2 → F) | Height.mulHeight pr.rep < B_f }.Finite :=
        (finite_projectivization_mulHeight_le (K := F) B_f).subset
          fun pr (hp : Height.mulHeight pr.rep < B_f) ↦ hp.le
      have hlow_fin : (Set.image (fun pr : Projectivization F (Fin 2 → F) ↦ pr.rep 0 / pr.rep 1)
          { pr : Projectivization F (Fin 2 → F) | Height.mulHeight pr.rep < B_f }).Finite :=
        hlow_set.image _
      refine (hhigh_fin.union hlow_fin).subset ?_
      rintro r ⟨p, hpSol, rfl, hp_min⟩
      let x' : F := ι p.1; let y' : F := ι p.2; let z : Fin 2 → F := ![x', y']
      have hy'0 : y' ≠ 0 := hι_nz hpSol.2.1
      have hz0 : z ≠ 0 := fun h0 ↦ hy'0 (by simpa [z] using congrFun h0 1)
      have hι_val_one (u : K) (hu0 : u ≠ 0) (huS : ∀ 𝔭 ∉ S, 𝔭.valuation K u = 1)
          (w : FinitePlace F) (hwSF : w ∉ S_F) : w (ι u) = 1 := by
        have hw_over : w.maximalIdeal.under (𝓞 K) ∉ S := fun hm ↦
          hwSF (by simp [S_F, hfin_over.mem_toFinset.mpr hm])
        have halg_eq (q : 𝓞 K) : ι (algebraMap (𝓞 K) K q) = algebraMap (𝓞 F) F (algebraMap (𝓞 K) (𝓞 F) q) :=
          (IsScalarTower.algebraMap_apply (𝓞 K) K F q).symm.trans (IsScalarTower.algebraMap_apply (𝓞 K) (𝓞 F) F q)
        have hle_of_one (q : K) (hqS : ∀ 𝔭 ∉ S, 𝔭.valuation K q = 1) :
            w.maximalIdeal.valuation F (ι q) ≤ 1 := by
          obtain ⟨n, d, hnd⟩ := (w.maximalIdeal.under (𝓞 K)).exists_primeCompl_mul_eq_of_integer q (le_of_eq (hqS _ hw_over))
          have hdn_val : w.maximalIdeal.valuation F (algebraMap (𝓞 F) F (algebraMap (𝓞 K) (𝓞 F) (d : 𝓞 K))) = 1 := by
            rw [HeightOneSpectrum.valuation_of_algebraMap, HeightOneSpectrum.intValuation_eq_one_iff]
            exact fun hm ↦ d.2 hm
          have hval_n : w.maximalIdeal.valuation F (algebraMap (𝓞 F) F (algebraMap (𝓞 K) (𝓞 F) n)) ≤ 1 :=
            w.maximalIdeal.valuation_le_one (algebraMap (𝓞 K) (𝓞 F) n)
          rw [← halg_eq n] at hval_n; rw [← halg_eq (d : 𝓞 K)] at hdn_val
          have heq_mul := congrArg (w.maximalIdeal.valuation F) (by simpa [map_mul] using congrArg ι hnd)
          rw [map_mul, hdn_val, mul_one] at heq_mul
          exact heq_mul.le.trans hval_n
        have hu_inv_le := hle_of_one u⁻¹ fun 𝔭 h𝔭 ↦ by rw [map_inv₀, huS 𝔭 h𝔭, inv_one]
        rw [map_inv₀, map_inv₀] at hu_inv_le
        have hveq : w.maximalIdeal.valuation F (ι u) = 1 := le_antisymm (hle_of_one u huS)
          ((inv_le_one₀ ((w.maximalIdeal.valuation F).pos_iff.mpr (hι_nz hu0))).mp hu_inv_le)
        simpa [FinitePlace.mk_maximalIdeal] using (FinitePlace.mk_apply_eq_one_iff w.maximalIdeal (ι u)).mpr hveq
      have hz_out (w : FinitePlace F) (hw : w ∉ S_F) : ⨆ j : Fin 2, w (z j) = 1 := by
        have hwx := hι_val_one p.1 hpSol.1 hpSol.2.2.1 w hw
        have hwy := hι_val_one p.2 hpSol.2.1 hpSol.2.2.2.1 w hw
        exact le_antisymm (ciSup_le fun j ↦ by fin_cases j <;> simp [z, x', y', hwx, hwy])
          (by simpa [z, x', hwx] using Finite.le_ciSup_of_le (f := fun j : Fin 2 ↦ w (z j)) 0 le_rfl)
      have hmulH_eq : Height.mulHeight z =
          (∏ w : InfinitePlace F, (⨆ j : Fin 2, w (z j)) ^ w.mult) * ∏ w ∈ S_F, ⨆ j : Fin 2, w (z j) := by
        have hS' := NumberField.mulHeight_eq_prod_of_forall_iSup_eq_one
          (S_F.map FinitePlace.equivHeightOneSpectrum.toEmbedding) hz0 fun 𝔓 h𝔓 ↦
            hz_out (FinitePlace.mk 𝔓) fun hm ↦ h𝔓 (Finset.mem_map.mpr ⟨_, hm, FinitePlace.maximalIdeal_mk 𝔓⟩)
        rw [Finset.prod_map] at hS'; simpa [FinitePlace.equivHeightOneSpectrum] using hS'
      have hy'_prod : (∏ w : InfinitePlace F, w y' ^ w.mult) * ∏ w ∈ S_F, w y' = 1 := by
        have hmul_y : Height.mulHeight (![y'] : Fin 1 → F) = 1 := by
          rw [show (![y'] : Fin 1 → F) = y' • (1 : Fin 1 → F) by ext i; simp,
            mulHeight_smul_eq_mulHeight _ hy'0, Height.mulHeight_one]
        have hsup1 (f : Fin 1 → ℝ) : (⨆ i : Fin 1, f i) = f 0 :=
          le_antisymm (ciSup_le fun i ↦ by fin_cases i; rfl) (le_ciSup (Set.finite_range f).bddAbove 0)
        have hS' := NumberField.mulHeight_eq_prod_of_forall_iSup_eq_one
          (S_F.map FinitePlace.equivHeightOneSpectrum.toEmbedding) (x := (![y'] : Fin 1 → F))
          (fun h0 ↦ hy'0 (congrFun h0 0)) fun 𝔓 h𝔓 ↦ by
            rw [hsup1]
            exact hι_val_one p.2 hpSol.2.1 hpSol.2.2.2.1 (FinitePlace.mk 𝔓) fun hm ↦
              h𝔓 (Finset.mem_map.mpr ⟨_, hm, FinitePlace.maximalIdeal_mk 𝔓⟩)
        rw [hmul_y, Finset.prod_map] at hS'
        simpa [FinitePlace.equivHeightOneSpectrum, hsup1] using hS'.symm
      by_cases hH_ge : B_f ≤ Height.mulHeight z
      · have haF : ι a ≠ 0 := hι_nz ha
        have hcubic : ι a * (x' ^ 3 + ι (b / a) * y' ^ 3) = 1 := by
          rw [show ι a * (x' ^ 3 + ι (b / a) * y' ^ 3) = ι (a * p.1 ^ 3 + b * p.2 ^ 3) by
            simp only [x', y', map_add, map_mul, map_pow, map_div₀]; field_simp, hpSol.2.2.2.2, map_one]
        have happrox_z := cubic_approxProd_bound S_F α hα_diff_ne (ι a) (ι (b / a)) haF hα_prod
          f_idx L_f (fun v ↦ by simp [hL_inf]) (fun v ↦ by simp [hL_inf])
          (fun v ↦ by simp [hL_fin]) (fun v ↦ by simp [hL_fin]) c_place (fun _ ↦ rfl) hc_place_pos
          C_prod rfl hC_prod_pos x' y' hy'0 hcubic hmulH_eq hy'_prod hp_min hH_ge
        have hL_nz (idx : Fin 3) (hi : x' - α idx * y' = 0) : False := by
          have : x' ^ 3 + ι (b / a) * y' ^ 3 = 0 := by
            rw [hα_prod x' y']; exact Finset.prod_eq_zero (Finset.mem_univ idx) hi
          have h1 : ι (a * p.1 ^ 3 + b * p.2 ^ 3) = 0 := by
            rw [show ι (a * p.1 ^ 3 + b * p.2 ^ 3) = ι a * (x' ^ 3 + ι (b / a) * y' ^ 3) by
              simp only [x', y', map_add, map_mul, map_pow, map_div₀]; field_simp, this, mul_zero]
          rw [hpSol.2.2.2.2, map_one] at h1; exact one_ne_zero h1
        have hLinf_nz (v : InfinitePlace F) (_ : v ∈ Finset.univ) (i : Fin 2) (hi : L_f v.1 i z = 0) : False := by
          fin_cases i
          · exact hL_nz _ (by simpa [hL_inf v, z] using hi)
          · exact hy'0 (by simpa [hL_inf v, z] using hi)
        have hLfin_nz (v : FinitePlace F) (hv : v ∈ S_F) (i : Fin 2) (hi : L_f v.1 i z = 0) : False := by
          fin_cases i
          · exact hL_nz _ (by simpa [hL_fin ⟨v, hv⟩, z] using hi)
          · exact hy'0 (by simpa [hL_fin ⟨v, hv⟩, z] using hi)
        obtain ⟨W, hWT, hzW⟩ := hT_cov z hz0 hLinf_nz hLfin_nz happrox_z
        exact Set.mem_union_left _ (Set.mem_biUnion hWT ⟨z, hzW, hy'0, by simp [z, x', y', ι, map_div₀]⟩)
      · push Not at hH_ge
        let pr := Projectivization.mk F z hz0
        obtain ⟨c_sc, hc_eq⟩ := (Projectivization.mk_eq_mk_iff F pr.rep z _ _).mp (Projectivization.mk_rep pr)
        have hc_ne : (c_sc : F) ≠ 0 := Units.ne_zero c_sc
        refine Set.mem_union_right _ ⟨pr, ?_, ?_⟩
        · change Height.mulHeight pr.rep < B_f
          rwa [← hc_eq, Units.smul_def, mulHeight_smul_eq_mulHeight z hc_ne]
        · dsimp only; rw [← hc_eq, Units.smul_def]
          simp only [Pi.smul_apply, smul_eq_mul, z, x', y', Matrix.cons_val_zero, Matrix.cons_val_one]
          rw [mul_div_mul_left _ _ hc_ne, map_div₀]
    exact (hratio_F_fin.preimage hι_inj.injOn).subset fun r hr ↦ by rcases hr with ⟨p, hp, rfl⟩; exact ⟨p, hp, rfl⟩
  have hSol_sub : Sol ⊆ ⋃ r ∈ hratio_fin.toFinset,
      { p : K × K | p.1 = r * p.2 ∧ (a * r ^ 3 + b) * p.2 ^ 3 = 1 } := fun p hp ↦ by
    refine Set.mem_biUnion (hratio_fin.mem_toFinset.mpr ⟨p, hp, rfl⟩)
      ⟨(div_mul_cancel₀ p.1 hp.2.1).symm, ?_⟩
    have hp2 : p.2 ≠ 0 := hp.2.1
    calc (a * (p.1 / p.2) ^ 3 + b) * p.2 ^ 3 = a * p.1 ^ 3 + b * p.2 ^ 3 := by field_simp
      _ = 1 := hp.2.2.2.2
  refine (Set.Finite.biUnion (Finset.finite_toSet _) fun r _ ↦ ?_).subset hSol_sub
  by_cases hc0 : a * r ^ 3 + b = 0
  · rw [show { p : K × K | p.1 = r * p.2 ∧ (a * r ^ 3 + b) * p.2 ^ 3 = 1 } = ∅ by ext; simp [hc0]]
    exact Set.finite_empty
  · let q : Polynomial K := Polynomial.C (a * r ^ 3 + b) * Polynomial.X ^ 3 - 1
    have hq_ne : q ≠ 0 := fun h0 ↦ by have := congrArg (Polynomial.eval 0) h0; simp [q] at this
    refine ((Finset.finite_toSet q.roots.toFinset).image fun y ↦ (r * y, y)).subset ?_
    rintro ⟨x, y⟩ ⟨hxy, hy⟩
    dsimp only at hxy hy
    exact ⟨y, by rw [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hq_ne]; simp [q, hy],
      Prod.ext hxy.symm rfl⟩

/-- **Finiteness of solutions to the `S`-unit equation** over an arbitrary number field `K`.
For any finite set `S` of finite places (`HeightOneSpectrum (𝓞 K)`), there are only finitely many
pairs `(u, v) ∈ K × K` of `S`-units such that `u + v = 1`. -/
theorem finite_sUnit_equation (K : Type*) [Field K] [NumberField K]
    (S : Finset (HeightOneSpectrum (𝓞 K))) :
    { p : K × K | p.1 ≠ 0 ∧ p.2 ≠ 0 ∧ p.1 + p.2 = 1 ∧
      (∀ 𝔭 ∉ S, 𝔭.valuation K p.1 = 1) ∧
      (∀ 𝔭 ∉ S, 𝔭.valuation K p.2 = 1) }.Finite := by
  classical
  have : Finite (S : Set (HeightOneSpectrum (𝓞 K))) := Finset.finite_toSet S
  have hfg : Group.FG ((S : Set (HeightOneSpectrum (𝓞 K))).unit K) :=
    Set.unit_fg_of_units (S := (S : Set (HeightOneSpectrum (𝓞 K)))) (K := K)
  obtain ⟨R, hR⟩ := exists_finset_cube_reps (G := (S : Set (HeightOneSpectrum (𝓞 K))).unit K)
  let pairMap (r₁ r₂ : (S : Set (HeightOneSpectrum (𝓞 K))).unit K) : K × K → K × K :=
    fun p ↦ (((r₁ : Kˣ) : K) * p.1 ^ 3, ((r₂ : Kˣ) : K) * p.2 ^ 3)
  have hfin_piece (rr : (S : Set (HeightOneSpectrum (𝓞 K))).unit K ×
      (S : Set (HeightOneSpectrum (𝓞 K))).unit K) :
      (pairMap rr.1 rr.2 '' { p : K × K | p.1 ≠ 0 ∧ p.2 ≠ 0 ∧
        (∀ 𝔭 ∉ S, 𝔭.valuation K p.1 = 1) ∧ (∀ 𝔭 ∉ S, 𝔭.valuation K p.2 = 1) ∧
        ((rr.1 : Kˣ) : K) * p.1 ^ 3 + ((rr.2 : Kˣ) : K) * p.2 ^ 3 = 1 }).Finite :=
    (finite_sUnit_cubic_fixed K S (Units.ne_zero _) (Units.ne_zero _)).image (pairMap rr.1 rr.2)
  refine (Set.Finite.biUnion (Finset.finite_toSet (R ×ˢ R)) fun rr _ ↦ hfin_piece rr).subset ?_
  rintro ⟨u, v⟩ ⟨hu0, hv0, huv, huS, hvS⟩
  let u_unit : (S : Set (HeightOneSpectrum (𝓞 K))).unit K := ⟨Units.mk0 u hu0, (Set.mem_unit_iff _ K).mpr huS⟩
  let v_unit : (S : Set (HeightOneSpectrum (𝓞 K))).unit K := ⟨Units.mk0 v hv0, (Set.mem_unit_iff _ K).mpr hvS⟩
  obtain ⟨r₁, hr₁, x_unit, hx_eq⟩ := hR u_unit
  obtain ⟨r₂, hr₂, y_unit, hy_eq⟩ := hR v_unit
  have hu_eq : ((u_unit : Kˣ) : K) = u := rfl
  have hv_eq : ((v_unit : Kˣ) : K) = v := rfl
  have hu' : u = ((r₁ : Kˣ) : K) * ((x_unit : Kˣ) : K) ^ 3 := by
    rw [← hu_eq, hx_eq]; rfl
  have hv' : v = ((r₂ : Kˣ) : K) * ((y_unit : Kˣ) : K) ^ 3 := by
    rw [← hv_eq, hy_eq]; rfl
  refine Set.mem_biUnion (x := (r₁, r₂)) (Finset.mem_coe.mpr (Finset.mem_product.mpr ⟨hr₁, hr₂⟩))
    ⟨(((x_unit : Kˣ) : K), ((y_unit : Kˣ) : K)),
      ⟨Units.ne_zero _, Units.ne_zero _, (Set.mem_unit_iff _ K).mp x_unit.2, (Set.mem_unit_iff _ K).mp y_unit.2,
        by rw [← hu', ← hv', huv]⟩,
      Prod.ext hu'.symm hv'.symm⟩

/-! ## Section 4: Finiteness of Integral `j`-Invariants of Legendre Curves -/

private lemma valuation_legendre_eq_one {K : Type*} [Field K] [NumberField K]
    (𝔭 : HeightOneSpectrum (𝓞 K)) (h2 : 𝔭.valuation K (2 : K) = 1)
    {l : K} (hl0 : l ≠ 0) (hl1 : l ≠ 1)
    (hjv : 𝔭.valuation K (256 * (l ^ 2 - l + 1) ^ 3 / (l ^ 2 * (l - 1) ^ 2)) ≤ 1) :
    𝔭.valuation K l = 1 ∧ 𝔭.valuation K (1 - l) = 1 := by
  have hv256 : 𝔭.valuation K (256 : K) = 1 := by
    rw [show (256 : K) = (2 : K) ^ 8 by norm_num, map_pow, h2, one_pow]
  have hinv_ge_contrad {x : K} (hx0 : x ≠ 0) (hlt : 𝔭.valuation K x < 1)
      (hle : (𝔭.valuation K x ^ 2)⁻¹ ≤ 1) : False := by
    have hp : 0 < 𝔭.valuation K x := (𝔭.valuation K).pos_iff.mpr hx0
    have hsq : 𝔭.valuation K x ^ 2 < 1 := by rw [sq]; exact (mul_lt_mul_of_pos_right hlt hp).trans (by rwa [one_mul])
    exact absurd hle (not_le_of_gt ((one_lt_inv₀ (pow_pos hp 2)).mpr hsq))
  have hvl : 𝔭.valuation K l = 1 := by
    by_contra hne1
    rcases lt_or_gt_of_ne hne1 with hlt | hgt
    · have hlm1 : 𝔭.valuation K (l - 1) = 1 := by
        rw [sub_eq_add_neg, (𝔭.valuation K).map_add_eq_of_lt_right (by simpa [Valuation.map_neg, map_one] using hlt),
          Valuation.map_neg, map_one]
      have hquad : 𝔭.valuation K (l ^ 2 - l + 1) = 1 := by
        rw [(𝔭.valuation K).map_add_eq_of_lt_right (by
          simpa [show l ^ 2 - l = l * (l - 1) by ring, map_mul, hlm1] using hlt), map_one]
      rw [map_div₀, map_mul, hv256, one_mul, map_pow, hquad, one_pow,
        map_mul, map_pow, map_pow, hlm1, one_pow, mul_one, one_div] at hjv
      exact hinv_ge_contrad hl0 hlt hjv
    · have hlm1 : 𝔭.valuation K (l - 1) = 𝔭.valuation K l := by
        rw [sub_eq_add_neg, (𝔭.valuation K).map_add_eq_of_lt_left (by simpa [Valuation.map_neg, map_one] using hgt)]
      have hquad : 𝔭.valuation K (l ^ 2 - l + 1) = 𝔭.valuation K l ^ 2 := by
        have hm1 : 𝔭.valuation K (-l + 1) = 𝔭.valuation K l := by
          rw [add_comm, (𝔭.valuation K).map_add_eq_of_lt_right (by simpa [Valuation.map_neg, map_one] using hgt),
            Valuation.map_neg]
        have hl2 : 𝔭.valuation K (-l + 1) < 𝔭.valuation K (l ^ 2) := by
          rw [hm1, map_pow, sq]; exact lt_mul_of_one_lt_left ((𝔭.valuation K).pos_iff.mpr hl0) hgt
        rw [show l ^ 2 - l + 1 = l ^ 2 + (-l + 1) by ring,
          (𝔭.valuation K).map_add_eq_of_lt_left hl2, map_pow]
      have hl_pos : 𝔭.valuation K l ≠ 0 := (𝔭.valuation K).pos_iff.mpr hl0 |>.ne'
      have hvalj : 𝔭.valuation K (256 * (l ^ 2 - l + 1) ^ 3 / (l ^ 2 * (l - 1) ^ 2)) = 𝔭.valuation K l ^ 2 := by
        rw [map_div₀, map_mul, hv256, one_mul, map_pow, hquad, map_mul, map_pow, map_pow, hlm1, ← pow_mul, ← pow_add]
        norm_num
        rw [div_eq_mul_inv, show (6 : ℕ) = 2 + 4 by norm_num, pow_add, mul_assoc,
          mul_inv_cancel₀ (pow_ne_zero 4 hl_pos), mul_one]
      rw [hvalj] at hjv
      exact absurd hjv (not_le_of_gt (by rw [sq]; exact one_lt_mul_of_le_of_lt hgt.le hgt))
  refine ⟨hvl, ?_⟩
  have hle1 : 𝔭.valuation K (1 - l) ≤ 1 := by
    rw [sub_eq_add_neg]
    exact (𝔭.valuation K).map_add_le (by simp) (by rw [Valuation.map_neg]; exact hvl.le)
  rcases eq_or_lt_of_le hle1 with heq | hlt
  · exact heq
  · exfalso
    have hquad : 𝔭.valuation K (l ^ 2 - l + 1) = 1 := by
      rw [show l ^ 2 - l + 1 = (1 : K) + -(l * (1 - l)) by ring,
        (𝔭.valuation K).map_add_eq_of_lt_left (by simpa [Valuation.map_neg, map_mul, hvl] using hlt), map_one]
    have hlm1 : 𝔭.valuation K (l - 1) = 𝔭.valuation K (1 - l) := by
      rw [← neg_sub (1 : K) l, Valuation.map_neg]
    rw [map_div₀, map_mul, hv256, one_mul, map_pow, hquad, one_pow,
      map_mul, map_pow, hvl, one_pow, one_mul, map_pow, hlm1, one_div] at hjv
    exact hinv_ge_contrad (sub_ne_zero.mpr hl1.symm) hlt hjv

/-- Only finitely many algebraic integers in `K` are `j`-invariants of Legendre elliptic curves
`y² = x (x - 1) (x - λ)` with `λ ∈ K \ {0, 1}`. -/
theorem finite_legendre_jInvariant_of_isIntegral (K : Type*) [Field K] [NumberField K] :
    { j : K | j ∈ Set.range (algebraMap (𝓞 K) K) ∧
      ∃ l : K, l ≠ 0 ∧ l ≠ 1 ∧
        j = 256 * (l ^ 2 - l + 1) ^ 3 / (l ^ 2 * (l - 1) ^ 2) }.Finite := by
  classical
  have hfin2 : { 𝔭 : HeightOneSpectrum (𝓞 K) | 𝔭.valuation K (2 : K) ≠ 1 }.Finite := by
    refine ((FinitePlace.hasFiniteMulSupport (K := K) (by norm_num : (2 : K) ≠ 0)).preimage
      (FinitePlace.equivHeightOneSpectrum (K := K)).symm.injective.injOn).subset fun 𝔭 h𝔭 ↦ ?_
    change (FinitePlace.equivHeightOneSpectrum.symm 𝔭) (2 : K) ≠ 1
    rw [FinitePlace.equivHeightOneSpectrum_symm_apply]
    exact mt (FinitePlace.mk_apply_eq_one_iff 𝔭 (2 : K)).mp h𝔭
  let S₂ : Finset (HeightOneSpectrum (𝓞 K)) := hfin2.toFinset
  let f : K × K → K := fun p ↦ 256 * (p.1 ^ 2 - p.1 + 1) ^ 3 / (p.1 ^ 2 * (p.1 - 1) ^ 2)
  refine ((finite_sUnit_equation K S₂).image f).subset ?_
  rintro j ⟨⟨r, hr⟩, l, hl0, hl1, rfl⟩
  have hval (𝔭 : HeightOneSpectrum (𝓞 K)) (h𝔭 : 𝔭 ∉ S₂) :
      𝔭.valuation K l = 1 ∧ 𝔭.valuation K (1 - l) = 1 :=
    valuation_legendre_eq_one 𝔭 (by by_contra hne; exact h𝔭 (hfin2.mem_toFinset.mpr hne))
      hl0 hl1 (by rw [← hr]; exact 𝔭.valuation_le_one r)
  exact ⟨(l, 1 - l), ⟨hl0, sub_ne_zero.mpr hl1.symm, add_sub_cancel l 1,
    fun 𝔭 h𝔭 ↦ (hval 𝔭 h𝔭).1, fun 𝔭 h𝔭 ↦ (hval 𝔭 h𝔭).2⟩, rfl⟩

end Kummer.Serre
