/-
Copyright (c) 2026 Kummer Formalisation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kummer project contributors
-/
module

public import Kummer.Preliminaries.PlaceCounts
public import Mathlib.Algebra.Polynomial.Reverse
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.RingTheory.PowerSeries.Expand
public import TauCeti.FieldTheory.FunctionField.Place.Extension.Splitting.Basic
import TauCeti.FieldTheory.FunctionField.ConstantExtension.Basis

/-!
# Zeta Function of a Function Field over a Finite Field, F.K. Schmidt's Theorem, and Hasse–Weil

This file develops the formal zeta function of a geometrically integral one-variable function field
`F / Fq` over a finite field `Fq` and proves:

1. `exists_divisor_degree_eq_one` (F.K. Schmidt's theorem): every geometrically integral function
   field over a finite field possesses a divisor of degree `1`.
2. `zeta_polynomial_spec`: rationality of `Z_F(T)` as `P_F(T) / ((1 - T)(1 - q T))` with
   `P_F ∈ ℤ[T]`, `P_F.coeff 0 = 1`, `P_F.natDegree = 2 * g`, the Riemann–Roch functional equation
   `q ^ i * P_F.coeff (2 * g - i) = q ^ g * P_F.coeff i`, complex reciprocal roots
   `α : Fin (2 * g) → ℂ`, and the exact trace formula
   `(zetaPlaceSum Fq F n : ℂ) = q ^ n + 1 - ∑ i, α i ^ n` for all `n ≥ 1`.
3. `hasse_weil_of_subseq_bound`: deduces the Riemann hypothesis `‖α i‖ = √q` and the Hasse–Weil
   bound `|cardDegOnePlaces Fq F - (q + 1)| ≤ 2 * g * √q` from a subsequence bound along `d₀ * r`.
4. `zeta_roots_with_functional_bound`: packages `α : Fin (2 * g) → ℂ` with `‖α i‖ = √q` and the
   exact `zetaPlaceSum` trace formula from any subsequence bound along `d₀ * r`.
-/

@[expose] public section

namespace Kummer.Preliminaries

open TauCeti TauCeti.AlgebraicGeometry
open scoped Polynomial

private theorem coe_finset_prod {ι R : Type*} [CommSemiring R] (s : Finset ι)
    (f : ι → Polynomial R) :
    ((∏ i ∈ s, f i : Polynomial R) : PowerSeries R) = ∏ i ∈ s, (f i : PowerSeries R) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih => simp [Finset.prod_insert ha, ih]

private theorem prod_one_sub_C_mul_X_coeff_top {R : Type*} [CommRing R] {n : ℕ}
    (β : Fin n → R) :
    (∏ i : Fin n, (1 - Polynomial.C (β i) * Polynomial.X)).coeff n =
      (-1) ^ n * ∏ i : Fin n, β i := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Fin.prod_univ_succ, Fin.prod_univ_succ]
    set Q : Polynomial R := ∏ i : Fin n, (1 - Polynomial.C (β i.succ) * Polynomial.X)
    have hdegQ : Q.natDegree ≤ n := by
      have h1 : ∀ i : Fin n, (1 - Polynomial.C (β i.succ) * Polynomial.X).natDegree ≤ 1 :=
        fun _ ↦ by compute_degree!
      have hprod_le :
          Q.natDegree ≤ ∑ i : Fin n, (1 - Polynomial.C (β i.succ) * Polynomial.X).natDegree :=
        Polynomial.natDegree_prod_le Finset.univ
          (fun i : Fin n ↦ 1 - Polynomial.C (β i.succ) * Polynomial.X)
      have hsum_le :
          (∑ i : Fin n, (1 - Polynomial.C (β i.succ) * Polynomial.X).natDegree) ≤
            ∑ _i : Fin n, 1 :=
        Finset.sum_le_sum fun i _ ↦ h1 i
      simpa using hprod_le.trans hsum_le
    have hQ0 : Q.coeff (n + 1) = 0 :=
      Polynomial.coeff_eq_zero_of_natDegree_lt (Nat.lt_succ_of_le hdegQ)
    have ihQ := ih (fun i ↦ β i.succ)
    change Q.coeff n = (-1) ^ n * ∏ i : Fin n, β i.succ at ihQ
    rw [sub_mul, one_mul, Polynomial.coeff_sub, hQ0, zero_sub, mul_assoc,
      Polynomial.coeff_C_mul, Polynomial.coeff_X_mul, ihQ]
    ring

private theorem one_sub_X_mul_one_sub_C_mul_X {R : Type*} [CommRing R] (a : R) :
    (1 - PowerSeries.X) * (1 - PowerSeries.C a * PowerSeries.X) =
      1 - PowerSeries.C (1 + a) * PowerSeries.X + PowerSeries.C a * PowerSeries.X ^ 2 := by
  rw [map_add, map_one]; ring

/-! ## Section 1: Divisor degree gcd, effective divisor counts, and reduced Zeta rationality -/

section ZetaPrelims

variable {Fq F : Type*} [Field Fq] [Field F] [Algebra Fq F]

/-- The positive generator `δ ≥ 1` of the image of `Divisor.degree` on `Divisor Fq F`. -/
noncomputable def divDegGcd (hF : TauCeti.IsFunctionField Fq F) : ℕ :=
  @Nat.find (fun n ↦ 0 < n ∧ ∃ D : Divisor Fq F, Divisor.degree D = (n : ℤ))
    (Classical.decPred _)
    (by
      obtain ⟨P⟩ := Place.nonempty hF
      exact ⟨P.degree, Place.one_le_degree_of_isFunctionField P hF, WeilDivisor.ofPoint P, by simp⟩)

private theorem one_le_divDegGcd (hF : TauCeti.IsFunctionField Fq F) : 1 ≤ divDegGcd hF := by
  unfold divDegGcd
  obtain ⟨P⟩ := Place.nonempty hF
  exact Nat.succ_le_of_lt (@Nat.find_spec
    (fun n ↦ 0 < n ∧ ∃ D : Divisor Fq F, Divisor.degree D = (n : ℤ))
    (Classical.decPred _)
    ⟨P.degree, Place.one_le_degree_of_isFunctionField P hF, WeilDivisor.ofPoint P, by simp⟩).1

private theorem divDegGcd_pos (hF : TauCeti.IsFunctionField Fq F) : 0 < divDegGcd hF :=
  one_le_divDegGcd hF

private theorem exists_degree_eq_divDegGcd (hF : TauCeti.IsFunctionField Fq F) :
    ∃ D : Divisor Fq F, Divisor.degree D = (divDegGcd hF : ℤ) := by
  unfold divDegGcd
  obtain ⟨P⟩ := Place.nonempty hF
  exact (@Nat.find_spec
    (fun n ↦ 0 < n ∧ ∃ D : Divisor Fq F, Divisor.degree D = (n : ℤ))
    (Classical.decPred _)
    ⟨P.degree, Place.one_le_degree_of_isFunctionField P hF, WeilDivisor.ofPoint P, by simp⟩).2

private theorem divDegGcd_dvd_degree (hF : TauCeti.IsFunctionField Fq F) (D : Divisor Fq F) :
    (divDegGcd hF : ℤ) ∣ Divisor.degree D := by
  set δ := divDegGcd hF
  have hδpos : (0 : ℤ) < δ := Int.natCast_pos.mpr (divDegGcd_pos hF)
  obtain ⟨D₀, hD₀⟩ := exists_degree_eq_divDegGcd hF
  by_contra hndvd
  set r : ℤ := Divisor.degree D % (δ : ℤ)
  have hr0 : 0 ≤ r := Int.emod_nonneg _ hδpos.ne'
  have hrlt : r < δ := Int.emod_lt_of_pos _ hδpos
  have hrne : r ≠ 0 := fun h ↦ hndvd (Int.dvd_of_emod_eq_zero h)
  have hrpos : 0 < r := lt_of_le_of_ne hr0 hrne.symm
  have hDr : Divisor.degree (D - (Divisor.degree D / (δ : ℤ)) • D₀) = r := by
    rw [map_sub, map_zsmul, smul_eq_mul, hD₀]
    linarith [Int.mul_ediv_add_emod (Divisor.degree D) (δ : ℤ)]
  exact @Nat.find_min
    (fun n ↦ 0 < n ∧ ∃ E : Divisor Fq F, Divisor.degree E = (n : ℤ))
    (Classical.decPred _)
    (by obtain ⟨P⟩ := Place.nonempty hF
        exact ⟨P.degree, Place.one_le_degree_of_isFunctionField P hF, WeilDivisor.ofPoint P, by simp⟩)
    (r.toNat) (by change r.toNat < divDegGcd hF; omega)
    ⟨by omega, _, by rw [hDr, Int.toNat_of_nonneg hr0]⟩

theorem exists_divisor_degree_eq_one_iff_divDegGcd_eq_one (hF : TauCeti.IsFunctionField Fq F) :
    (∃ D : Divisor Fq F, Divisor.degree D = 1) ↔ divDegGcd hF = 1 := by
  constructor
  · rintro ⟨D, hD⟩
    have hdvd := divDegGcd_dvd_degree hF D
    rw [hD] at hdvd
    have := Int.le_of_dvd zero_lt_one hdvd
    have := one_le_divDegGcd hF
    omega
  · intro h
    obtain ⟨D, hD⟩ := exists_degree_eq_divDegGcd hF
    exact ⟨D, by simpa [h] using hD⟩

/-- Number of effective divisors of degree `n` on `F / Fq`. -/
noncomputable def effDivisorCount (Fq F : Type*) [Field Fq] [Field F] [Algebra Fq F]
    (n : ℕ) : ℕ :=
  Nat.card {D : Divisor Fq F // 0 ≤ D ∧ Divisor.degree D = (n : ℤ)}

private theorem effDivisorCount_zero (hF : TauCeti.IsFunctionField Fq F) :
    effDivisorCount Fq F 0 = 1 := by
  rw [effDivisorCount]
  have hsub : {D : Divisor Fq F // 0 ≤ D ∧ Divisor.degree D = 0} ≃ Unit :=
    { toFun := fun _ ↦ ()
      invFun := fun _ ↦ ⟨0, le_rfl, map_zero _⟩
      left_inv := fun ⟨D, hD0, hDdeg⟩ ↦ Subtype.ext ((Divisor.degree_eq_zero_iff hF hD0).mp hDdeg).symm
      right_inv := fun _ ↦ rfl }
  simpa using Nat.card_congr hsub

private theorem effDivisorCount_eq_zero_of_not_dvd (hF : TauCeti.IsFunctionField Fq F) {n : ℕ}
    (hn : ¬ divDegGcd hF ∣ n) : effDivisorCount Fq F n = 0 := by
  rw [effDivisorCount]
  have : IsEmpty {D : Divisor Fq F // 0 ≤ D ∧ Divisor.degree D = (n : ℤ)} :=
    ⟨fun ⟨D, _, hDdeg⟩ ↦ hn (Int.natCast_dvd_natCast.mp (hDdeg ▸ divDegGcd_dvd_degree hF D))⟩
  exact Nat.card_of_isEmpty

variable [Finite Fq]

/-- Finite set of places of `F / Fq` of degree at most `n`. -/
noncomputable def finPlacesLe (hF : TauCeti.IsFunctionField Fq F) (n : ℕ) :
    Finset (Place Fq F) :=
  (Place.finite_setOf_degree_le hF n).toFinset

@[simp]
theorem mem_finPlacesLe (hF : TauCeti.IsFunctionField Fq F) {n : ℕ} {P : Place Fq F} :
    P ∈ finPlacesLe hF n ↔ P.degree ≤ n := by
  simp [finPlacesLe]

/-- Finite set of places of `F / Fq` whose degree divides `n` (valid for `1 ≤ n`). -/
noncomputable def finPlacesDvd (hF : TauCeti.IsFunctionField Fq F) {n : ℕ} (_hn : 1 ≤ n) :
    Finset (Place Fq F) :=
  (finPlacesLe hF n).filter fun P ↦ P.degree ∣ n

@[simp]
theorem mem_finPlacesDvd (hF : TauCeti.IsFunctionField Fq F) {n : ℕ} (hn : 1 ≤ n)
    {P : Place Fq F} :
    P ∈ finPlacesDvd hF hn ↔ P.degree ∣ n := by
  rw [finPlacesDvd, Finset.mem_filter, mem_finPlacesLe]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨Nat.le_of_dvd hn h, h⟩⟩

theorem zetaPlaceSum_eq_sum_finPlacesDvd (hF : TauCeti.IsFunctionField Fq F) {n : ℕ} (hn : 1 ≤ n) :
    zetaPlaceSum Fq F n = ∑ P ∈ finPlacesDvd hF hn, P.degree := by
  classical
  rw [zetaPlaceSum]
  have hfiber :
      ∑ P ∈ finPlacesDvd hF hn, P.degree =
        ∑ d ∈ n.divisors, ∑ P ∈ finPlacesDvd hF hn with P.degree = d, d := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := fun P : Place Fq F ↦ P.degree)
      (t := n.divisors) (s := finPlacesDvd hF hn)]
    · refine Finset.sum_congr rfl fun d _ ↦ Finset.sum_congr rfl fun P hP ↦ ?_
      exact (Finset.mem_filter.mp hP).2
    · intro P hP
      exact Nat.mem_divisors.mpr ⟨(mem_finPlacesDvd hF hn).mp hP, Nat.ne_of_gt hn⟩
  rw [hfiber]
  refine Finset.sum_congr rfl fun d hd ↦ ?_
  have hdvd : d ∣ n := (Nat.mem_divisors.mp hd).1
  have hdle : d ≤ n := Nat.le_of_dvd hn hdvd
  have hfin : {P : Place Fq F | P.degree = d}.Finite :=
    (Place.finite_setOf_degree_le hF n).subset fun P hP ↦ by
      change P.degree ≤ n
      exact hP ▸ hdle
  have _ : Finite {P : Place Fq F // P.degree = d} := hfin.to_subtype
  have heqv : {P : Place Fq F // P.degree = d} ≃
      ↥(Finset.filter (fun P : Place Fq F ↦ P.degree = d) (finPlacesDvd hF hn)) :=
    { toFun := fun ⟨P, hP⟩ ↦ ⟨P, Finset.mem_filter.mpr
        ⟨(mem_finPlacesDvd hF hn).mpr (hP ▸ hdvd), hP⟩⟩
      invFun := fun ⟨P, hP⟩ ↦ ⟨P, (Finset.mem_filter.mp hP).2⟩
      left_inv := fun ⟨_, _⟩ ↦ rfl
      right_inv := fun ⟨_, _⟩ ↦ rfl }
  rw [Nat.card_congr heqv, Nat.card_eq_fintype_card, Fintype.card_coe, Finset.sum_const,
    smul_eq_mul, mul_comm]

private theorem powerSeries_mk_pow_mul_one_sub_C_mul_X_eq_one {R : Type*} [Ring R] (a : R) :
    PowerSeries.mk (fun n ↦ a ^ n) * (1 - PowerSeries.C a * PowerSeries.X) = 1 := by
  rw [mul_sub, mul_one, ← mul_assoc, PowerSeries.ext_iff]
  rintro (_ | n) <;> simp [pow_succ]

private theorem one_sub_X_pow_eq_expand {R : Type*} [CommRing R] (d : ℕ) (hd : d ≠ 0) :
    PowerSeries.expand d hd (1 - PowerSeries.C (1 : R) * PowerSeries.X) =
      1 - PowerSeries.X ^ d := by
  simp [map_sub, map_one]

private theorem expand_mk_one_mul_one_sub_X_pow_local {R : Type*} [CommRing R] (d : ℕ)
    (hd : d ≠ 0) :
    PowerSeries.expand d hd (PowerSeries.mk 1 : PowerSeries R) * (1 - PowerSeries.X ^ d) = 1 := by
  rw [← one_sub_X_pow_eq_expand d hd, ← map_mul]
  have hmk : (PowerSeries.mk 1 : PowerSeries R) = PowerSeries.mk fun n ↦ (1 : R) ^ n := by
    ext n; simp
  rw [hmk, powerSeries_mk_pow_mul_one_sub_C_mul_X_eq_one, map_one]

/-- Number of effective divisors of degree `n` supported on a finite set `S` of places. -/
private noncomputable def divisorCountOn (Fq F : Type*) [Field Fq] [Field F] [Algebra Fq F]
    (S : Finset (Place Fq F)) (n : ℕ) : ℕ :=
  Nat.card {D : Divisor Fq F // 0 ≤ D ∧ D.support ⊆ S ∧ Divisor.degree D = (n : ℤ)}

private theorem effDivisorCount_eq_divisorCountOn_finPlacesLe (hF : TauCeti.IsFunctionField Fq F)
    {n m : ℕ} (hnm : n ≤ m) :
    effDivisorCount Fq F n = divisorCountOn Fq F (finPlacesLe hF m) n := by
  rw [effDivisorCount, divisorCountOn]
  refine Nat.card_congr
    { toFun := fun ⟨D, hD0, hDdeg⟩ ↦ ⟨D, hD0, ?_, hDdeg⟩
      invFun := fun ⟨D, hD0, _, hDdeg⟩ ↦ ⟨D, hD0, hDdeg⟩
      left_inv := fun ⟨_, _, _⟩ ↦ rfl
      right_inv := fun ⟨_, _, _, _⟩ ↦ rfl }
  intro P hP
  rw [Finsupp.mem_support_iff] at hP
  have hle := Divisor.degree_le_degree_of_coeff_ne_zero hD0 hP
  rw [hDdeg] at hle
  rw [mem_finPlacesLe]
  omega

private theorem coeff_prod_expand_mk_one_eq_divisorCountOn (hF : TauCeti.IsFunctionField Fq F)
    (S : Finset (Place Fq F)) :
    ∀ n : ℕ, PowerSeries.coeff n
        (∏ P ∈ S, PowerSeries.expand P.degree
          (by have := Place.one_le_degree_of_isFunctionField P hF; omega)
          (PowerSeries.mk 1 : PowerSeries ℚ)) =
      (divisorCountOn Fq F S n : ℚ) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    intro n
    simp only [Finset.prod_empty, PowerSeries.coeff_one, divisorCountOn]
    rcases eq_or_ne n 0 with rfl | hn0
    · have heqv : {D : Divisor Fq F // 0 ≤ D ∧ D.support ⊆ ∅ ∧ Divisor.degree D = 0} ≃ Unit :=
        { toFun := fun _ ↦ (), invFun := fun _ ↦ ⟨0, le_rfl, by simp, map_zero _⟩
          left_inv := fun ⟨D, _, hsub, _⟩ ↦ Subtype.ext <| Eq.symm <| Finsupp.ext fun P ↦
            by_contra fun hP ↦ Finset.notMem_empty P (hsub (Finsupp.mem_support_iff.mpr hP))
          right_inv := fun _ ↦ rfl }
      rw [show Nat.card {D : Divisor Fq F // 0 ≤ D ∧ D.support ⊆ ∅ ∧ Divisor.degree D = ((0 : ℕ) : ℤ)} = 1 from
        (Nat.card_congr heqv).trans Nat.card_unique]
      simp
    · have : IsEmpty {D : Divisor Fq F // 0 ≤ D ∧ D.support ⊆ ∅ ∧ Divisor.degree D = (n : ℤ)} :=
        ⟨fun ⟨D, _, hsub, hdeg⟩ ↦ by
          have hD0 : D = 0 := Finsupp.ext fun P ↦
            by_contra fun hP ↦ Finset.notMem_empty P (hsub (Finsupp.mem_support_iff.mpr hP))
          rw [hD0, map_zero] at hdeg; exact hn0 (Int.natCast_inj.mp hdeg.symm)⟩
      rw [Nat.card_of_isEmpty]; simp [hn0]
  | @insert P₀ S hP₀ ih =>
    intro n
    set d := P₀.degree
    have hd : 1 ≤ d := Place.one_le_degree_of_isFunctionField P₀ hF
    have hd0 : d ≠ 0 := by omega
    rw [Finset.prod_insert hP₀, PowerSeries.coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun x y ↦
        PowerSeries.coeff x (PowerSeries.expand d hd0 (PowerSeries.mk 1 : PowerSeries ℚ)) *
          PowerSeries.coeff y
            (∏ P ∈ S, PowerSeries.expand P.degree
              (by have := Place.one_le_degree_of_isFunctionField P hF; omega)
              (PowerSeries.mk 1 : PowerSeries ℚ))) n]
    have hcoeff_split :
        (∑ x ∈ Finset.range (n + 1),
          PowerSeries.coeff x (PowerSeries.expand d hd0 (PowerSeries.mk 1 : PowerSeries ℚ)) *
            PowerSeries.coeff (n - x)
              (∏ P ∈ S, PowerSeries.expand P.degree
                (by have := Place.one_le_degree_of_isFunctionField P hF; omega)
                (PowerSeries.mk 1 : PowerSeries ℚ))) =
          ∑ k ∈ Finset.range (n / d + 1), (divisorCountOn Fq F S (n - k * d) : ℚ) := by
      have hterm : ∀ x ∈ Finset.range (n + 1),
          PowerSeries.coeff x (PowerSeries.expand d hd0 (PowerSeries.mk 1 : PowerSeries ℚ)) *
            PowerSeries.coeff (n - x)
              (∏ P ∈ S, PowerSeries.expand P.degree
                (by have := Place.one_le_degree_of_isFunctionField P hF; omega)
                (PowerSeries.mk 1 : PowerSeries ℚ)) =
            if d ∣ x then (divisorCountOn Fq F S (n - x) : ℚ) else 0 := fun x _ ↦ by
        rw [PowerSeries.coeff_expand, ih (n - x)]
        simp only [PowerSeries.coeff_mk, Pi.one_apply]; split_ifs <;> ring
      rw [Finset.sum_congr rfl hterm, ← Finset.sum_filter]
      refine Finset.sum_bij (fun x _ ↦ x / d)
        (fun x hx ↦ Finset.mem_range.mpr <| Nat.lt_succ_of_le <|
          Nat.div_le_div_right (by rw [Finset.mem_filter, Finset.mem_range] at hx; omega))
        (fun a ha b hb hab ↦ by
          rw [Finset.mem_filter] at ha hb
          rw [← Nat.div_mul_cancel ha.2, ← Nat.div_mul_cancel hb.2, hab])
        (fun k hk ↦ ⟨k * d, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr <| by
          have := Nat.mul_le_mul_right d (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))
          have := Nat.div_mul_le_self n d; omega, dvd_mul_left d k⟩, Nat.mul_div_cancel k hd⟩)
        (fun x hx ↦ by rw [Nat.div_mul_cancel (Finset.mem_filter.mp hx).2])
    rw [hcoeff_split]
    have hself : (WeilDivisor.ofPoint P₀) P₀ = 1 := WeilDivisor.coeff_ofPoint_self P₀
    have hne_pt : ∀ {Q : Place Fq F}, Q ≠ P₀ → (WeilDivisor.ofPoint P₀) Q = 0 :=
      fun h ↦ WeilDivisor.coeff_ofPoint_of_ne h
    have heqv : {D : Divisor Fq F // 0 ≤ D ∧ D.support ⊆ insert P₀ S ∧ Divisor.degree D = (n : ℤ)} ≃
        Σ k : Fin (n / d + 1),
          {D' : Divisor Fq F // 0 ≤ D' ∧ D'.support ⊆ S ∧ Divisor.degree D' = ((n - k.1 * d : ℕ) : ℤ)} :=
      { toFun := fun ⟨D, hD0, hsub, hdeg⟩ ↦
          let k := (D P₀).toNat
          have hk_int : (k : ℤ) = D P₀ := Int.toNat_of_nonneg (hD0 P₀)
          have hkd_le : k * d ≤ n := by
            have hsubD : (D P₀) • WeilDivisor.ofPoint P₀ ≤ D := fun Q ↦ by
              by_cases hQP : Q = P₀
              · rw [hQP, Finsupp.smul_apply, smul_eq_mul, hself, mul_one]
              · rw [Finsupp.smul_apply, smul_eq_mul, hne_pt hQP, mul_zero]; exact hD0 Q
            have hdeg_le := Divisor.degree_nonneg (sub_nonneg.mpr hsubD)
            rw [map_sub, map_zsmul, smul_eq_mul, Divisor.degree_ofPoint, hdeg, ← hk_int] at hdeg_le
            dsimp only [d] at *; omega
          ⟨⟨k, Nat.lt_succ_of_le ((Nat.le_div_iff_mul_le hd).mpr hkd_le)⟩,
            ⟨D - D P₀ • WeilDivisor.ofPoint P₀,
              fun Q ↦ by
                change 0 ≤ (D - D P₀ • WeilDivisor.ofPoint P₀) Q
                by_cases hQP : Q = P₀
                · rw [hQP, Finsupp.sub_apply, Finsupp.smul_apply, smul_eq_mul, hself, mul_one, sub_self]
                · rw [Finsupp.sub_apply, Finsupp.smul_apply, smul_eq_mul, hne_pt hQP, mul_zero, sub_zero]; exact hD0 Q,
              fun Q hQ ↦ by
                rw [Finsupp.mem_support_iff, Finsupp.sub_apply] at hQ
                by_cases hQP : Q = P₀
                · subst hQP; simp [Finsupp.smul_apply, hself] at hQ
                · simp only [Finsupp.smul_apply, smul_eq_mul, hne_pt hQP, mul_zero, sub_zero] at hQ
                  exact (Finset.mem_insert.mp (hsub (Finsupp.mem_support_iff.mpr hQ))).resolve_left hQP,
              by rw [map_sub, map_zsmul, smul_eq_mul, Divisor.degree_ofPoint, hdeg, ← hk_int,
                  Nat.cast_sub hkd_le]; push_cast; ring⟩⟩
        invFun := fun ⟨k, ⟨D', hD'0, hsub', hdeg'⟩⟩ ↦
          ⟨(k.1 : ℤ) • WeilDivisor.ofPoint P₀ + D',
            fun Q ↦ by
              by_cases hQP : Q = P₀
              · rw [Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul, hQP, hself, mul_one]
                exact add_nonneg (Int.natCast_nonneg _) (hD'0 _)
              · rw [Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul, hne_pt hQP, mul_zero, zero_add]
                exact hD'0 Q,
            fun Q hQ ↦ by
              rw [Finsupp.mem_support_iff, Finsupp.add_apply] at hQ
              by_cases hQP : Q = P₀
              · subst hQP; exact Finset.mem_insert_self _ _
              · simp only [Finsupp.smul_apply, smul_eq_mul, hne_pt hQP, mul_zero, zero_add] at hQ
                exact Finset.mem_insert_of_mem (hsub' (Finsupp.mem_support_iff.mpr hQ)),
            by have hkd_le : k.1 * d ≤ n := (Nat.le_div_iff_mul_le hd).mp (Nat.lt_succ_iff.mp k.2)
               rw [map_add, map_zsmul, smul_eq_mul, Divisor.degree_ofPoint, hdeg', Nat.cast_sub hkd_le]
               push_cast; ring⟩
        left_inv := fun ⟨D, hD0, _, _⟩ ↦ Subtype.ext <| Finsupp.ext fun Q ↦ by
          dsimp only; rw [Finsupp.add_apply, Finsupp.sub_apply, Finsupp.smul_apply, Finsupp.smul_apply,
            smul_eq_mul, smul_eq_mul]
          by_cases hQP : Q = P₀
          · rw [hQP, hself, mul_one, mul_one, Int.toNat_of_nonneg (hD0 P₀), add_sub_cancel]
          · rw [hne_pt hQP, mul_zero, mul_zero, zero_add, sub_zero]
        right_inv := fun ⟨k, ⟨D', _, hsub', _⟩⟩ ↦ by
          have hD'P₀ : D' P₀ = 0 := Finsupp.notMem_support_iff.mp fun h ↦ hP₀ (hsub' h)
          have hsum_int : ((k.1 : ℤ) • WeilDivisor.ofPoint P₀ + D') P₀ = (k.1 : ℤ) := by
            simp [Finsupp.add_apply, Finsupp.smul_apply, hself, hD'P₀]
          have hsum_P₀ : (((k.1 : ℤ) • WeilDivisor.ofPoint P₀ + D') P₀).toNat = k.1 := by rw [hsum_int]; simp
          refine Sigma.ext (Fin.ext hsum_P₀) ?_
          have hD'_eq : ((k.1 : ℤ) • WeilDivisor.ofPoint P₀ + D') -
              ((k.1 : ℤ) • WeilDivisor.ofPoint P₀ + D') P₀ • WeilDivisor.ofPoint P₀ = D' := by
            rw [hsum_int]; exact add_sub_cancel_left _ D'
          have hheq : ∀ {j₁ j₂ : ℕ} (_ : j₁ = j₂)
              (x : {E : Divisor Fq F // 0 ≤ E ∧ E.support ⊆ S ∧
                Divisor.degree E = ((n - j₁ * d : ℕ) : ℤ)})
              (y : {E : Divisor Fq F // 0 ≤ E ∧ E.support ⊆ S ∧
                Divisor.degree E = ((n - j₂ * d : ℕ) : ℤ)}), x.1 = y.1 → HEq x y := by
            rintro j₁ _ rfl ⟨x, _⟩ ⟨y, _⟩ rfl; rfl
          exact hheq hsum_P₀ _ _ hD'_eq }
    have : ∀ a : Fin (n / d + 1),
        Finite {D' : Divisor Fq F // 0 ≤ D' ∧ D'.support ⊆ S ∧
          Divisor.degree D' = ((n - a.1 * d : ℕ) : ℤ)} := fun a ↦
      ((Divisor.finite_setOf_nonneg_degree_le hF (n - a.1 * d)).subset
        (t := {D' : Divisor Fq F | 0 ≤ D' ∧ D'.support ⊆ S ∧
          Divisor.degree D' = ((n - a.1 * d : ℕ) : ℤ)})
        fun _ h ↦ ⟨h.1, le_of_eq h.2.2⟩).to_subtype
    simp only [divisorCountOn]
    rw [Nat.card_congr heqv, Nat.card_sigma,
      Fin.sum_univ_eq_sum_range (fun k : ℕ ↦ Nat.card {D' : Divisor Fq F //
        0 ≤ D' ∧ D'.support ⊆ S ∧ Divisor.degree D' = ((n - k * d : ℕ) : ℤ)}) (n / d + 1),
      Nat.cast_sum]

/-- Formal power series zeta function `Z_F(T) = ∑_{n ≥ 0} a_n T^n` in `ℚ⟦X⟧`. -/
noncomputable def zetaSeries (Fq F : Type*) [Field Fq] [Field F] [Algebra Fq F] :
    PowerSeries ℚ :=
  PowerSeries.mk fun n ↦ (effDivisorCount Fq F n : ℚ)

omit [Finite Fq] in
theorem constantCoeff_zetaSeries (hF : TauCeti.IsFunctionField Fq F) :
    PowerSeries.constantCoeff (zetaSeries Fq F) = 1 := by
  simp [zetaSeries, effDivisorCount_zero hF]

private theorem logOf_expand {A : Type*} [CommRing A] [Algebra ℚ A]
    (p : ℕ) (hp : p ≠ 0) {f : PowerSeries A} (hf : PowerSeries.constantCoeff f = 1) :
    PowerSeries.logOf (PowerSeries.expand p hp f) = PowerSeries.expand p hp (PowerSeries.logOf f) := by
  have hlogc : PowerSeries.constantCoeff (PowerSeries.logOf f) = 0 :=
    PowerSeries.constantCoeff_logOf hf
  have hsub : PowerSeries.HasSubst (PowerSeries.logOf f) := by
    rw [PowerSeries.HasSubst, show MvPowerSeries.constantCoeff (PowerSeries.logOf f) = 0 from hlogc]
    exact IsNilpotent.zero
  have hc : PowerSeries.constantCoeff (PowerSeries.expand p hp (PowerSeries.logOf f)) = 0 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff, PowerSeries.coeff_expand]
    simp [hlogc]
  have hsubst := PowerSeries.expand_subst p hp hsub (PowerSeries.exp A)
  rw [PowerSeries.subst_exp_logOf hf] at hsubst
  change PowerSeries.logOf (MvPowerSeries.expand p hp f) =
    MvPowerSeries.expand p hp (PowerSeries.logOf f)
  rw [hsubst, PowerSeries.logOf_subst_exp
    (show PowerSeries.constantCoeff (MvPowerSeries.expand p hp (PowerSeries.logOf f)) = 0 from hc)]

private theorem coeff_zetaSeries_eq_prod_cutoff (hF : TauCeti.IsFunctionField Fq F) {n m : ℕ}
    (hnm : n ≤ m) :
    PowerSeries.coeff n (zetaSeries Fq F) =
      PowerSeries.coeff n
        (∏ P ∈ finPlacesLe hF m,
          PowerSeries.expand P.degree
            (by have := Place.one_le_degree_of_isFunctionField P hF; omega)
            (PowerSeries.mk 1 : PowerSeries ℚ)) := by
  rw [zetaSeries, PowerSeries.coeff_mk, coeff_prod_expand_mk_one_eq_divisorCountOn hF,
    effDivisorCount_eq_divisorCountOn_finPlacesLe hF hnm]

private theorem logOf_one_sub_X_pow (d : ℕ) (hd : 1 ≤ d) :
    PowerSeries.logOf (1 - PowerSeries.X ^ d : PowerSeries ℚ) =
      PowerSeries.mk fun k ↦ (k : ℚ)⁻¹ • (if d ∣ k then -(d : ℚ) else 0) := by
  have hd0 : d ≠ 0 := by omega
  rw [← one_sub_X_pow_eq_expand d hd0, logOf_expand d hd0 (by simp),
    PowerSeries.logOf_one_sub_C_mul_X]
  ext k
  rw [PowerSeries.coeff_expand]
  split_ifs with hk
  · obtain ⟨m, rfl⟩ := hk
    rw [Nat.mul_div_cancel_left _ hd]
    rcases eq_or_ne m 0 with rfl | hm0
    · simp
    · simp only [PowerSeries.coeff_mk, smul_eq_mul, one_pow, mul_neg, mul_one,
        dvd_mul_right d m, ↓reduceIte, Nat.cast_mul]
      field_simp [show (d : ℚ) ≠ 0 by exact_mod_cast hd0]
  · simp only [PowerSeries.coeff_mk, hk, ↓reduceIte, smul_zero]

private theorem logOf_expand_mk_one (d : ℕ) (hd : 1 ≤ d) :
    PowerSeries.logOf (PowerSeries.expand d (by omega) (PowerSeries.mk 1 : PowerSeries ℚ)) =
      PowerSeries.mk fun k ↦ (k : ℚ)⁻¹ • (if d ∣ k then (d : ℚ) else 0) := by
  set E := PowerSeries.expand d (by omega) (PowerSeries.mk 1 : PowerSeries ℚ)
  set Fpow : PowerSeries ℚ := 1 - PowerSeries.X ^ d
  have hmul : E * Fpow = 1 := expand_mk_one_mul_one_sub_X_pow_local d (by omega)
  have hEc : PowerSeries.constantCoeff E = 1 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff, PowerSeries.coeff_expand]
    simp
  have hFc : PowerSeries.constantCoeff Fpow = 1 := by
    rw [map_sub, map_one, map_pow, PowerSeries.constantCoeff_X, zero_pow (by omega), sub_zero]
  have hlog := PowerSeries.logOf_mul hEc hFc
  rw [hmul, PowerSeries.logOf_one] at hlog
  have hE : PowerSeries.logOf E = -PowerSeries.logOf Fpow := eq_neg_of_add_eq_zero_left hlog.symm
  rw [hE, logOf_one_sub_X_pow d hd]
  ext k
  simp only [PowerSeries.coeff_mk, map_neg, smul_eq_mul]
  split_ifs <;> ring

/-- The formal logarithm of `zetaSeries Fq F` is `∑_{n ≥ 1} (zetaPlaceSum Fq F n) T^n / n`. -/
theorem logOf_zetaSeries (hF : TauCeti.IsFunctionField Fq F) :
    PowerSeries.logOf (zetaSeries Fq F) =
      PowerSeries.mk fun k ↦ (k : ℚ)⁻¹ • (zetaPlaceSum Fq F k : ℚ) := by
  rw [PowerSeries.logOf_eq_mk_iff (constantCoeff_zetaSeries hF)]
  ext m
  set N := m + 1
  set S := finPlacesLe hF N
  set E : PowerSeries ℚ :=
    ∏ P ∈ S, PowerSeries.expand P.degree
      (by have := Place.one_le_degree_of_isFunctionField P hF; omega)
      (PowerSeries.mk 1 : PowerSeries ℚ)
  have hEc : PowerSeries.constantCoeff E = 1 := by
    rw [map_prod]
    refine Finset.prod_eq_one fun P _ ↦ ?_
    rw [← PowerSeries.coeff_zero_eq_constantCoeff, PowerSeries.coeff_expand]
    simp
  let t : ℕ → ℚ := fun k ↦ ∑ P ∈ S, if P.degree ∣ k then (P.degree : ℚ) else 0
  have hlogE : PowerSeries.logOf E = PowerSeries.mk fun k ↦ (k : ℚ)⁻¹ • t k := by
    rw [PowerSeries.logOf_prod]
    · ext k
      simp only [map_sum, PowerSeries.coeff_mk, smul_eq_mul, t]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun P _ ↦ ?_
      rw [logOf_expand_mk_one P.degree (Place.one_le_degree_of_isFunctionField P hF),
        PowerSeries.coeff_mk, smul_eq_mul]
    · intro P _
      rw [← PowerSeries.coeff_zero_eq_constantCoeff, PowerSeries.coeff_expand]
      simp
  have hEeq := (PowerSeries.logOf_eq_mk_iff hEc t).mp hlogE
  have hcoeff_le : ∀ j ≤ N, PowerSeries.coeff j (zetaSeries Fq F) = PowerSeries.coeff j E :=
    fun j hj ↦ coeff_zetaSeries_eq_prod_cutoff hF hj
  have ht_eq : ∀ k, 1 ≤ k → k ≤ N → t k = (zetaPlaceSum Fq F k : ℚ) := by
    intro k hk1 hkN
    rw [zetaPlaceSum_eq_sum_finPlacesDvd hF hk1]
    simp only [t]
    push_cast
    rw [← Finset.sum_filter]
    refine Finset.sum_congr ?_ fun _ _ ↦ rfl
    ext P
    simp only [Finset.mem_filter, mem_finPlacesLe, mem_finPlacesDvd hF hk1, S]
    exact ⟨fun h ↦ h.2, fun h ↦ ⟨le_trans (Nat.le_of_dvd hk1 h) hkN, h⟩⟩
  have hRHS : PowerSeries.coeff m (PowerSeries.derivative (R := ℚ) (zetaSeries Fq F)) =
      PowerSeries.coeff m (PowerSeries.derivative (R := ℚ) E) := by
    simp only [PowerSeries.coeff_derivative]
    rw [hcoeff_le (m + 1) le_rfl]
  have hLHS :
      PowerSeries.coeff m
          ((PowerSeries.mk fun k ↦ (zetaPlaceSum Fq F (k + 1) : ℚ)) * zetaSeries Fq F) =
        PowerSeries.coeff m ((PowerSeries.mk fun k ↦ t (k + 1)) * E) := by
    simp only [PowerSeries.coeff_mul]
    refine Finset.sum_congr rfl fun x hx ↦ ?_
    have hxle : x.1 ≤ m ∧ x.2 ≤ m := by
      have := Finset.mem_antidiagonal.mp hx
      omega
    simp only [PowerSeries.coeff_mk]
    rw [ht_eq (x.1 + 1) (Nat.succ_pos _) (by omega), hcoeff_le x.2 (by omega)]
  rw [hLHS, hRHS, hEeq]

/-- Complete linear system equivalence with `(riemannRochSpace D \ {0}) / Fqˣ`. -/
private noncomputable def unitsProdCompleteLinearSystemEquiv
    (hF : TauCeti.IsFunctionField Fq F) (hex : IsIntegrallyClosedIn Fq F)
    (D : Divisor Fq F) :
    Fqˣ × {E : Divisor Fq F // E ∈ (Place.orderSystem hF).completeLinearSystem D} ≃
      {f : ↥(riemannRochSpace (k := Fq) D) // f ≠ 0} := by
  classical
  let φ : {f : ↥(riemannRochSpace (k := Fq) D) // f ≠ 0} →
      {E : Divisor Fq F // E ∈ (Place.orderSystem hF).completeLinearSystem D} :=
    fun ⟨⟨f, hf⟩, hf0⟩ ↦
      have hfF : f ≠ 0 := fun h ↦ hf0 (Subtype.ext h)
      ⟨Divisor.principal hF (Units.mk0 f hfF) + D,
        (Place.orderSystem hF).mem_completeLinearSystem.mpr
          ⟨(mem_riemannRochSpace_units_iff hF (z := Units.mk0 f hfF)).mp hf,
            (Divisor.linearlyEquivalent_iff hF).mpr
              ⟨(Units.mk0 f hfF)⁻¹, by rw [Divisor.principal_inv]; abel_nf⟩⟩⟩
  have hφ_surj : Function.Surjective φ := by
    rintro ⟨E, hE⟩
    rw [(Place.orderSystem hF).mem_completeLinearSystem] at hE
    obtain ⟨u, hu⟩ := (Divisor.linearlyEquivalent_iff hF).mp hE.2
    have hED : E = Divisor.principal hF u⁻¹ + D := by rw [Divisor.principal_inv, hu]; abel_nf
    refine ⟨⟨⟨(u⁻¹ : Fˣ).1, (mem_riemannRochSpace_units_iff hF (z := u⁻¹)).mpr (hED ▸ hE.1)⟩,
      fun h0 ↦ (Units.ne_zero u⁻¹) (congrArg Subtype.val h0)⟩, ?_⟩
    ext1; simp only [φ]; rw [show Units.mk0 ((u⁻¹ : Fˣ).1) (Units.ne_zero u⁻¹) = u⁻¹ from Units.ext rfl, ← hED]
  let sec := fun E ↦ Classical.choose (hφ_surj E)
  have hsec : ∀ E, φ (sec E) = E := fun E ↦ Classical.choose_spec (hφ_surj E)
  have hprinc_eq : ∀ f : {f : ↥(riemannRochSpace (k := Fq) D) // f ≠ 0},
      Divisor.principal hF (Units.mk0 (f.1 : F) (fun h ↦ f.2 (Subtype.ext h))) =
        Divisor.principal hF (Units.mk0 ((sec (φ f)).1 : F) (fun h ↦ (sec (φ f)).2 (Subtype.ext h))) :=
    fun f ↦ by simpa [φ] using congrArg Subtype.val (hsec (φ f)).symm
  refine
    { toFun := fun ⟨c, E⟩ ↦ ⟨c • (sec E).1, fun h0 ↦ (sec E).2 (by simpa using congrArg ((c⁻¹) • ·) h0)⟩
      invFun := fun f ↦ ⟨Classical.choose (Divisor.exists_units_algebraMap_mul_of_principal_eq hF hex (hprinc_eq f)), φ f⟩
      left_inv := fun ⟨c, E⟩ ↦ ?_
      right_inv := fun f ↦ by
        have hc := Classical.choose_spec (Divisor.exists_units_algebraMap_mul_of_principal_eq hF hex (hprinc_eq f))
        ext1; ext1
        simpa [Units.smul_def, Algebra.smul_def] using hc.symm }
  have hc_ne : c • (sec E).1 ≠ 0 := fun h0 ↦ (sec E).2 (by simpa using congrArg ((c⁻¹) • ·) h0)
  have hphi_smul : φ ⟨c • (sec E).1, hc_ne⟩ = E := by
    refine (?_ : φ ⟨c • (sec E).1, hc_ne⟩ = φ (sec E)).trans (hsec E)
    ext1; simp only [φ]
    have hf₀ : ((sec E).1 : F) ≠ 0 := fun h0 ↦ (sec E).2 (Subtype.ext h0)
    have hcs_ne : ((c • (sec E).1 : ↥(riemannRochSpace (k := Fq) D)) : F) ≠ 0 := fun h0 ↦ hc_ne (Subtype.ext h0)
    have hu_eq : Units.mk0 ((c • (sec E).1 : ↥(riemannRochSpace (k := Fq) D)) : F) hcs_ne =
        Units.map (algebraMap Fq F).toMonoidHom c * Units.mk0 ((sec E).1 : F) hf₀ := by
      ext; simp [Units.smul_def, Algebra.smul_def]
    rw [hu_eq, Divisor.principal_mul, (Divisor.principal_eq_zero_iff hF hex _).mpr ⟨(c : Fq), rfl⟩, zero_add]
  refine Prod.ext ?_ hphi_smul
  set f' : {f : ↥(riemannRochSpace (k := Fq) D) // f ≠ 0} := ⟨c • (sec E).1, hc_ne⟩
  have hc_spec := Classical.choose_spec (Divisor.exists_units_algebraMap_mul_of_principal_eq hF hex (hprinc_eq f'))
  have hsec_eq : ((sec (φ f')).1 : F) = ((sec E).1 : F) := by rw [hphi_smul]
  have hf₀ne : ((sec (φ f')).1 : F) ≠ 0 := fun h0 ↦ (sec (φ f')).2 (Subtype.ext h0)
  refine Units.ext ((algebraMap Fq F).injective (mul_right_cancel₀ hf₀ne ?_))
  calc (algebraMap Fq F _ : F) * ((sec (φ f')).1 : F)
      = (f'.1 : F) := hc_spec.symm
    _ = (algebraMap Fq F c : F) * ((sec E).1 : F) := by simp [f', Units.smul_def, Algebra.smul_def]
    _ = (algebraMap Fq F c : F) * ((sec (φ f')).1 : F) := by rw [hsec_eq]

private theorem card_completeLinearSystem_mul (hF : TauCeti.IsFunctionField Fq F)
    (hex : IsIntegrallyClosedIn Fq F) (D : Divisor Fq F) :
    (Nat.card Fq - 1) *
        Nat.card {E : Divisor Fq F // E ∈ (Place.orderSystem hF).completeLinearSystem D} =
      Nat.card Fq ^ Divisor.dim (k := Fq) D - 1 := by
  have _ := finiteDimensional_riemannRochSpace hF D
  have _ : Finite ↥(riemannRochSpace (k := Fq) D) := Module.finite_of_finite Fq
  let _ : DecidableEq Fq := Classical.decEq Fq
  let _ : DecidableEq ↥(riemannRochSpace (k := Fq) D) := Classical.decEq _
  have _ : Finite {f : ↥(riemannRochSpace (k := Fq) D) // f ≠ 0} := Subtype.finite
  let _ : Fintype ↥(riemannRochSpace (k := Fq) D) := Fintype.ofFinite _
  let _ : Fintype Fq := Fintype.ofFinite Fq
  have heq1 := Nat.card_congr (unitsProdCompleteLinearSystemEquiv hF hex D)
  rw [Nat.card_prod, Nat.card_eq_fintype_card (α := Fqˣ), Fintype.card_units,
    ← Nat.card_eq_fintype_card (α := Fq)] at heq1
  rw [heq1]
  have heqv0 : {f : ↥(riemannRochSpace (k := Fq) D) // f ≠ 0} ⊕ Unit ≃
      ↥(riemannRochSpace (k := Fq) D) :=
    { toFun := Sum.elim Subtype.val (fun _ ↦ 0)
      invFun := fun f ↦ if h : f = 0 then Sum.inr () else Sum.inl ⟨f, h⟩
      left_inv := fun x ↦ match x with
        | Sum.inl ⟨f, hf⟩ => by simp [hf]
        | Sum.inr () => by simp
      right_inv := fun f ↦ by by_cases h : f = 0 <;> simp [h] }
  have hcard := Nat.card_congr heqv0
  rw [Nat.card_sum, Nat.card_unique (α := Unit)] at hcard
  have hrr : Nat.card ↥(riemannRochSpace (k := Fq) D) =
      Nat.card Fq ^ Divisor.dim (k := Fq) D := by
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
      Module.card_eq_pow_finrank (K := Fq), Divisor.dim_def]
  omega

private theorem card_completeLinearSystem_rat (hF : TauCeti.IsFunctionField Fq F)
    (hex : IsIntegrallyClosedIn Fq F) (D : Divisor Fq F) :
    (Nat.card {E : Divisor Fq F // E ∈ (Place.orderSystem hF).completeLinearSystem D} : ℚ) =
      ((Nat.card Fq : ℚ) ^ Divisor.dim (k := Fq) D - 1) / ((Nat.card Fq : ℚ) - 1) := by
  have _ : Fintype Fq := Fintype.ofFinite Fq
  have hq1 : 1 < Nat.card Fq := by rw [Nat.card_eq_fintype_card]; exact Fintype.one_lt_card
  have hq1q : (Nat.card Fq : ℚ) - 1 ≠ 0 :=
    sub_ne_zero.mpr ((Nat.one_lt_cast (α := ℚ)).mpr hq1).ne'
  have h1 : 1 ≤ Nat.card Fq ^ Divisor.dim (k := Fq) D := Nat.one_le_pow _ _ (by omega)
  have hmulq := congrArg (Nat.cast (R := ℚ)) (card_completeLinearSystem_mul hF hex D)
  push_cast [Nat.cast_sub (by omega : 1 ≤ Nat.card Fq), Nat.cast_sub h1] at hmulq
  exact eq_div_of_mul_eq hq1q (by linarith)

private noncomputable def classDegFinset (hF : TauCeti.IsFunctionField Fq F) (n : ℤ) :
    Finset (Place.orderSystem hF).ClassGroup :=
  (Divisor.finite_preimage_degreeClass_singleton hF (Divisor.finite_ker_degreeClass hF) n).toFinset

private theorem mem_classDegFinset (hF : TauCeti.IsFunctionField Fq F) {n : ℤ}
    {c : (Place.orderSystem hF).ClassGroup} :
    c ∈ classDegFinset hF n ↔ Divisor.degreeClass hF c = n := by
  simp [classDegFinset]

private noncomputable def classRep (hF : TauCeti.IsFunctionField Fq F)
    (c : (Place.orderSystem hF).ClassGroup) : Divisor Fq F :=
  Classical.choose ((Place.orderSystem hF).divisorClass_surjective c)

omit [Finite Fq] in
private theorem classRep_spec (hF : TauCeti.IsFunctionField Fq F)
    (c : (Place.orderSystem hF).ClassGroup) :
    (Place.orderSystem hF).divisorClass (classRep hF c) = c :=
  Classical.choose_spec ((Place.orderSystem hF).divisorClass_surjective c)

private theorem card_classDegFinset_eq_classNumber (hF : TauCeti.IsFunctionField Fq F)
    {n : ℤ} (hn : (divDegGcd hF : ℤ) ∣ n) :
    (classDegFinset hF n).card = Divisor.classNumber hF := by
  have _ := Divisor.finite_ker_degreeClass hF
  obtain ⟨D₀, hD₀⟩ := exists_degree_eq_divDegGcd hF
  obtain ⟨k, rfl⟩ := hn
  set c₀ := (Place.orderSystem hF).divisorClass (k • D₀)
  have hc₀ : Divisor.degreeClass hF c₀ = (divDegGcd hF : ℤ) * k := by
    rw [Divisor.degreeClass_divisorClass, map_zsmul, smul_eq_mul, hD₀, mul_comm]
  have heqv : ↥(classDegFinset hF ((divDegGcd hF : ℤ) * k)) ≃ (Divisor.degreeClass hF).ker :=
    { toFun := fun ⟨c, hc⟩ ↦ ⟨c - c₀, by
        rw [AddMonoidHom.mem_ker, map_sub, (mem_classDegFinset hF).mp hc, hc₀, sub_self]⟩
      invFun := fun ⟨c, hc⟩ ↦ ⟨c + c₀, (mem_classDegFinset hF).mpr (by
        rw [map_add, AddMonoidHom.mem_ker.mp hc, hc₀, zero_add])⟩
      left_inv := fun ⟨_, _⟩ ↦ by ext1; abel_nf
      right_inv := fun ⟨_, _⟩ ↦ by ext1; abel_nf }
  rw [← Fintype.card_coe (classDegFinset hF ((divDegGcd hF : ℤ) * k)),
    ← Nat.card_eq_fintype_card, Nat.card_congr heqv, Divisor.classNumber_def]

private theorem effDivisorCount_eq_sum_classDegFinset (hF : TauCeti.IsFunctionField Fq F)
    (hex : IsIntegrallyClosedIn Fq F) (n : ℕ) :
    (effDivisorCount Fq F n : ℚ) =
      ∑ c ∈ classDegFinset hF n,
        ((Nat.card Fq : ℚ) ^ Divisor.dim (k := Fq) (classRep hF c) - 1) /
          ((Nat.card Fq : ℚ) - 1) := by
  classical
  have hfin : {D : Divisor Fq F | 0 ≤ D ∧ Divisor.degree D = (n : ℤ)}.Finite :=
    (Divisor.finite_setOf_nonneg_degree_le hF n).subset fun _ ⟨h0, hdeg⟩ ↦ ⟨h0, le_of_eq hdeg⟩
  let S : Finset (Divisor Fq F) := hfin.toFinset
  have hS : effDivisorCount Fq F n = S.card := by
    let e : {D : Divisor Fq F // 0 ≤ D ∧ Divisor.degree D = (n : ℤ)} ≃ S :=
      { toFun := fun ⟨D, hD⟩ ↦ ⟨D, hfin.mem_toFinset.mpr hD⟩
        invFun := fun ⟨D, hD⟩ ↦ ⟨D, hfin.mem_toFinset.mp hD⟩
        left_inv := fun ⟨_, _⟩ ↦ rfl, right_inv := fun ⟨_, _⟩ ↦ rfl }
    rw [effDivisorCount, Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_coe]
  have hpart : S.card = ∑ c ∈ classDegFinset hF n,
      (S.filter fun D ↦ (Place.orderSystem hF).divisorClass D = c).card := by
    rw [← Finset.card_biUnion]
    · congr 1; ext D
      simp only [Finset.mem_biUnion, Finset.mem_filter, mem_classDegFinset, S, hfin.mem_toFinset]
      exact ⟨fun hD ↦ ⟨_, by rw [Divisor.degreeClass_divisorClass, hD.2], hD, rfl⟩,
        fun ⟨_, _, hD, _⟩ ↦ hD⟩
    · intro c₁ _ c₂ _ hne
      simp only [Function.onFun, Finset.disjoint_left]
      intro D h1 h2; exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
  rw [hS, hpart, Nat.cast_sum]
  refine Finset.sum_congr rfl fun c hc ↦ ?_
  have hdeg_rep : Divisor.degree (classRep hF c) = (n : ℤ) := by
    rw [← Divisor.degreeClass_divisorClass hF, classRep_spec hF c, (mem_classDegFinset hF).mp hc]
  have heqv : ↥(S.filter fun D ↦ (Place.orderSystem hF).divisorClass D = c) ≃
      {E : Divisor Fq F // E ∈ (Place.orderSystem hF).completeLinearSystem (classRep hF c)} :=
    { toFun := fun ⟨D, hD⟩ ↦ ⟨D, (Place.orderSystem hF).mem_completeLinearSystem_iff_divisorClass.mpr
        ⟨(hfin.mem_toFinset.mp (Finset.mem_filter.mp hD).1).1,
          (classRep_spec hF c).trans (Finset.mem_filter.mp hD).2.symm⟩⟩
      invFun := fun ⟨E, hE⟩ ↦ ⟨E, Finset.mem_filter.mpr ⟨hfin.mem_toFinset.mpr
        ⟨(Place.orderSystem hF).nonneg_of_mem_completeLinearSystem hE, by
          have hcl := ((Place.orderSystem hF).mem_completeLinearSystem_iff_divisorClass.mp hE).2
          rw [← Divisor.degreeClass_divisorClass hF, ← hcl, Divisor.degreeClass_divisorClass, hdeg_rep]⟩,
        ((Place.orderSystem hF).mem_completeLinearSystem_iff_divisorClass.mp hE).2.symm.trans
          (classRep_spec hF c)⟩⟩
      left_inv := fun ⟨_, _⟩ ↦ rfl, right_inv := fun ⟨_, _⟩ ↦ rfl }
  rw [← Fintype.card_coe, ← Nat.card_eq_fintype_card, Nat.card_congr heqv,
    card_completeLinearSystem_rat hF hex]

private theorem effDivisorCount_high_degree (hF : TauCeti.IsFunctionField Fq F)
    (hex : IsIntegrallyClosedIn Fq F) {n : ℕ} (hn_dvd : divDegGcd hF ∣ n)
    (hn_hi : 2 * (TauCeti.genus Fq F : ℤ) - 1 ≤ (n : ℤ)) :
    (effDivisorCount Fq F n : ℚ) =
      (Divisor.classNumber hF : ℚ) / ((Nat.card Fq : ℚ) - 1) *
        ((Nat.card Fq : ℚ) ^ (1 - (TauCeti.genus Fq F : ℤ)) *
          ((Nat.card Fq : ℚ) ^ n) - 1) := by
  have _ : Fintype Fq := Fintype.ofFinite Fq
  have hq0 : (Nat.card Fq : ℚ) ≠ 0 := by
    have : 1 < Nat.card Fq := by rw [Nat.card_eq_fintype_card]; exact Fintype.one_lt_card
    exact_mod_cast Nat.ne_of_gt (lt_trans zero_lt_one this)
  rw [effDivisorCount_eq_sum_classDegFinset hF hex n]
  have hsum_eq : ∀ c ∈ classDegFinset hF n,
      ((Nat.card Fq : ℚ) ^ Divisor.dim (k := Fq) (classRep hF c) - 1) /
          ((Nat.card Fq : ℚ) - 1) =
        ((Nat.card Fq : ℚ) ^ (1 - (TauCeti.genus Fq F : ℤ)) * ((Nat.card Fq : ℚ) ^ n) - 1) /
          ((Nat.card Fq : ℚ) - 1) := by
    intro c hc
    have hdeg : Divisor.degree (classRep hF c) = (n : ℤ) := by
      rw [← Divisor.degreeClass_divisorClass hF, classRep_spec hF c, (mem_classDegFinset hF).mp hc]
    have hdim := Divisor.dim_eq_degree_add_one_sub_genus_of_two_mul_genus_sub_one_le_degree hF hex
      (D := classRep hF c) (by omega)
    have hdim_nat : ((Divisor.dim (k := Fq) (classRep hF c) : ℕ) : ℤ) =
        (1 - (TauCeti.genus Fq F : ℤ)) + (n : ℤ) := by
      omega
    have hpow : (Nat.card Fq : ℚ) ^ Divisor.dim (k := Fq) (classRep hF c) =
        (Nat.card Fq : ℚ) ^ (1 - (TauCeti.genus Fq F : ℤ)) * ((Nat.card Fq : ℚ) ^ n) := by
      rw [← zpow_natCast, hdim_nat, zpow_add₀ hq0, zpow_natCast]
    rw [hpow]
  rw [Finset.sum_congr rfl hsum_eq, Finset.sum_const, nsmul_eq_mul,
    card_classDegFinset_eq_classNumber hF (Int.natCast_dvd_natCast.mpr hn_dvd)]
  ring

/-- The reduced zeta series `Z_F^{red}(U) = ∑_{m ≥ 0} a_{m δ} U^m` over `ℚ`. -/
noncomputable def zetaSeriesRed (Fq F : Type*) [Field Fq] [Field F] [Algebra Fq F]
    (hF : TauCeti.IsFunctionField Fq F) : PowerSeries ℚ :=
  PowerSeries.mk fun m ↦ (effDivisorCount Fq F (m * divDegGcd hF) : ℚ)

omit [Finite Fq] in
private theorem constantCoeff_zetaSeriesRed (hF : TauCeti.IsFunctionField Fq F) :
    PowerSeries.constantCoeff (zetaSeriesRed Fq F hF) = 1 := by
  simp [zetaSeriesRed, effDivisorCount_zero hF]

omit [Finite Fq] in
private theorem expand_zetaSeriesRed_eq_zetaSeries (hF : TauCeti.IsFunctionField Fq F) :
    PowerSeries.expand (divDegGcd hF) (divDegGcd_pos hF).ne' (zetaSeriesRed Fq F hF) =
      zetaSeries Fq F := by
  ext n
  rw [PowerSeries.coeff_expand, zetaSeries, PowerSeries.coeff_mk]
  split_ifs with hdvd
  · obtain ⟨m, hm⟩ := hdvd
    rw [hm, Nat.mul_div_cancel_left _ (divDegGcd_pos hF), zetaSeriesRed, PowerSeries.coeff_mk,
      mul_comm]
  · rw [effDivisorCount_eq_zero_of_not_dvd hF hdvd, Nat.cast_zero]

/-- Cutoff index above `2g - 2` in multiples of `δ = divDegGcd hF`. -/
noncomputable def zetaRedCutoff (hF : TauCeti.IsFunctionField Fq F) : ℕ :=
  if TauCeti.genus Fq F = 0 then 0 else (2 * TauCeti.genus Fq F - 2) / divDegGcd hF + 1

omit [Finite Fq] in
private theorem zetaRedCutoff_spec (hF : TauCeti.IsFunctionField Fq F)
    (hex : IsIntegrallyClosedIn Fq F) :
    (∀ m, zetaRedCutoff hF ≤ m →
      2 * (TauCeti.genus Fq F : ℤ) - 1 ≤ ((m * divDegGcd hF : ℕ) : ℤ)) ∧
    (0 < TauCeti.genus Fq F →
      ((zetaRedCutoff hF - 1) * divDegGcd hF : ℤ) = 2 * (TauCeti.genus Fq F : ℤ) - 2) := by
  by_cases hg0 : TauCeti.genus Fq F = 0
  · refine ⟨fun m _ ↦ ?_, fun h ↦ absurd hg0 (Nat.ne_of_gt h)⟩
    rw [hg0]
    omega
  · obtain ⟨W, hW⟩ := exists_isRiemannRochDivisor hF hex
    have hdegW : Divisor.degree W = 2 * (TauCeti.genus Fq F : ℤ) - 2 := hW.degree_eq hF hex
    have hdvd : (divDegGcd hF : ℤ) ∣ 2 * (TauCeti.genus Fq F : ℤ) - 2 :=
      hdegW ▸ divDegGcd_dvd_degree hF W
    have hdvd_nat : divDegGcd hF ∣ (2 * TauCeti.genus Fq F - 2) :=
      Int.natCast_dvd_natCast.mp (by
        simpa [Nat.cast_sub (by omega : 2 ≤ 2 * TauCeti.genus Fq F)] using hdvd)
    have hk0 : ((2 * TauCeti.genus Fq F - 2) / divDegGcd hF) * divDegGcd hF =
        2 * TauCeti.genus Fq F - 2 := Nat.div_mul_cancel hdvd_nat
    have hcut : zetaRedCutoff hF = (2 * TauCeti.genus Fq F - 2) / divDegGcd hF + 1 := by
      simp [zetaRedCutoff, hg0]
    refine ⟨fun m hm ↦ ?_, fun _ ↦ ?_⟩
    · rw [hcut] at hm
      have hm1 : (2 * TauCeti.genus Fq F - 2) / divDegGcd hF + 1 ≤ m := hm
      have hmul : (2 * TauCeti.genus Fq F - 2) + divDegGcd hF ≤ m * divDegGcd hF := by
        calc (2 * TauCeti.genus Fq F - 2) + divDegGcd hF
            = ((2 * TauCeti.genus Fq F - 2) / divDegGcd hF + 1) * divDegGcd hF := by
              rw [add_mul, one_mul, hk0]
          _ ≤ m * divDegGcd hF := Nat.mul_le_mul_right _ hm1
      have hδ1 := one_le_divDegGcd hF
      omega
    · rw [hcut, show (((2 * TauCeti.genus Fq F - 2) / divDegGcd hF + 1 : ℕ) : ℤ) - 1 =
          (((2 * TauCeti.genus Fq F - 2) / divDegGcd hF : ℕ) : ℤ) by push_cast; ring,
        ← Nat.cast_mul, hk0]
      omega

/-- Reduced zeta power series `∑_{k ≥ 0} effDivisorCount Fq F (k * δ) · U^k ∈ ℤ⟦U⟧`. -/
noncomputable def zetaSeriesRedInt (Fq F : Type*) [Field Fq] [Field F]
    [Algebra Fq F] (hF : TauCeti.IsFunctionField Fq F) : PowerSeries ℤ :=
  PowerSeries.mk fun k ↦ (effDivisorCount Fq F (k * divDegGcd hF) : ℤ)

/-- The reduced `L`-polynomial `Q(U) = (1 - U) * (1 - q^δ U) * Z_F^{red}(U)` in `ℤ[X]`. -/
noncomputable def zetaLPolyRed (Fq F : Type*) [Field Fq] [Field F] [Algebra Fq F]
    (hF : TauCeti.IsFunctionField Fq F) : Polynomial ℤ :=
  ∑ m ∈ Finset.range (zetaRedCutoff hF + 2),
    Polynomial.monomial m
      (PowerSeries.coeff m
        ((1 - PowerSeries.X) *
          (1 - PowerSeries.C ((Nat.card Fq : ℤ) ^ divDegGcd hF) * PowerSeries.X) *
            zetaSeriesRedInt Fq F hF))

private theorem zetaLPolyRed_coe_int (hF : TauCeti.IsFunctionField Fq F)
    (hex : IsIntegrallyClosedIn Fq F) :
    ((zetaLPolyRed Fq F hF : Polynomial ℤ) : PowerSeries ℤ) =
      (1 - PowerSeries.X) *
        (1 - PowerSeries.C ((Nat.card Fq : ℤ) ^ divDegGcd hF) * PowerSeries.X) *
          zetaSeriesRedInt Fq F hF := by
  set q := Nat.card Fq
  set δ := divDegGcd hF
  set G : PowerSeries ℤ :=
    (1 - PowerSeries.X) * (1 - PowerSeries.C ((q : ℤ) ^ δ) * PowerSeries.X) *
      zetaSeriesRedInt Fq F hF
  have hvanish : ∀ m ≥ zetaRedCutoff hF + 2, PowerSeries.coeff m G = 0 := by
    intro m hm
    apply Int.cast_injective (α := ℚ)
    have hcoeff_m : ((PowerSeries.coeff m G : ℤ) : ℚ) =
        (effDivisorCount Fq F (m * δ) : ℚ) -
          (1 + (q : ℚ) ^ δ) * (effDivisorCount Fq F ((m - 1) * δ) : ℚ) +
          (q : ℚ) ^ δ * (effDivisorCount Fq F ((m - 2) * δ) : ℚ) := by
      have hG : G = zetaSeriesRedInt Fq F hF -
          PowerSeries.C (1 + (q : ℤ) ^ δ) * (PowerSeries.X * zetaSeriesRedInt Fq F hF) +
          PowerSeries.C ((q : ℤ) ^ δ) * (PowerSeries.X ^ 2 * zetaSeriesRedInt Fq F hF) := by
        dsimp only [G]; rw [one_sub_X_mul_one_sub_C_mul_X]; ring
      rw [hG, map_add, map_sub, PowerSeries.coeff_C_mul, PowerSeries.coeff_C_mul]
      obtain ⟨m', rfl⟩ := Nat.exists_eq_add_of_le' (by omega : 2 ≤ m)
      simp only [zetaSeriesRedInt, Nat.add_sub_cancel, PowerSeries.coeff_mk,
        show m' + 2 = (m' + 1) + 1 by omega, pow_two, mul_assoc, PowerSeries.coeff_succ_X_mul]
      push_cast; ring
    rw [hcoeff_m, Int.cast_zero]
    have hspec := (zetaRedCutoff_spec hF hex).1
    rw [effDivisorCount_high_degree hF hex (dvd_mul_left δ m) (hspec m (by omega)),
      effDivisorCount_high_degree hF hex (dvd_mul_left δ (m - 1)) (hspec (m - 1) (by omega)),
      effDivisorCount_high_degree hF hex (dvd_mul_left δ (m - 2)) (hspec (m - 2) (by omega)),
      show (q : ℚ) ^ (m * δ) = (q : ℚ) ^ ((m - 2) * δ) * ((q : ℚ) ^ δ) ^ 2 by
        rw [← pow_mul, ← pow_add, show (m - 2) * δ + δ * 2 = m * δ by
          have : m = (m - 2) + 2 := by omega
          calc (m - 2) * δ + δ * 2 = ((m - 2) + 2) * δ := by ring
            _ = m * δ := by rw [← this]],
      show (q : ℚ) ^ ((m - 1) * δ) = (q : ℚ) ^ ((m - 2) * δ) * (q : ℚ) ^ δ by
        rw [← pow_add, show (m - 2) * δ + δ = (m - 1) * δ by
          have : m - 1 = (m - 2) + 1 := by omega
          calc (m - 2) * δ + δ = ((m - 2) + 1) * δ := by ring
            _ = (m - 1) * δ := by rw [← this]]]
    ring
  ext m
  rw [Polynomial.coeff_coe, zetaLPolyRed, Polynomial.finsetSum_coeff]
  by_cases hm : m < zetaRedCutoff hF + 2
  · rw [Finset.sum_eq_single m]
    · simp only [Polynomial.coeff_monomial, Finsupp.single_eq_same]; rfl
    · intro b _ hbm; simp [Ne.symm hbm]
    · exact fun hmem ↦ absurd (Finset.mem_range.mpr hm) hmem
  · rw [Finset.sum_eq_zero (fun b hb ↦ by simp [show b ≠ m by rw [Finset.mem_range] at hb; omega]),
      (hvanish m (by omega)).symm]

theorem zetaLPolyRed_rat_mul_zetaSeriesRed (hF : TauCeti.IsFunctionField Fq F)
    (hex : IsIntegrallyClosedIn Fq F) :
    (1 - PowerSeries.X) *
        (1 - PowerSeries.C ((Nat.card Fq : ℚ) ^ divDegGcd hF) * PowerSeries.X) *
          zetaSeriesRed Fq F hF =
      (((zetaLPolyRed Fq F hF).map (Int.castRingHom ℚ) : Polynomial ℚ) : PowerSeries ℚ) := by
  have h := congrArg (PowerSeries.map (Int.castRingHom ℚ)) (zetaLPolyRed_coe_int hF hex)
  ext n
  have hL : PowerSeries.map (Int.castRingHom ℚ) (((zetaLPolyRed Fq F hF : Polynomial ℤ) : PowerSeries ℤ)) =
      (((zetaLPolyRed Fq F hF).map (Int.castRingHom ℚ) : Polynomial ℚ) : PowerSeries ℚ) := by
    ext k; simp [Polynomial.coeff_coe]
  have hZ : PowerSeries.map (Int.castRingHom ℚ) (zetaSeriesRedInt Fq F hF) = zetaSeriesRed Fq F hF := by
    ext k; simp [zetaSeriesRedInt, zetaSeriesRed]
  have hR : PowerSeries.map (Int.castRingHom ℚ) ((1 - PowerSeries.X) *
        (1 - PowerSeries.C ((Nat.card Fq : ℤ) ^ divDegGcd hF) * PowerSeries.X) * zetaSeriesRedInt Fq F hF) =
      (1 - PowerSeries.X) * (1 - PowerSeries.C ((Nat.card Fq : ℚ) ^ divDegGcd hF) * PowerSeries.X) *
        zetaSeriesRed Fq F hF := by simp [map_mul, map_sub, map_one, hZ]
  rw [← hL, ← hR]; exact congrArg (PowerSeries.coeff n) h.symm

omit [Finite Fq] in
private theorem zetaLPolyRed_coeff_zero (hF : TauCeti.IsFunctionField Fq F) :
    (zetaLPolyRed Fq F hF).coeff 0 = 1 := by
  have h0 : PowerSeries.coeff 0
      ((1 - PowerSeries.X) *
        (1 - PowerSeries.C ((Nat.card Fq : ℤ) ^ divDegGcd hF) * PowerSeries.X) *
          zetaSeriesRedInt Fq F hF) = 1 := by
    rw [PowerSeries.coeff_zero_eq_constantCoeff, map_mul, map_mul, map_sub, map_sub, map_one,
      PowerSeries.constantCoeff_X, map_mul, PowerSeries.constantCoeff_X, mul_zero, sub_zero,
      one_mul, one_mul, ← PowerSeries.coeff_zero_eq_constantCoeff, zetaSeriesRedInt,
      PowerSeries.coeff_mk, zero_mul, effDivisorCount_zero hF, Nat.cast_one]
  rw [zetaLPolyRed, Polynomial.finsetSum_coeff, Finset.sum_eq_single 0]
  · simpa using h0
  · intro b _ hb; simp [hb.symm]
  · exact fun hmem ↦ absurd (Finset.mem_range.mpr (by omega)) hmem

omit [Finite Fq] in
private theorem zetaLPolyRed_natDegree_le (hF : TauCeti.IsFunctionField Fq F) :
    (zetaLPolyRed Fq F hF).natDegree ≤ zetaRedCutoff hF + 1 := by
  refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun n hn ↦ ?_
  rw [zetaLPolyRed, Polynomial.finsetSum_coeff]
  exact Finset.sum_eq_zero fun b hb ↦ by simp [show b ≠ n by rw [Finset.mem_range] at hb; omega]

private theorem zetaLPolyRed_genus_zero_coeff_one (hF : TauCeti.IsFunctionField Fq F)
    (hex : IsIntegrallyClosedIn Fq F) (hg : TauCeti.genus Fq F = 0) :
    ((zetaLPolyRed Fq F hF).map (Int.castRingHom ℚ)).coeff 1 =
      ((Nat.card Fq : ℚ) ^ divDegGcd hF - (Nat.card Fq : ℚ)) / ((Nat.card Fq : ℚ) - 1) := by
  have _ : Fintype Fq := Fintype.ofFinite Fq
  set q : ℚ := (Nat.card Fq : ℚ)
  set δ := divDegGcd hF
  have hq1 : 1 < Nat.card Fq := by rw [Nat.card_eq_fintype_card]; exact Fintype.one_lt_card
  have hq1q : q - 1 ≠ 0 := by have : (1 : ℚ) < q := Nat.one_lt_cast.mpr hq1; linarith
  have hclass1 : (Divisor.classNumber hF : ℚ) = 1 := by
    have h0 := effDivisorCount_high_degree hF hex (dvd_zero δ) (by rw [hg]; omega)
    rw [effDivisorCount_zero hF, Nat.cast_one, pow_zero, mul_one, hg, Nat.cast_zero, sub_zero,
      zpow_one, div_mul_cancel₀ _ hq1q] at h0
    exact h0.symm
  have ha1 : (effDivisorCount Fq F δ : ℚ) = (q ^ (δ + 1) - 1) / (q - 1) := by
    rw [effDivisorCount_high_degree hF hex (dvd_refl δ) (by rw [hg]; omega),
      hclass1, hg, Nat.cast_zero, sub_zero, zpow_one, pow_succ']; ring
  have hcoef := congrArg (PowerSeries.coeff 1) (zetaLPolyRed_rat_mul_zetaSeriesRed hF hex)
  rw [Polynomial.coeff_coe] at hcoef
  rw [← hcoef, one_sub_X_mul_one_sub_C_mul_X, add_mul, sub_mul, one_mul, mul_assoc, mul_assoc,
    map_add, map_sub, PowerSeries.coeff_C_mul, PowerSeries.coeff_C_mul,
    show PowerSeries.coeff 1 (PowerSeries.X ^ 2 * zetaSeriesRed Fq F hF) = 0 by
      rw [PowerSeries.coeff_X_pow_mul']; simp,
    mul_zero, add_zero, PowerSeries.coeff_succ_X_mul]
  simp only [zetaSeriesRed, PowerSeries.coeff_mk, zero_mul, one_mul, effDivisorCount_zero hF,
    Nat.cast_one]
  rw [show divDegGcd hF = δ from rfl, ha1]; field_simp [hq1q]; ring

private theorem zetaLPolyRed_genus_zero_eval_inv_ne_zero (hF : TauCeti.IsFunctionField Fq F)
    (hex : IsIntegrallyClosedIn Fq F) (hg : TauCeti.genus Fq F = 0) :
    ((zetaLPolyRed Fq F hF).map (Int.castRingHom ℚ)).eval
      (((Nat.card Fq : ℚ) ^ divDegGcd hF)⁻¹) ≠ 0 := by
  have _ : Fintype Fq := Fintype.ofFinite Fq
  set q := Nat.card Fq
  set δ := divDegGcd hF
  have hq1 : 1 < q := by dsimp only [q]; rw [Nat.card_eq_fintype_card]; exact Fintype.one_lt_card
  have hδ1 : 1 ≤ δ := one_le_divDegGcd hF
  have hqpos : (0 : ℚ) < q := Nat.cast_pos.mpr (lt_trans zero_lt_one hq1)
  set P : Polynomial ℚ := (zetaLPolyRed Fq F hF).map (Int.castRingHom ℚ)
  have hdeg : P.natDegree ≤ 1 :=
    Polynomial.natDegree_map_le.trans ((zetaLPolyRed_natDegree_le hF).trans (by simp [zetaRedCutoff, hg]))
  rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hdeg), Finset.sum_range_succ,
    Finset.sum_range_one, show P.coeff 0 = 1 by simp [P, Polynomial.coeff_map, zetaLPolyRed_coeff_zero hF],
    zetaLPolyRed_genus_zero_coeff_one hF hex hg, pow_zero, pow_one, mul_one]
  have hqδ : (q : ℚ) ≤ (q : ℚ) ^ δ := by
    calc (q : ℚ) = (q : ℚ) ^ 1 := (pow_one _).symm
      _ ≤ (q : ℚ) ^ δ := pow_le_pow_right₀ (by exact_mod_cast hq1.le) hδ1
  have hqgt : (1 : ℚ) < q := by exact_mod_cast hq1
  have hden_pos : 0 < (q : ℚ) - 1 := by linarith
  have hterm_nn : 0 ≤ ((q : ℚ) ^ δ - q) / ((q : ℚ) - 1) * ((q : ℚ) ^ δ)⁻¹ :=
    mul_nonneg (div_nonneg (sub_nonneg.mpr hqδ) hden_pos.le) (inv_pos.mpr (pow_pos hqpos δ)).le
  linarith

omit [Finite Fq] in
private theorem zetaRedCutoff_mul_divDegGcd (hF : TauCeti.IsFunctionField Fq F)
    (hex : IsIntegrallyClosedIn Fq F) (hg : 0 < TauCeti.genus Fq F) :
    (zetaRedCutoff hF + 1) * divDegGcd hF = 2 * (TauCeti.genus Fq F - 1 + divDegGcd hF) := by
  have hk0 := (zetaRedCutoff_spec hF hex).2 hg
  have h1 : 1 ≤ zetaRedCutoff hF := by
    simp [zetaRedCutoff, hg.ne']
  have hsub : ((zetaRedCutoff hF - 1) * divDegGcd hF : ℕ) = 2 * TauCeti.genus Fq F - 2 :=
    Int.natCast_inj.mp (by rw [Nat.cast_mul, Nat.cast_sub h1, Nat.cast_one, hk0]; omega)
  calc (zetaRedCutoff hF + 1) * divDegGcd hF
      = ((zetaRedCutoff hF - 1 + 1) + 1) * divDegGcd hF := by rw [Nat.sub_add_cancel h1]
    _ = (zetaRedCutoff hF - 1) * divDegGcd hF + 2 * divDegGcd hF := by ring
    _ = (2 * TauCeti.genus Fq F - 2) + 2 * divDegGcd hF := by rw [hsub]
    _ = 2 * (TauCeti.genus Fq F - 1 + divDegGcd hF) := by omega

private theorem zetaLPolyRed_genus_pos_eval_spec (hF : TauCeti.IsFunctionField Fq F)
    (hex : IsIntegrallyClosedIn Fq F) (hg : 0 < TauCeti.genus Fq F) :
    let P : Polynomial ℚ := (zetaLPolyRed Fq F hF).map (Int.castRingHom ℚ)
    let N : ℕ := zetaRedCutoff hF + 1
    let g := TauCeti.genus Fq F
    let q := (Nat.card Fq : ℚ)
    let δ := divDegGcd hF
    P.natDegree ≤ N ∧
    (∀ i ≤ N, q ^ (g - 1 + δ) * P.coeff i = q ^ (i * δ) * P.coeff (N - i)) ∧
    P.eval 1 = (Divisor.classNumber hF : ℚ) * (q ^ δ - 1) / (q - 1) := by
  have _ : Fintype Fq := Fintype.ofFinite Fq
  set qN := Nat.card Fq
  set q : ℚ := (qN : ℚ)
  set δ := divDegGcd hF
  set g := TauCeti.genus Fq F
  set M := zetaRedCutoff hF
  have hq1 : 1 < qN := by
    dsimp only [qN]
    rw [Nat.card_eq_fintype_card]
    exact Fintype.one_lt_card
  have hqgt1 : (1 : ℚ) < q := Nat.one_lt_cast.mpr hq1
  have hqpos : 0 < q := lt_trans zero_lt_one hqgt1
  have hq0 : q ≠ 0 := hqpos.ne'
  have hMpos : 1 ≤ M := by
    simp only [M, zetaRedCutoff, show TauCeti.genus Fq F ≠ 0 from Nat.ne_of_gt hg, ↓reduceIte]
    exact Nat.le_add_left 1 _
  set k₀ := M - 1
  have hk₀_succ : k₀ + 1 = M := Nat.sub_add_cancel hMpos
  have hk₀δ : ((k₀ * δ : ℕ) : ℤ) = 2 * (g : ℤ) - 2 := by
    have hspec2 := (zetaRedCutoff_spec hF hex).2 hg
    have h1 : (k₀ : ℤ) = (zetaRedCutoff hF : ℤ) - 1 := by
      dsimp [k₀, M]
      omega
    rw [Nat.cast_mul, h1]
    simpa [δ, g] using hspec2
  obtain ⟨W, hW⟩ := exists_isRiemannRochDivisor hF hex
  have hdegW : Divisor.degree W = 2 * (g : ℤ) - 2 := hW.degree_eq hF hex
  let a : ℕ → ℚ := fun m ↦ (effDivisorCount Fq F (m * δ) : ℚ)
  let B : ℕ → ℚ := fun m ↦
    (Divisor.classNumber hF : ℚ) / (q - 1) * (q ^ ((m : ℤ) * δ + 1 - g) - 1)
  let A : ℕ → ℚ := fun m ↦
    if m ≤ k₀ then q ^ ((m : ℤ) * δ + 1 - g) * a (k₀ - m) else 0
  have ha_split : ∀ m : ℕ, a m = A m + B m := by
    intro m
    by_cases hm : m ≤ k₀
    · simp only [A, hm, ↓reduceIte]
      have hdvd_m : (δ : ℤ) ∣ ((m * δ : ℕ) : ℤ) := by
        refine ⟨m, ?_⟩
        push_cast
        ring
      have ha_km : a (k₀ - m) =
          ∑ c ∈ classDegFinset hF ((m * δ : ℕ) : ℤ),
            (q ^ Divisor.dim (k := Fq) (W - classRep hF c) - 1) / (q - 1) := by
        dsimp only [a]
        rw [effDivisorCount_eq_sum_classDegFinset hF hex ((k₀ - m) * δ)]
        symm
        refine Finset.sum_bij'
          (i := fun c _ ↦ (Place.orderSystem hF).divisorClass W - c)
          (j := fun c' _ ↦ (Place.orderSystem hF).divisorClass W - c')
          ?_ ?_ ?_ ?_ ?_
        · intro c hc
          rw [mem_classDegFinset, map_sub, Divisor.degreeClass_divisorClass,
            (mem_classDegFinset hF).mp hc, hdegW, ← hk₀δ]
          have hsub : ((k₀ - m : ℕ) : ℤ) = (k₀ : ℤ) - m := Int.ofNat_sub hm
          push_cast [hsub]
          ring
        · intro c' hc'
          rw [mem_classDegFinset, map_sub, Divisor.degreeClass_divisorClass,
            (mem_classDegFinset hF).mp hc', hdegW, ← hk₀δ]
          have hsub : ((k₀ - m : ℕ) : ℤ) = (k₀ : ℤ) - m := Int.ofNat_sub hm
          push_cast [hsub]
          ring
        · intro c _
          exact sub_sub_cancel _ c
        · intro c' _
          exact sub_sub_cancel _ c'
        · intro c _
          have hcl : (Place.orderSystem hF).divisorClass (W - classRep hF c) =
              (Place.orderSystem hF).divisorClass
                (classRep hF ((Place.orderSystem hF).divisorClass W - c)) := by
            rw [map_sub, classRep_spec hF c, classRep_spec hF _]
          have hdim := Divisor.dim_eq_of_linearlyEquivalent hF
            ((Place.orderSystem hF).divisorClass_eq_iff.mp hcl)
          rw [hdim]
      rw [ha_km, Finset.mul_sum]
      dsimp only [a, B]
      rw [effDivisorCount_eq_sum_classDegFinset hF hex (m * δ)]
      have hB_sum :
          (Divisor.classNumber hF : ℚ) / (q - 1) * (q ^ ((m : ℤ) * δ + 1 - g) - 1) =
            ∑ _c ∈ classDegFinset hF ((m * δ : ℕ) : ℤ),
              (q ^ ((m : ℤ) * δ + 1 - g) - 1) / (q - 1) := by
        rw [Finset.sum_const, nsmul_eq_mul, card_classDegFinset_eq_classNumber hF hdvd_m]
        ring
      rw [hB_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun c hc ↦ ?_
      have hdeg_rep : Divisor.degree (classRep hF c) = ((m * δ : ℕ) : ℤ) := by
        rw [← Divisor.degreeClass_divisorClass hF, classRep_spec hF c,
          (mem_classDegFinset hF).mp hc]
      have hRR := Divisor.isRiemannRochDivisor_iff.mp hW (classRep hF c)
      rw [hdeg_rep] at hRR
      have hdim_exp : ((Divisor.dim (k := Fq) (classRep hF c) : ℕ) : ℤ) =
          ((m : ℤ) * δ + 1 - g) + (Divisor.dim (k := Fq) (W - classRep hF c) : ℤ) := by
        omega
      have hpow_rr : q ^ Divisor.dim (k := Fq) (classRep hF c) =
          q ^ ((m : ℤ) * δ + 1 - g) *
            q ^ Divisor.dim (k := Fq) (W - classRep hF c) := by
        rw [← zpow_natCast, hdim_exp, zpow_add₀ hq0, zpow_natCast]
      rw [hpow_rr]
      ring
    · simp only [A, hm, ↓reduceIte, zero_add]
      have hcut := (zetaRedCutoff_spec hF hex).1 m (by omega)
      have hhi := effDivisorCount_high_degree hF hex (dvd_mul_left δ m) hcut
      have hhi' : a m = (Divisor.classNumber hF : ℚ) / (q - 1) *
          (q ^ (1 - (g : ℤ)) * q ^ (m * δ) - 1) := hhi
      dsimp only [B]
      rw [hhi', ← zpow_natCast q (m * δ), ← zpow_add₀ hq0]
      congr 2
      have hexp : 1 - (g : ℤ) + ((m * δ : ℕ) : ℤ) = (m : ℤ) * δ + 1 - g := by
        push_cast
        ring
      rw [hexp]
  set P : Polynomial ℚ := (zetaLPolyRed Fq F hF).map (Int.castRingHom ℚ)
  set Z_A : Polynomial ℚ := ∑ m ∈ Finset.range M, Polynomial.monomial m (A m)
  set Z_fin : Polynomial ℚ := ∑ m ∈ Finset.range M, Polynomial.monomial m (a m)
  set P_A : Polynomial ℚ :=
    (1 - Polynomial.X) * (1 - Polynomial.C (q ^ δ) * Polynomial.X) * Z_A
  set P_B : Polynomial ℚ :=
    Polynomial.C ((Divisor.classNumber hF : ℚ) / (q - 1)) *
      (Polynomial.C (q ^ (1 - (g : ℤ))) * (1 - Polynomial.X) -
        (1 - Polynomial.C (q ^ δ) * Polynomial.X))
  have hP_eq : P = P_A + P_B := by
    apply Polynomial.coe_injective (R := ℚ)
    rw [← zetaLPolyRed_rat_mul_zetaSeriesRed hF hex]
    have hZ_split : zetaSeriesRed Fq F hF = (Z_A : PowerSeries ℚ) + PowerSeries.mk B := by
      ext m
      rw [zetaSeriesRed, map_add, PowerSeries.coeff_mk, PowerSeries.coeff_mk, Polynomial.coeff_coe,
        Polynomial.finsetSum_coeff]
      have hZA_m : (∑ j ∈ Finset.range M, (Polynomial.monomial j (A j)).coeff m) = A m := by
        by_cases hm : m < M
        · rw [Finset.sum_eq_single m]
          · simp
          · intro b _ hbm
            simp [Polynomial.coeff_monomial, Ne.symm hbm]
          · intro hmem
            exact absurd (Finset.mem_range.mpr hm) hmem
        · rw [Finset.sum_eq_zero]
          · symm
            simp [A, show ¬ m ≤ k₀ by omega]
          · intro b hb
            have hne : b ≠ m := by
              rw [Finset.mem_range] at hb
              omega
            simp [Polynomial.coeff_monomial, hne]
      rw [hZA_m]
      exact ha_split m
    have hPB_ps :
        (1 - PowerSeries.X) * (1 - PowerSeries.C (q ^ δ) * PowerSeries.X) * PowerSeries.mk B =
          (P_B : PowerSeries ℚ) := by
      have hB_ps : PowerSeries.mk B =
          PowerSeries.C ((Divisor.classNumber hF : ℚ) / (q - 1)) *
            (PowerSeries.C (q ^ (1 - (g : ℤ))) * PowerSeries.mk (fun m ↦ (q ^ δ) ^ m) -
              PowerSeries.mk (fun _ ↦ (1 : ℚ))) := by
        ext m
        simp only [B, PowerSeries.coeff_mk, map_sub, PowerSeries.coeff_C_mul]
        rw [← pow_mul, ← zpow_natCast q (δ * m), ← zpow_add₀ hq0]
        have hexp : 1 - (g : ℤ) + ((δ * m : ℕ) : ℤ) = (m : ℤ) * δ + 1 - g := by
          push_cast
          ring
        rw [hexp]
      rw [hB_ps]
      have hgeo1 : (1 - PowerSeries.C (q ^ δ) * PowerSeries.X) *
          PowerSeries.mk (fun m ↦ (q ^ δ) ^ m) = 1 := by
        rw [mul_comm]
        exact powerSeries_mk_pow_mul_one_sub_C_mul_X_eq_one (q ^ δ)
      have hgeo2 : (1 - PowerSeries.X) * PowerSeries.mk (fun _ ↦ (1 : ℚ)) = 1 := by
        have h := powerSeries_mk_pow_mul_one_sub_C_mul_X_eq_one (1 : ℚ)
        simpa [one_pow, mul_comm] using h
      calc (1 - PowerSeries.X) * (1 - PowerSeries.C (q ^ δ) * PowerSeries.X) *
            (PowerSeries.C ((Divisor.classNumber hF : ℚ) / (q - 1)) *
              (PowerSeries.C (q ^ (1 - (g : ℤ))) * PowerSeries.mk (fun m ↦ (q ^ δ) ^ m) -
                PowerSeries.mk (fun _ ↦ (1 : ℚ))))
          = PowerSeries.C ((Divisor.classNumber hF : ℚ) / (q - 1)) *
              (PowerSeries.C (q ^ (1 - (g : ℤ))) * (1 - PowerSeries.X) *
                ((1 - PowerSeries.C (q ^ δ) * PowerSeries.X) *
                  PowerSeries.mk (fun m ↦ (q ^ δ) ^ m)) -
                (1 - PowerSeries.C (q ^ δ) * PowerSeries.X) *
                  ((1 - PowerSeries.X) * PowerSeries.mk (fun _ ↦ (1 : ℚ)))) := by ring
        _ = PowerSeries.C ((Divisor.classNumber hF : ℚ) / (q - 1)) *
              (PowerSeries.C (q ^ (1 - (g : ℤ))) * (1 - PowerSeries.X) -
                (1 - PowerSeries.C (q ^ δ) * PowerSeries.X)) := by
            rw [hgeo1, hgeo2, mul_one, mul_one]
        _ = (P_B : PowerSeries ℚ) := by
            simp [P_B]
    have hPA_ps :
        (1 - PowerSeries.X) * (1 - PowerSeries.C (q ^ δ) * PowerSeries.X) *
            (Z_A : PowerSeries ℚ) =
          (P_A : PowerSeries ℚ) := by
      simp [P_A]
    rw [hZ_split, mul_add, hPA_ps, hPB_ps, Polynomial.coe_add]
  have hPdeg : P.natDegree ≤ M + 1 := by
    calc P.natDegree ≤ (zetaLPolyRed Fq F hF).natDegree := Polynomial.natDegree_map_le
      _ ≤ M + 1 := zetaLPolyRed_natDegree_le hF
  have hPeval1 : P.eval 1 = (Divisor.classNumber hF : ℚ) * (q ^ δ - 1) / (q - 1) := by
    rw [hP_eq, Polynomial.eval_add]
    simp [P_A, P_B]
    ring
  have hfe_eval : ∀ t : ℚ, t ≠ 0 →
      q ^ (g - 1 + δ) * t ^ (M + 1) * P.eval ((q ^ δ * t)⁻¹) = P.eval t := by
    intro t ht0
    have hZA_eval :
        Z_A.eval ((q ^ δ * t)⁻¹) =
          q ^ (1 - (g : ℤ)) * (t ^ k₀)⁻¹ * Z_fin.eval t := by
      simp only [Z_A, Z_fin, Polynomial.eval_finsetSum, Polynomial.eval_monomial]
      rw [← Finset.sum_range_reflect (fun m ↦ a m * t ^ m) M, Finset.mul_sum, ← hk₀_succ]
      refine Finset.sum_congr rfl fun m hm ↦ ?_
      have hmle : m ≤ k₀ := by
        rw [Finset.mem_range] at hm
        omega
      rw [show A m = q ^ ((m : ℤ) * δ + 1 - g) * a (k₀ - m) by simp [A, hmle],
        show k₀ + 1 - 1 - m = k₀ - m by omega]
      have hz_inv : ((q ^ δ * t)⁻¹) ^ m = q ^ (-(m : ℤ) * δ) * (t ^ m)⁻¹ := by
        rw [inv_pow, mul_pow, mul_inv, ← pow_mul, ← zpow_natCast q (δ * m), ← zpow_neg]
        have : -((δ * m : ℕ) : ℤ) = -(m : ℤ) * δ := by
          push_cast
          ring
        rw [this]
      have ht_pow : (t ^ k₀)⁻¹ * t ^ (k₀ - m) = (t ^ m)⁻¹ := by
        rw [← zpow_natCast t k₀, ← zpow_natCast t (k₀ - m), ← zpow_neg,
          ← zpow_add₀ ht0, ← zpow_natCast t m, ← zpow_neg]
        congr 1
        have hsub : ((k₀ - m : ℕ) : ℤ) = (k₀ : ℤ) - m := Int.ofNat_sub hmle
        omega
      calc q ^ ((m : ℤ) * δ + 1 - g) * a (k₀ - m) * ((q ^ δ * t)⁻¹) ^ m
          = q ^ ((m : ℤ) * δ + 1 - g) * q ^ (-(m : ℤ) * δ) *
              (a (k₀ - m) * (t ^ m)⁻¹) := by
            rw [hz_inv]
            ring
        _ = q ^ (1 - (g : ℤ)) * (a (k₀ - m) * ((t ^ k₀)⁻¹ * t ^ (k₀ - m))) := by
            have hexp : (m : ℤ) * δ + 1 - g + -(m : ℤ) * δ = 1 - (g : ℤ) := by ring
            rw [← zpow_add₀ hq0, hexp, ht_pow]
        _ = q ^ (1 - (g : ℤ)) * (t ^ k₀)⁻¹ * (a (k₀ - m) * t ^ (k₀ - m)) := by ring
    have hZ_fin_split :
        (1 - t) * (1 - q ^ δ * t) * Z_fin.eval t =
          P_A.eval t + P_B.eval t -
            (Divisor.classNumber hF : ℚ) / (q - 1) *
              (q ^ (1 - (g : ℤ)) * (q ^ δ * t) ^ M * (1 - t) - t ^ M * (1 - q ^ δ * t)) := by
      have hZ_eq : Z_fin.eval t = Z_A.eval t + ∑ m ∈ Finset.range M, B m * t ^ m := by
        simp only [Z_fin, Z_A, Polynomial.eval_finsetSum, Polynomial.eval_monomial]
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun m _ ↦ ?_
        rw [ha_split m]
        ring
      have hB_geom :
          (1 - t) * (1 - q ^ δ * t) * (∑ m ∈ Finset.range M, B m * t ^ m) =
            P_B.eval t -
              (Divisor.classNumber hF : ℚ) / (q - 1) *
                (q ^ (1 - (g : ℤ)) * (q ^ δ * t) ^ M * (1 - t) - t ^ M * (1 - q ^ δ * t)) := by
        have hB_term : ∀ m : ℕ, B m * t ^ m =
            (Divisor.classNumber hF : ℚ) / (q - 1) *
              (q ^ (1 - (g : ℤ)) * (q ^ δ * t) ^ m - t ^ m) := by
          intro m
          have hqexp : q ^ ((m : ℤ) * δ + 1 - g) = q ^ (1 - (g : ℤ)) * (q ^ δ) ^ m := by
            rw [← pow_mul, ← zpow_natCast q (δ * m), ← zpow_add₀ hq0]
            congr 1
            push_cast
            ring
          dsimp only [B]
          rw [hqexp, mul_pow]
          ring
        simp_rw [hB_term]
        rw [← Finset.mul_sum, Finset.sum_sub_distrib, ← Finset.mul_sum]
        have hs1 :
            (1 - q ^ δ * t) * ∑ m ∈ Finset.range M, (q ^ δ * t) ^ m =
              1 - (q ^ δ * t) ^ M := by
          have hrew : (1 - q ^ δ * t) * ∑ m ∈ Finset.range M, (q ^ δ * t) ^ m =
              -((∑ m ∈ Finset.range M, (q ^ δ * t) ^ m) * (q ^ δ * t - 1)) := by
            ring
          rw [hrew, geom_sum_mul]
          ring
        have hs2 : (1 - t) * ∑ m ∈ Finset.range M, t ^ m = 1 - t ^ M := by
          rw [show (1 - t) * ∑ m ∈ Finset.range M, t ^ m =
              -((∑ m ∈ Finset.range M, t ^ m) * (t - 1)) by ring, geom_sum_mul]
          ring
        calc (1 - t) * (1 - q ^ δ * t) *
              ((Divisor.classNumber hF : ℚ) / (q - 1) *
                (q ^ (1 - (g : ℤ)) * ∑ m ∈ Finset.range M, (q ^ δ * t) ^ m -
                  ∑ m ∈ Finset.range M, t ^ m))
            = (Divisor.classNumber hF : ℚ) / (q - 1) *
                (q ^ (1 - (g : ℤ)) * (1 - t) *
                  ((1 - q ^ δ * t) * ∑ m ∈ Finset.range M, (q ^ δ * t) ^ m) -
                  (1 - q ^ δ * t) * ((1 - t) * ∑ m ∈ Finset.range M, t ^ m)) := by ring
          _ = (Divisor.classNumber hF : ℚ) / (q - 1) *
                (q ^ (1 - (g : ℤ)) * (1 - t) * (1 - (q ^ δ * t) ^ M) -
                  (1 - q ^ δ * t) * (1 - t ^ M)) := by rw [hs1, hs2]
          _ = P_B.eval t -
                (Divisor.classNumber hF : ℚ) / (q - 1) *
                  (q ^ (1 - (g : ℤ)) * (q ^ δ * t) ^ M * (1 - t) -
                    t ^ M * (1 - q ^ δ * t)) := by
              simp only [P_B, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_C,
                Polynomial.eval_one, Polynomial.eval_X]
              ring
      rw [hZ_eq, mul_add, hB_geom]
      simp only [P_A, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_one,
        Polynomial.eval_C, Polynomial.eval_X]
      ring
    have hPA_inv :
        q ^ (g - 1 + δ) * t ^ (M + 1) * P_A.eval ((q ^ δ * t)⁻¹) =
          (1 - t) * (1 - q ^ δ * t) * Z_fin.eval t := by
      simp only [P_A, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_one,
        Polynomial.eval_C, Polynomial.eval_X]
      rw [hZA_eval]
      have hfac :
          (1 - (q ^ δ * t)⁻¹) * (1 - q ^ δ * (q ^ δ * t)⁻¹) =
            (q ^ δ)⁻¹ * (t ^ 2)⁻¹ * (1 - t) * (1 - q ^ δ * t) := by
        field_simp [ht0, hq0]
        ring
      have hq_exp : q ^ (g - 1 + δ) * (q ^ δ)⁻¹ * q ^ (1 - (g : ℤ)) = 1 := by
        rw [← zpow_natCast q (g - 1 + δ), ← zpow_natCast q δ, ← zpow_neg,
          ← zpow_add₀ hq0, ← zpow_add₀ hq0]
        have : ((g - 1 + δ : ℕ) : ℤ) + -(δ : ℤ) + (1 - (g : ℤ)) = 0 := by
          have hg1 : 1 ≤ g := hg
          omega
        rw [this, zpow_zero]
      have ht_exp : t ^ (M + 1) * (t ^ 2)⁻¹ * (t ^ k₀)⁻¹ = 1 := by
        rw [← hk₀_succ, show (k₀ + 1) + 1 = k₀ + 2 by omega, pow_add]
        field_simp [ht0]
      calc q ^ (g - 1 + δ) * t ^ (M + 1) *
            ((1 - (q ^ δ * t)⁻¹) * (1 - q ^ δ * (q ^ δ * t)⁻¹) *
              (q ^ (1 - (g : ℤ)) * (t ^ k₀)⁻¹ * Z_fin.eval t))
          = q ^ (g - 1 + δ) * t ^ (M + 1) *
              (((q ^ δ)⁻¹ * (t ^ 2)⁻¹ * (1 - t) * (1 - q ^ δ * t)) *
                (q ^ (1 - (g : ℤ)) * (t ^ k₀)⁻¹ * Z_fin.eval t)) := by rw [hfac]
        _ = (q ^ (g - 1 + δ) * (q ^ δ)⁻¹ * q ^ (1 - (g : ℤ))) *
              (t ^ (M + 1) * (t ^ 2)⁻¹ * (t ^ k₀)⁻¹) *
              ((1 - t) * (1 - q ^ δ * t) * Z_fin.eval t) := by ring
        _ = (1 - t) * (1 - q ^ δ * t) * Z_fin.eval t := by rw [hq_exp, ht_exp, one_mul, one_mul]
    have hPB_inv :
        q ^ (g - 1 + δ) * t ^ (M + 1) * P_B.eval ((q ^ δ * t)⁻¹) =
          (Divisor.classNumber hF : ℚ) / (q - 1) *
            (q ^ (1 - (g : ℤ)) * (q ^ δ * t) ^ M * (1 - t) - t ^ M * (1 - q ^ δ * t)) := by
      simp only [P_B, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_C,
        Polynomial.eval_one, Polynomial.eval_X]
      have h1 : q ^ (g - 1 + δ) * q ^ (1 - (g : ℤ)) = q ^ δ := by
        rw [← zpow_natCast q (g - 1 + δ), ← zpow_add₀ hq0]
        have : ((g - 1 + δ : ℕ) : ℤ) + (1 - (g : ℤ)) = (δ : ℤ) := by
          have hg1 : 1 ≤ g := hg
          omega
        rw [this, zpow_natCast]
      have h2 : q ^ (1 - (g : ℤ)) * (q ^ δ) ^ M = q ^ (g - 1 + δ) := by
        rw [← hk₀_succ, pow_add, pow_one, ← mul_assoc, ← pow_mul,
          ← zpow_natCast q (δ * k₀), ← zpow_add₀ hq0,
          show (δ * k₀ : ℕ) = k₀ * δ from mul_comm _ _, hk₀δ,
          ← zpow_natCast q δ, ← zpow_add₀ hq0, ← zpow_natCast q (g - 1 + δ)]
        congr 1
        have hg1 : 1 ≤ g := hg
        omega
      have ht_step : t ^ (M + 1) * (1 - (q ^ δ * t)⁻¹) = t ^ M * (t - (q ^ δ)⁻¹) := by
        rw [pow_succ]
        field_simp [ht0, hq0]
      have ht_step2 : t ^ (M + 1) * (1 - q ^ δ * (q ^ δ * t)⁻¹) = t ^ M * (t - 1) := by
        rw [pow_succ]
        field_simp [ht0, hq0]
      calc q ^ (g - 1 + δ) * t ^ (M + 1) *
            ((Divisor.classNumber hF : ℚ) / (q - 1) *
              (q ^ (1 - (g : ℤ)) * (1 - (q ^ δ * t)⁻¹) - (1 - q ^ δ * (q ^ δ * t)⁻¹)))
          = (Divisor.classNumber hF : ℚ) / (q - 1) *
              (q ^ (g - 1 + δ) * q ^ (1 - (g : ℤ)) * (t ^ (M + 1) * (1 - (q ^ δ * t)⁻¹)) -
                q ^ (g - 1 + δ) * (t ^ (M + 1) * (1 - q ^ δ * (q ^ δ * t)⁻¹))) := by ring
        _ = (Divisor.classNumber hF : ℚ) / (q - 1) *
              (q ^ δ * (t ^ M * (t - (q ^ δ)⁻¹)) - q ^ (g - 1 + δ) * (t ^ M * (t - 1))) := by
            rw [h1, ht_step, ht_step2]
        _ = (Divisor.classNumber hF : ℚ) / (q - 1) *
              (q ^ (1 - (g : ℤ)) * (q ^ δ * t) ^ M * (1 - t) - t ^ M * (1 - q ^ δ * t)) := by
            rw [mul_pow, ← mul_assoc _ _ (t ^ M), h2]
            have hinv1 : q ^ δ * (t ^ M * (q ^ δ)⁻¹) = t ^ M := by field_simp [hq0]
            calc (Divisor.classNumber hF : ℚ) / (q - 1) *
                  (q ^ δ * (t ^ M * (t - (q ^ δ)⁻¹)) - q ^ (g - 1 + δ) * (t ^ M * (t - 1)))
                = (Divisor.classNumber hF : ℚ) / (q - 1) *
                    ((q ^ δ * t ^ M * t - q ^ δ * (t ^ M * (q ^ δ)⁻¹)) -
                      q ^ (g - 1 + δ) * (t ^ M * (t - 1))) := by ring
              _ = (Divisor.classNumber hF : ℚ) / (q - 1) *
                    (q ^ (g - 1 + δ) * t ^ M * (1 - t) - t ^ M * (1 - q ^ δ * t)) := by
                  rw [hinv1]
                  ring
    simp only [hP_eq, Polynomial.eval_add]
    rw [mul_add, hPA_inv, hPB_inv, hZ_fin_split]
    ring
  refine ⟨hPdeg, ?_, hPeval1⟩
  let R : Polynomial ℚ :=
    Polynomial.C (q ^ (g - 1 + δ)) * P -
      ∑ i ∈ Finset.range (M + 2), Polynomial.monomial i (q ^ (i * δ) * P.coeff (M + 1 - i))
  have hMδ : ((M + 1) * δ : ℕ) = 2 * (g - 1 + δ) := by
    have hg1 : 1 ≤ g := hg
    have hk0_eq : k₀ * δ = 2 * g - 2 := by
      have : ((k₀ * δ : ℕ) : ℤ) = ((2 * g - 2 : ℕ) : ℤ) := by
        rw [hk₀δ]
        omega
      exact Int.natCast_inj.mp this
    rw [← hk₀_succ, show k₀ + 1 + 1 = k₀ + 2 by omega, add_mul, hk0_eq]
    omega
  have hR_eval : ∀ n : ℕ, R.eval ((n + 1 : ℕ) : ℚ) = 0 := by
    intro n
    set t : ℚ := ((n + 1 : ℕ) : ℚ)
    have ht0 : t ≠ 0 := by positivity
    have hfe := hfe_eval t ht0
    have hsum_eval :
        (∑ i ∈ Finset.range (M + 2),
          Polynomial.monomial i (q ^ (i * δ) * P.coeff (M + 1 - i))).eval t =
          q ^ (2 * (g - 1 + δ)) * t ^ (M + 1) * P.eval ((q ^ δ * t)⁻¹) := by
      simp only [Polynomial.eval_finsetSum, Polynomial.eval_monomial]
      rw [← Finset.sum_range_reflect
          (fun i ↦ q ^ (i * δ) * P.coeff (M + 1 - i) * t ^ i) (M + 2),
        Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hPdeg), Finset.mul_sum]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hjle : j ≤ M + 1 := by
        rw [Finset.mem_range] at hj
        omega
      have hidx : M + 2 - 1 - j = M + 1 - j := by omega
      have hidx2 : M + 1 - (M + 1 - j) = j := by omega
      rw [hidx, hidx2, inv_pow, mul_pow, ← pow_mul]
      have hqt_pow : q ^ ((M + 1 - j) * δ) * t ^ (M + 1 - j) =
          q ^ (2 * (g - 1 + δ)) * t ^ (M + 1) * (q ^ (δ * j) * t ^ j)⁻¹ := by
        rw [← hMδ, mul_inv]
        have hqsub : q ^ ((M + 1 - j) * δ) = q ^ ((M + 1) * δ) * (q ^ (δ * j))⁻¹ := by
          have : (M + 1) * δ = (M + 1 - j) * δ + δ * j := by
            have := Nat.sub_add_cancel hjle
            calc (M + 1) * δ = ((M + 1 - j) + j) * δ := by rw [this]
              _ = (M + 1 - j) * δ + δ * j := by ring
          rw [this, pow_add, mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ hq0), mul_one]
        have htsub : t ^ (M + 1 - j) = t ^ (M + 1) * (t ^ j)⁻¹ := by
          have : t ^ (M + 1) = t ^ (M + 1 - j) * t ^ j := by
            rw [← pow_add, Nat.sub_add_cancel hjle]
          rw [this, mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ ht0), mul_one]
        rw [hqsub, htsub]
        ring
      calc q ^ ((M + 1 - j) * δ) * P.coeff j * t ^ (M + 1 - j)
          = P.coeff j * (q ^ ((M + 1 - j) * δ) * t ^ (M + 1 - j)) := by ring
        _ = P.coeff j * (q ^ (2 * (g - 1 + δ)) * t ^ (M + 1) * (q ^ (δ * j) * t ^ j)⁻¹) := by
            rw [hqt_pow]
        _ = q ^ (2 * (g - 1 + δ)) * t ^ (M + 1) * (P.coeff j * (q ^ (δ * j) * t ^ j)⁻¹) := by
            ring
    simp only [R, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C]
    rw [hsum_eval, show q ^ (2 * (g - 1 + δ)) * t ^ (M + 1) * P.eval ((q ^ δ * t)⁻¹) =
        q ^ (g - 1 + δ) * (q ^ (g - 1 + δ) * t ^ (M + 1) * P.eval ((q ^ δ * t)⁻¹)) by
      rw [← mul_assoc, ← mul_assoc, ← pow_add, two_mul], hfe, sub_self]
  have hR0 : R = 0 := by
    by_contra hRne
    let pts : Finset ℚ :=
      (Finset.range (R.natDegree + 1)).image fun n : ℕ ↦ ((n + 1 : ℕ) : ℚ)
    have hpts_card : pts.card = R.natDegree + 1 := by
      rw [Finset.card_image_of_injective _
          (fun a b h ↦ Nat.succ.inj (Nat.cast_injective (R := ℚ) h)),
        Finset.card_range]
    have hpts_roots : pts ⊆ R.roots.toFinset := by
      intro x hx
      rw [Finset.mem_image] at hx
      obtain ⟨n, _, rfl⟩ := hx
      rw [Multiset.mem_toFinset, Polynomial.mem_roots hRne, Polynomial.IsRoot]
      exact hR_eval n
    have hle := Finset.card_le_card hpts_roots
    have hroots_le : R.roots.toFinset.card ≤ R.natDegree :=
      le_trans (Multiset.toFinset_card_le _) (Polynomial.card_roots' R)
    omega
  intro i hi
  have hcoef := congrArg (fun p : Polynomial ℚ ↦ p.coeff i) hR0
  simp only [R, Polynomial.coeff_sub, Polynomial.coeff_C_mul, Polynomial.finsetSum_coeff,
    Polynomial.coeff_zero] at hcoef
  rw [Finset.sum_eq_single i] at hcoef
  · simp at hcoef
    exact sub_eq_zero.mp hcoef
  · intro b _ hbi
    simp [Polynomial.coeff_monomial, hbi]
  · intro hi_mem
    exact absurd (Finset.mem_range.mpr (by omega)) hi_mem

theorem zetaLPolyRed_eval_inv_ne_zero (hF : TauCeti.IsFunctionField Fq F)
    (hex : IsIntegrallyClosedIn Fq F) :
    ((zetaLPolyRed Fq F hF).map (Int.castRingHom ℚ)).eval
      (((Nat.card Fq : ℚ) ^ divDegGcd hF)⁻¹) ≠ 0 := by
  by_cases hg : TauCeti.genus Fq F = 0
  · exact zetaLPolyRed_genus_zero_eval_inv_ne_zero hF hex hg
  · have hgpos : 0 < TauCeti.genus Fq F := Nat.pos_of_ne_zero hg
    have hspec := zetaLPolyRed_genus_pos_eval_spec hF hex hgpos
    set P : Polynomial ℚ := (zetaLPolyRed Fq F hF).map (Int.castRingHom ℚ)
    set N : ℕ := zetaRedCutoff hF + 1
    set g := TauCeti.genus Fq F
    set q : ℚ := (Nat.card Fq : ℚ)
    set δ := divDegGcd hF
    have _ : Fintype Fq := Fintype.ofFinite Fq
    have hq1 : 1 < Nat.card Fq := by rw [Nat.card_eq_fintype_card]; exact Fintype.one_lt_card
    have hqpos : 0 < q := Nat.cast_pos.mpr (lt_trans zero_lt_one hq1)
    have hδ1 : 1 ≤ δ := one_le_divDegGcd hF
    have hqδ1 : 1 < q ^ δ := one_lt_pow₀ (Nat.one_lt_cast.mpr hq1) (by omega)
    have hclass : 0 < Divisor.classNumber hF := Divisor.classNumber_pos hF
    have hPeval1_ne : P.eval 1 ≠ 0 := by
      rw [hspec.2.2]
      apply div_ne_zero (mul_ne_zero (Nat.cast_ne_zero.mpr hclass.ne') (sub_ne_zero.mpr hqδ1.ne'))
      have : (1 : ℚ) < q := Nat.one_lt_cast.mpr hq1
      linarith
    have hMδ : (N * δ : ℕ) = 2 * (g - 1 + δ) := zetaRedCutoff_mul_divDegGcd hF hex hgpos
    have hrel : q ^ (g - 1 + δ) * P.eval 1 = q ^ (2 * (g - 1 + δ)) * P.eval ((q ^ δ)⁻¹) := by
      rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hspec.1), Finset.mul_sum,
        Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hspec.1), Finset.mul_sum,
        ← Finset.sum_range_reflect
          (fun i ↦ q ^ (2 * (g - 1 + δ)) * (P.coeff i * ((q ^ δ)⁻¹) ^ i)) (N + 1)]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hile : i ≤ N := by rw [Finset.mem_range] at hi; omega
      have hfe := hspec.2.1 i hile
      simp only [one_pow, mul_one, show N + 1 - 1 - i = N - i by omega, inv_pow, ← pow_mul]
      have hqexp : q ^ (2 * (g - 1 + δ)) * (q ^ (δ * (N - i)))⁻¹ = q ^ (i * δ) := by
        rw [← hMδ, show N * δ = δ * (N - i) + i * δ by
          have := Nat.sub_add_cancel hile
          calc N * δ = (i + (N - i)) * δ := by rw [add_comm, this]
            _ = δ * (N - i) + i * δ := by ring,
          pow_add, mul_comm (q ^ (δ * (N - i))), mul_assoc,
          mul_inv_cancel₀ (pow_ne_zero _ hqpos.ne'), mul_one]
      calc q ^ (g - 1 + δ) * P.coeff i
          = q ^ (i * δ) * P.coeff (N - i) := hfe
        _ = q ^ (2 * (g - 1 + δ)) * (P.coeff (N - i) * (q ^ (δ * (N - i)))⁻¹) := by
            rw [← hqexp]; ring
    intro hinv0
    rw [hinv0, mul_zero] at hrel
    exact hPeval1_ne (mul_eq_zero.mp hrel |>.resolve_left (pow_ne_zero _ hqpos.ne'))

end ZetaPrelims

/-! ## Section 2: F.K. Schmidt's Theorem (`exists_divisor_degree_eq_one`) -/

section FKSchmidt

private theorem logOf_pow {A : Type*} [CommRing A] [Algebra ℚ A]
    {f : PowerSeries A} (hf : PowerSeries.constantCoeff f = 1) (d : ℕ) :
    PowerSeries.logOf (f ^ d) = (d : ℚ) • PowerSeries.logOf f := by
  induction d with
  | zero => simp [PowerSeries.logOf_one]
  | succ d ih =>
    have hfd : PowerSeries.constantCoeff (f ^ d) = 1 := by simp [hf]
    rw [pow_succ, PowerSeries.logOf_mul hfd hf, ih, Nat.cast_succ, add_smul, one_smul]

private theorem splits_X_pow_sub_X_of_dvd {E : Type*} [Field E] [Finite E]
    (q m : ℕ) (hq : 1 < q) (hm : 1 ≤ m) (hcard : Nat.card E = q ^ m) :
    (Polynomial.X ^ q - Polynomial.X : E[X]).Splits := by
  let _ := Classical.decEq E; let _ := Fintype.ofFinite E
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := Eˣ)
  have hcardU : Nat.card Eˣ = q ^ m - 1 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_units, ← Nat.card_eq_fintype_card, hcard]
  have hordg : orderOf g = q ^ m - 1 := hcardU ▸ orderOf_eq_card_of_forall_mem_zpowers hg
  have hdvd : q - 1 ∣ q ^ m - 1 := by simpa [one_pow] using Nat.sub_dvd_pow_sub_pow q 1 m
  set d₀ := (q ^ m - 1) / (q - 1)
  have hd₀_mul : d₀ * (q - 1) = q ^ m - 1 := Nat.div_mul_cancel hdvd
  set ζ : Eˣ := g ^ d₀
  have hordζ : orderOf ζ = q - 1 := by
    have hd₀pos : 0 < d₀ :=
      Nat.div_pos (Nat.le_of_dvd (Nat.sub_pos_of_lt (one_lt_pow₀ hq (by omega))) hdvd) (by omega)
    rw [orderOf_pow, hordg, ← hd₀_mul, Nat.gcd_eq_right (dvd_mul_right d₀ (q - 1)),
      Nat.mul_div_cancel_left _ hd₀pos]
  let φ : Fin (q - 1) → E := fun j ↦ ((ζ ^ (j : ℕ) : Eˣ) : E)
  have hφ_inj : Function.Injective φ := fun a b hab ↦ Fin.ext <| pow_injOn_Iio_orderOf
    (by rw [hordζ]; exact a.2) (by rw [hordζ]; exact b.2) (Units.ext hab)
  let rootsAll : Finset E := insert 0 (Finset.univ.image φ)
  have h0not : (0 : E) ∉ Finset.univ.image φ := by
    simp only [Finset.mem_image, not_exists, not_and]; exact fun j _ h ↦ Units.ne_zero _ h
  have hcardAll : rootsAll.card = q := by
    rw [Finset.card_insert_of_notMem h0not, Finset.card_image_of_injective _ hφ_inj,
      Finset.card_fin, Nat.sub_add_cancel hq.le]
  set poly : E[X] := Polynomial.X ^ q - Polynomial.X
  have hsub_roots : ∀ x ∈ rootsAll, x ∈ poly.roots := by
    intro x hx
    rw [Polynomial.mem_roots (Polynomial.X_pow_sub_X_ne_zero hq), Polynomial.IsRoot,
      Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X]
    rcases Finset.mem_insert.mp hx with rfl | hx'
    · simp [show q ≠ 0 by omega]
    · obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hx'
      have hpowj : φ j ^ (q - 1) = 1 := by
        dsimp only [φ]
        rw [← Units.val_pow_eq_pow_val, ← pow_mul, mul_comm (j : ℕ), pow_mul,
          show (ζ ^ (q - 1) : Eˣ) = 1 by rw [← hordζ, pow_orderOf_eq_one], one_pow,
          Units.val_one]
      rw [← Nat.sub_add_cancel hq.le, pow_succ, hpowj, one_mul, sub_self]
  exact Polynomial.splits_iff_card_roots.mpr <| le_antisymm (Polynomial.card_roots' poly) <| by
    rw [Polynomial.natDegree_X_pow_sub_X hq, ← hcardAll]
    exact Multiset.card_le_card ((Multiset.le_iff_subset rootsAll.nodup).mpr hsub_roots)

private theorem split_completely_zeta_contradiction
    {Fq F k' F' : Type*} [Field Fq] [Finite Fq] [Field F] [Algebra Fq F]
    [Field k'] [Finite k'] [Algebra Fq k'] [Field F'] [Algebra F F'] [Algebra k' F']
    [Algebra Fq F'] [IsScalarTower Fq k' F'] [IsScalarTower Fq F F']
    [FiniteDimensional F F'] [IsGalois F F']
    (hF : TauCeti.IsFunctionField Fq F) (hex : IsIntegrallyClosedIn Fq F)
    (hF' : TauCeti.IsFunctionField k' F') (hex' : IsIntegrallyClosedIn k' F')
    (hδ_gt1 : 1 < divDegGcd hF)
    (hcard_k' : Nat.card k' = Nat.card Fq ^ divDegGcd hF)
    (hfinrank_F' : Module.finrank F F' = divDegGcd hF)
    (hsplit_all : ∀ P : Place Fq F, P.IsSplitCompletely (k' := Fq) (F' := F')) :
    False := by
  classical
  set δ := divDegGcd hF; set q := Nat.card Fq
  have hδ1 : 1 ≤ δ := one_le_divDegGcd hF
  let _ : Fintype Fq := Fintype.ofFinite Fq; let _ : Fintype k' := Fintype.ofFinite k'
  change Nat.card k' = q ^ δ at hcard_k'; change Module.finrank F F' = δ at hfinrank_F'
  have hq1 : 1 < q := by dsimp only [q]; rw [Nat.card_eq_fintype_card]; exact Fintype.one_lt_card
  have _ : Algebra.IsAlgebraic Fq k' := Algebra.IsAlgebraic.of_finite Fq k'
  have hdeg_rel : ∀ P' : Place k' F', δ * P'.degree = (P'.restrict Fq F).degree := fun P' ↦ by
    set Q : Place Fq F' := (TauCeti.Place.constantsEquiv Fq k' F').symm P'
    set P : Place Fq F := P'.restrict Fq F
    have hQP : Q.restrict Fq F = P := TauCeti.Place.integers_injective <| SetLike.ext fun x ↦ by
      dsimp only [P, Q]
      rw [TauCeti.Place.mem_integers_restrict_iff, TauCeti.Place.mem_integers_restrict_iff, TauCeti.Place.integers_constantsEquiv_symm]
    have hdegQ : Q.degree = P.degree := by
      rw [TauCeti.Place.degree_eq_degree_restrict_mul_relativeDegree Fq F Q, hQP,
        (hsplit_all P).relativeDegree_eq_one hQP, mul_one]
    have hcard_res_eq : Nat.card Q.ResidueField = Nat.card P'.ResidueField :=
      congrArg (fun S : ValuationSubring F' ↦ Nat.card (IsLocalRing.ResidueField S))
        (TauCeti.Place.integers_constantsEquiv_symm P')
    have _ : FiniteDimensional Fq Q.ResidueField := Q.finiteDimensional_residueField (hF.finite_extension (E := F'))
    have _ : FiniteDimensional k' P'.ResidueField := P'.finiteDimensional_residueField hF'
    have _ : Finite Q.ResidueField := Module.finite_of_finite Fq
    have _ : Finite P'.ResidueField := Module.finite_of_finite k'
    let _ : Fintype Q.ResidueField := Fintype.ofFinite _; let _ : Fintype P'.ResidueField := Fintype.ofFinite _
    have hcardQ : Nat.card Q.ResidueField = q ^ Q.degree := by
      rw [Nat.card_eq_fintype_card, Module.card_eq_pow_finrank (K := Fq),
        ← Nat.card_eq_fintype_card, ← TauCeti.Place.degree_eq_finrank]
    have hcardP' : Nat.card P'.ResidueField = (q ^ δ) ^ P'.degree := by
      rw [Nat.card_eq_fintype_card, Module.card_eq_pow_finrank (K := k'),
        ← Nat.card_eq_fintype_card, hcard_k', ← TauCeti.Place.degree_eq_finrank]
    rw [hcardQ, hcardP', ← pow_mul, hdegQ] at hcard_res_eq
    exact (Nat.pow_right_injective hq1 hcard_res_eq).symm
  have hfib_card : ∀ P : Place Fq F, {P' : Place k' F' | P'.restrict Fq F = P}.ncard = δ := fun P ↦ by
    have hsplit : P.IsSplitCompletely (k' := Fq) (F' := F') := hsplit_all P
    rw [TauCeti.Place.isSplitCompletely_def, hfinrank_F'] at hsplit
    rw [← hsplit]
    refine Set.ncard_congr (fun P' _ ↦ (TauCeti.Place.constantsEquiv Fq k' F').symm P')
      (fun P' hP' ↦ TauCeti.Place.integers_injective <| hP' ▸ SetLike.ext fun x ↦ by
        rw [TauCeti.Place.mem_integers_restrict_iff, TauCeti.Place.mem_integers_restrict_iff, TauCeti.Place.integers_constantsEquiv_symm])
      (fun _ _ _ _ hab ↦ (TauCeti.Place.constantsEquiv Fq k' F').symm.injective hab)
      (fun Q hQ ↦ ⟨TauCeti.Place.constantsEquiv Fq k' F' Q, TauCeti.Place.integers_injective <|
        hQ ▸ SetLike.ext fun x ↦ by
          rw [TauCeti.Place.mem_integers_restrict_iff, TauCeti.Place.mem_integers_restrict_iff, TauCeti.Place.integers_constantsEquiv],
        by simp⟩)
  have hδ'_eq_one : divDegGcd hF' = 1 := by
    rw [← exists_divisor_degree_eq_one_iff_divDegGcd_eq_one]
    obtain ⟨D, hD⟩ := exists_degree_eq_divDegGcd hF
    have hex_above : ∀ P : Place Fq F, ∃ P' : Place k' F', P'.restrict Fq F = P := fun P ↦
      have hne : {P' : Place k' F' | P'.restrict Fq F = P}.Nonempty :=
        Set.nonempty_of_ncard_ne_zero (by rw [hfib_card P]; omega)
      hne
    let lift : Place Fq F → Place k' F' := fun P ↦ Classical.choose (hex_above P)
    have hlift : ∀ P, (lift P).restrict Fq F = P := fun P ↦ Classical.choose_spec (hex_above P)
    refine ⟨∑ P ∈ D.support, D P • WeilDivisor.ofPoint (lift P), ?_⟩
    have hmulδ : (δ : ℤ) * Divisor.degree (∑ P ∈ D.support, D P • WeilDivisor.ofPoint (lift P)) = (δ : ℤ) := by
      rw [map_sum, Finset.mul_sum]
      calc ∑ P ∈ D.support, (δ : ℤ) * Divisor.degree (D P • WeilDivisor.ofPoint (lift P))
          = ∑ P ∈ D.support, D P * (P.degree : ℤ) := Finset.sum_congr rfl fun P _ ↦ by
              have hr := hdeg_rel (lift P); rw [hlift P] at hr
              rw [map_zsmul, smul_eq_mul, Divisor.degree_ofPoint, ← hr]; push_cast; ring
        _ = Divisor.degree D := (Divisor.degree_eq_sum_support D).symm
        _ = δ := hD
    exact mul_left_cancel₀ (by positivity : (δ : ℤ) ≠ 0) (hmulδ.trans (mul_one _).symm)
  have hzeta_rel : ∀ m : ℕ, 1 ≤ m → zetaPlaceSum k' F' m = zetaPlaceSum Fq F (δ * m) := fun m hm1 ↦ by
    have hδm1 : 1 ≤ δ * m := Nat.mul_pos hδ1 hm1
    rw [zetaPlaceSum_eq_sum_finPlacesDvd hF' hm1, zetaPlaceSum_eq_sum_finPlacesDvd hF hδm1]
    have hmaps : ∀ P' ∈ finPlacesDvd hF' hm1, P'.restrict Fq F ∈ finPlacesDvd hF hδm1 := fun P' hP' ↦ by
      rw [mem_finPlacesDvd hF' hm1] at hP'
      rw [mem_finPlacesDvd hF hδm1, ← hdeg_rel P']; exact Nat.mul_dvd_mul_left δ hP'
    rw [← Finset.sum_fiberwise_of_maps_to hmaps]
    refine Finset.sum_congr rfl fun P hP ↦ ?_
    rw [mem_finPlacesDvd hF hδm1] at hP
    have hfib_fin : {P' : Place k' F' | P'.restrict Fq F = P}.Finite :=
      (Place.finite_setOf_degree_le hF' m).subset fun P' hP' ↦
        Nat.le_of_mul_le_mul_left (by rw [hdeg_rel P']; exact Nat.le_of_dvd hδm1 (hP' ▸ hP)) hδ1
    have hfib_eq : Finset.filter (fun P' : Place k' F' ↦ P'.restrict Fq F = P) (finPlacesDvd hF' hm1) =
        hfib_fin.toFinset := by
      ext P'; simp only [Finset.mem_filter, mem_finPlacesDvd hF' hm1, Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
      exact ⟨fun h ↦ h.2, fun h ↦ ⟨Nat.dvd_of_mul_dvd_mul_left hδ1 (by rw [hdeg_rel P', h]; exact hP), h⟩⟩
    rw [hfib_eq]
    have hmul_sum : δ * ∑ P' ∈ hfib_fin.toFinset, P'.degree = δ * P.degree := by
      rw [Finset.mul_sum, Finset.sum_congr rfl fun P' hP' ↦ by rw [hdeg_rel P', hfib_fin.mem_toFinset.mp hP'],
        Finset.sum_const, smul_eq_mul, ← Set.ncard_eq_toFinset_card _ hfib_fin, hfib_card P]
    exact Nat.eq_of_mul_eq_mul_left hδ1 hmul_sum
  have hlog_eq :
      PowerSeries.logOf (zetaSeries k' F') = (δ : ℚ) • PowerSeries.logOf (zetaSeriesRed Fq F hF) := by
    have hlog_F' := logOf_zetaSeries hF'; have hlog_F := logOf_zetaSeries hF
    rw [← expand_zetaSeriesRed_eq_zetaSeries hF,
      logOf_expand δ (by omega) (constantCoeff_zetaSeriesRed hF)] at hlog_F
    ext m
    rw [PowerSeries.coeff_smul, smul_eq_mul, hlog_F', PowerSeries.coeff_mk]
    rcases eq_or_ne m 0 with rfl | hm0
    · simp [PowerSeries.coeff_zero_eq_constantCoeff, PowerSeries.constantCoeff_logOf (constantCoeff_zetaSeriesRed hF)]
    · have hcoeff_m : PowerSeries.coeff m (PowerSeries.logOf (zetaSeriesRed Fq F hF)) =
          PowerSeries.coeff (δ * m) (PowerSeries.expand δ (by omega) (PowerSeries.logOf (zetaSeriesRed Fq F hF))) :=
        (PowerSeries.coeff_expand_mul _ _ _ _).symm
      rw [hcoeff_m, hlog_F, PowerSeries.coeff_mk, hzeta_rel m (Nat.pos_of_ne_zero hm0)]
      simp only [smul_eq_mul, Nat.cast_mul]
      field_simp [Nat.cast_ne_zero.mpr hm0, Nat.cast_ne_zero.mpr (by omega : δ ≠ 0)]
  have hpow_series : zetaSeries k' F' = (zetaSeriesRed Fq F hF) ^ δ := by
    rw [← logOf_pow (constantCoeff_zetaSeriesRed hF) δ] at hlog_eq
    exact (PowerSeries.logOf_inj (constantCoeff_zetaSeries hF') (by simp [constantCoeff_zetaSeriesRed hF])).mp hlog_eq
  have hpoly_ps :
      (((1 - Polynomial.X) * (1 - Polynomial.C ((q : ℚ) ^ δ) * Polynomial.X)) ^ (δ - 1) *
        (zetaLPolyRed k' F' hF').map (Int.castRingHom ℚ) : Polynomial ℚ) =
        (((zetaLPolyRed Fq F hF).map (Int.castRingHom ℚ)) ^ δ : Polynomial ℚ) := by
    apply Polynomial.coe_injective (R := ℚ)
    have hL' := zetaLPolyRed_rat_mul_zetaSeriesRed hF' hex'
    have hZ' : zetaSeriesRed k' F' hF' = zetaSeries k' F' := by ext m; simp [zetaSeriesRed, zetaSeries, hδ'_eq_one]
    rw [hδ'_eq_one, pow_one, hcard_k', hZ', hpow_series] at hL'
    push_cast at hL'
    have hL_pow := congrArg (· ^ δ) (zetaLPolyRed_rat_mul_zetaSeriesRed hF hex)
    rw [mul_pow] at hL_pow
    calc ((((1 - Polynomial.X) * (1 - Polynomial.C ((q : ℚ) ^ δ) * Polynomial.X)) ^ (δ - 1) *
            (zetaLPolyRed k' F' hF').map (Int.castRingHom ℚ) : Polynomial ℚ) : PowerSeries ℚ)
        = ((1 - PowerSeries.X) * (1 - PowerSeries.C ((q : ℚ) ^ δ) * PowerSeries.X)) ^ (δ - 1) *
            ((1 - PowerSeries.X) * (1 - PowerSeries.C ((q : ℚ) ^ δ) * PowerSeries.X) * (zetaSeriesRed Fq F hF) ^ δ) := by
          simp only [Polynomial.coe_mul, Polynomial.coe_pow, Polynomial.coe_sub,
            Polynomial.coe_one, Polynomial.coe_C, Polynomial.coe_X, ← hL']
      _ = ((1 - PowerSeries.X) * (1 - PowerSeries.C ((q : ℚ) ^ δ) * PowerSeries.X)) ^ δ * (zetaSeriesRed Fq F hF) ^ δ := by
          rw [← mul_assoc, ← pow_succ, Nat.sub_add_cancel hδ1]
      _ = ((((zetaLPolyRed Fq F hF).map (Int.castRingHom ℚ)) ^ δ : Polynomial ℚ) : PowerSeries ℚ) := by
          simpa [q, δ] using hL_pow
  have heval_zero := congrArg (Polynomial.eval (((q : ℚ) ^ δ)⁻¹)) hpoly_ps
  have hq0 : (q : ℚ) ≠ 0 := by exact_mod_cast (lt_trans zero_lt_one hq1).ne'
  have hfac_zero : ((1 - Polynomial.X) * (1 - Polynomial.C ((q : ℚ) ^ δ) * Polynomial.X)).eval (((q : ℚ) ^ δ)⁻¹) = 0 := by
    simp [mul_inv_cancel₀ (pow_ne_zero δ hq0)]
  rw [Polynomial.eval_mul, Polynomial.eval_pow, hfac_zero, zero_pow (by omega : δ - 1 ≠ 0),
    zero_mul, Polynomial.eval_pow] at heval_zero
  exact zetaLPolyRed_eval_inv_ne_zero hF hex (eq_zero_of_pow_eq_zero heval_zero.symm)

private theorem isSplitCompletely_of_constant_roots
    {Fq F k' F' : Type*} [Field Fq] [Finite Fq] [Field F] [Algebra Fq F]
    [Field k'] [Finite k'] [Field F'] [Algebra F F'] [Algebra k' F']
    [Algebra Fq F'] [IsScalarTower Fq F F'] [FiniteDimensional F F'] [IsGalois F F']
    (hF : TauCeti.IsFunctionField Fq F)
    (hcard_k' : Nat.card k' = Nat.card Fq ^ divDegGcd hF)
    (hk'_pow : ∀ c : k', (algebraMap k' F' c) ^ (Nat.card Fq ^ divDegGcd hF) = algebraMap k' F' c)
    (hroot_F' : IntermediateField.adjoin F
      ((Polynomial.X ^ (Nat.card Fq ^ divDegGcd hF) - Polynomial.X : Polynomial F).rootSet F') = ⊤)
    (hmem_range_iff : ∀ r : F',
      r ^ (Nat.card Fq ^ divDegGcd hF) = r → ∃ c : k', algebraMap k' F' c = r) :
    ∀ P : Place Fq F, P.IsSplitCompletely (k' := Fq) (F' := F') := by
  classical
  set δ := divDegGcd hF; set q := Nat.card Fq
  have hδ1 : 1 ≤ δ := one_le_divDegGcd hF
  let _ : Fintype Fq := Fintype.ofFinite Fq; let _ : Fintype k' := Fintype.ofFinite k'
  change Nat.card k' = q ^ δ at hcard_k'
  have hq1 : 1 < q := by dsimp only [q]; rw [Nat.card_eq_fintype_card]; exact Fintype.one_lt_card
  have hqd_gt1 : 1 < q ^ δ := one_lt_pow₀ hq1 (by omega)
  set polyF : Polynomial F := Polynomial.X ^ (q ^ δ) - Polynomial.X
  intro P
  obtain ⟨Q₀, rfl⟩ := TauCeti.Place.restrict_surjective_of_finiteDimensional (k' := Fq) (F' := F')
    hF (hF.finite_extension (E := F')) P
  rw [TauCeti.Place.isSplitCompletely_iff_stabilizer_eq_bot, eq_bot_iff]
  intro σ hσ; rw [Subgroup.mem_bot]
  have hstab : σ ∈ Q₀.integers.decompositionSubgroup F := by rwa [← TauCeti.Place.stabilizer_eq_decompositionSubgroup]
  have hσ_fix_k' : ∀ c : k', σ (algebraMap k' F' c) = algebraMap k' F' c := fun c ↦ by
    set x : F' := algebraMap k' F' c
    have hx_pow : x ^ (q ^ δ) = x := hk'_pow c
    have hx_int : x ∈ Q₀.integers := by
      rw [TauCeti.Place.mem_integers_iff]; by_contra hgt; push Not at hgt
      have hpow_gt : Q₀.valuation x < (Q₀.valuation x) ^ (q ^ δ) := by simpa using pow_lt_pow_right₀ hgt hqd_gt1
      rw [← map_pow, hx_pow] at hpow_gt; exact lt_irrefl _ hpow_gt
    obtain ⟨m, hm_mul⟩ : δ ∣ (Q₀.restrict Fq F).degree := Int.natCast_dvd_natCast.mp <| by
      simpa using divDegGcd_dvd_degree hF (WeilDivisor.ofPoint (Q₀.restrict Fq F))
    have hm1 : 1 ≤ m := by have := Place.one_le_degree_of_isFunctionField (Q₀.restrict Fq F) hF; nlinarith
    have _ : FiniteDimensional Fq (Q₀.restrict Fq F).ResidueField := (Q₀.restrict Fq F).finiteDimensional_residueField hF
    have _ : Finite (Q₀.restrict Fq F).ResidueField := Module.finite_of_finite Fq
    have hcard_res : Nat.card (Q₀.restrict Fq F).ResidueField = (q ^ δ) ^ m := by
      let _ : Fintype (Q₀.restrict Fq F).ResidueField := Fintype.ofFinite _
      rw [Nat.card_eq_fintype_card, Module.card_eq_pow_finrank (K := Fq), ← Nat.card_eq_fintype_card,
        ← TauCeti.Place.degree_eq_finrank, hm_mul, pow_mul]
    obtain ⟨a_bar, ha_bar⟩ : IsLocalRing.residue Q₀.integers ⟨x, hx_int⟩ ∈
        Set.range (algebraMap (Q₀.restrict Fq F).ResidueField Q₀.ResidueField) := by
      rw [← RingHom.coe_range]
      exact (splits_X_pow_sub_X_of_dvd (q ^ δ) m hqd_gt1 hm1 hcard_res).mem_range_of_isRoot
        (Polynomial.X_pow_sub_X_ne_zero hqd_gt1) <| by
          simp only [Polynomial.IsRoot, Polynomial.eval_map, Polynomial.eval₂_sub, Polynomial.eval₂_pow, Polynomial.eval₂_X]
          rw [← map_pow, show (⟨x, hx_int⟩ : Q₀.integers) ^ (q ^ δ) = ⟨x, hx_int⟩ from Subtype.ext hx_pow, sub_self]
    obtain ⟨a, rfl⟩ := IsLocalRing.residue_surjective a_bar
    rw [IsLocalRing.ResidueField.algebraMap_residue] at ha_bar
    have hval_a : Q₀.valuation (x - algebraMap F F' (a : F)) < 1 := by
      simpa only [AddSubgroupClass.coe_sub, TauCeti.Place.coe_algebraMap_integers] using
        Q₀.mem_maximalIdeal_iff_valuation_lt_one.mp
          (by rw [← IsLocalRing.residue_eq_zero_iff, map_sub, ha_bar, sub_self] :
            (⟨x, hx_int⟩ - algebraMap (Q₀.restrict Fq F).integers Q₀.integers a : Q₀.integers) ∈
              IsLocalRing.maximalIdeal Q₀.integers)
    have hval_σa : Q₀.valuation (σ x - algebraMap F F' (a : F)) < 1 := by
      rw [← show σ (algebraMap F F' (a : F)) = algebraMap F F' (a : F) by simp, ← map_sub,
        TauCeti.Place.valuation_decompositionSubgroup_apply (k := Fq) F Q₀ ⟨σ, hstab⟩]
      exact hval_a
    have hval_diff : Q₀.valuation (σ x - x) < 1 := by
      rw [show σ x - x = (σ x - algebraMap F F' (a : F)) - (x - algebraMap F F' (a : F)) by ring]
      exact Q₀.valuation.map_sub_lt hval_σa hval_a
    obtain ⟨d, hd⟩ := hmem_range_iff (σ x) (by rw [← map_pow, hx_pow])
    by_contra hne
    have hdiff_eq : σ x - x = algebraMap k' F' (d - c) := by rw [← hd, map_sub]
    have hu_ne : d - c ≠ 0 := fun hu0 ↦ sub_ne_zero.mpr hne (by rw [hdiff_eq, hu0, map_zero])
    have hu_pow : (d - c) ^ (q ^ δ - 1) = 1 := by
      rw [← hcard_k', show Nat.card k' = Fintype.card k' from Nat.card_eq_fintype_card]
      exact _root_.FiniteField.pow_card_sub_one_eq_one _ hu_ne
    have hval1 : (Q₀.valuation (σ x - x)) ^ (q ^ δ - 1) = 1 := by
      rw [← map_pow, hdiff_eq, ← map_pow, hu_pow, map_one, map_one]
    exact (pow_lt_one₀ zero_le hval_diff (by omega)).ne hval1
  refine AlgEquiv.ext fun x ↦ ?_
  change σ x = x
  refine @IntermediateField.adjoin_induction F _ F' _ _ (polyF.rootSet F')
    (fun y _ ↦ σ y = y) ?_ (fun _ ↦ by simp) (fun _ _ _ _ ha hb ↦ by simp [ha, hb])
    (fun _ _ ha ↦ by simp [ha]) (fun _ _ _ _ ha hb ↦ by simp [ha, hb]) x
    (hroot_F' ▸ IntermediateField.mem_top)
  · intro r hr
    have hpr := (Polynomial.mem_rootSet.mp hr).2
    simp only [polyF, map_sub, map_pow, Polynomial.aeval_X, sub_eq_zero] at hpr
    obtain ⟨c, hc⟩ := hmem_range_iff r hpr
    exact hc ▸ hσ_fix_k' c

/-- **F.K. Schmidt's theorem**: every geometrically integral function field over a finite field
has a divisor of degree `1`. -/
theorem exists_divisor_degree_eq_one (Fq F : Type*) [Field Fq] [Finite Fq] [Field F]
    [Algebra Fq F] (hF : TauCeti.IsFunctionField Fq F) (hex : IsIntegrallyClosedIn Fq F) :
    ∃ D : TauCeti.Divisor Fq F, TauCeti.Divisor.degree D = 1 := by
  rw [exists_divisor_degree_eq_one_iff_divDegGcd_eq_one hF]
  by_contra hδ_ne
  set δ := divDegGcd hF; set q := Nat.card Fq; set p := ringChar Fq
  have hδ1 : 1 ≤ δ := one_le_divDegGcd hF; have hδ2 : 2 ≤ δ := by omega
  have _ : Fintype Fq := Fintype.ofFinite Fq
  have hq1 : 1 < q := by dsimp only [q]; rw [Nat.card_eq_fintype_card]; exact Fintype.one_lt_card
  obtain ⟨n, hp, hcardFq⟩ := _root_.FiniteField.card Fq p
  have _ : Fact p.Prime := ⟨hp⟩
  have hq_pn : q = p ^ (n : ℕ) := by rw [← Nat.card_eq_fintype_card] at hcardFq; exact hcardFq
  have hqd_pos : 0 < q ^ δ := pow_pos (lt_trans zero_lt_one hq1) δ
  have hqd_gt1 : 1 < q ^ δ := one_lt_pow₀ hq1 (by omega)
  have hp_dvd_qd : p ∣ q ^ δ := by rw [hq_pn, ← pow_mul]; exact dvd_pow_self p (mul_ne_zero n.pos.ne' (by omega))
  let Ω := AlgebraicClosure F
  have _ : CharP F p := charP_of_injective_algebraMap (algebraMap Fq F).injective p
  have _ : CharP Ω p := charP_of_injective_algebraMap (algebraMap Fq Ω).injective p
  let kSub : Subfield Ω :=
    { carrier := {x : Ω | x ^ (q ^ δ) = x}
      mul_mem' := fun {a b} ha hb ↦ by change a ^ (q ^ δ) = a at ha; change b ^ (q ^ δ) = b at hb; change (a * b) ^ (q ^ δ) = a * b; rw [mul_pow, ha, hb]
      one_mem' := by simp
      add_mem' := fun {a b} ha hb ↦ by
        change a ^ (q ^ δ) = a at ha; change b ^ (q ^ δ) = b at hb; change (a + b) ^ (q ^ δ) = a + b
        rw [hq_pn, ← pow_mul, add_pow_char_pow]; simpa [hq_pn, pow_mul] using congrArg₂ (· + ·) ha hb
      zero_mem' := zero_pow hqd_pos.ne'
      neg_mem' := fun {a} ha ↦ by
        change a ^ (q ^ δ) = a at ha; change (-a) ^ (q ^ δ) = -a
        rw [← zero_sub a, hq_pn, ← pow_mul, sub_pow_char_pow, zero_pow (pow_ne_zero _ hp.ne_zero), zero_sub]
        simpa [hq_pn, pow_mul] using congrArg Neg.neg ha
      inv_mem' := fun {a} ha ↦ by change a ^ (q ^ δ) = a at ha; change (a⁻¹) ^ (q ^ δ) = a⁻¹; rw [inv_pow, ha] }
  have hk_alg_mem : ∀ c : Fq, algebraMap Fq Ω c ∈ kSub := fun c ↦ by
    change (algebraMap Fq Ω c) ^ (q ^ δ) = algebraMap Fq Ω c
    have hpow_iter : ∀ m : ℕ, c ^ (q ^ m) = c := fun m ↦ by
      induction m with | zero => simp | succ m ih =>
        rw [pow_succ, pow_mul, ih, show q = Fintype.card Fq from Nat.card_eq_fintype_card, _root_.FiniteField.pow_card]
    rw [← map_pow, hpow_iter δ]
  let k' : IntermediateField Fq Ω :=
    { carrier := kSub, mul_mem' := kSub.mul_mem', one_mem' := kSub.one_mem', add_mem' := kSub.add_mem',
      zero_mem' := kSub.zero_mem', inv_mem' := kSub.inv_mem', algebraMap_mem' := hk_alg_mem }
  have hmem_k' : ∀ x : Ω, x ∈ k' ↔ x ^ (q ^ δ) = x := fun _ ↦ Iff.rfl
  have hcard_k' : Nat.card k' = q ^ δ := by
    set polyΩ : Polynomial Ω := Polynomial.X ^ (q ^ δ) - Polynomial.X
    have hpoly_ne : polyΩ ≠ 0 := Polynomial.X_pow_sub_X_ne_zero hqd_gt1
    have heqv : ↥k' ≃ polyΩ.rootSet Ω :=
      { toFun := fun ⟨x, hx⟩ ↦ ⟨x, Polynomial.mem_rootSet.mpr ⟨hpoly_ne, by simpa [polyΩ, sub_eq_zero] using (hmem_k' x).mp hx⟩⟩
        invFun := fun ⟨x, hx⟩ ↦ ⟨x, (hmem_k' x).mpr (by simpa [polyΩ, sub_eq_zero] using (Polynomial.mem_rootSet.mp hx).2)⟩
        left_inv := fun ⟨_, _⟩ ↦ rfl, right_inv := fun ⟨_, _⟩ ↦ rfl }
    have _ : Finite k' := Finite.of_equiv _ heqv.symm
    rw [Nat.card_congr heqv, Nat.card_eq_fintype_card,
      Polynomial.card_rootSet_eq_natDegree (galois_poly_separable p (q ^ δ) hp_dvd_qd) (IsAlgClosed.splits _),
      Polynomial.natDegree_X_pow_sub_X hqd_gt1]
  have _ : Finite k' := Nat.finite_of_card_ne_zero (by rw [hcard_k']; positivity)
  let _ : Fintype k' := Fintype.ofFinite k'
  have _ : Algebra.IsAlgebraic Fq k' := Algebra.IsAlgebraic.of_finite Fq k'
  have hfinrank_k' : Module.finrank Fq k' = δ := by
    have hcard := Module.card_eq_pow_finrank (K := Fq) (V := k')
    rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card, hcard_k'] at hcard
    exact (Nat.pow_right_injective hq1 hcard).symm
  let F'Int := TauCeti.constantCompositum F k' Ω; let F' := ↥F'Int
  let _ : Algebra k' F' := RingHom.toAlgebra <| (algebraMap k' Ω).codRestrict F'Int.toSubalgebra fun c ↦
    TauCeti.algebraMap_mem_constantCompositum (F := F) (k' := k') (F' := Ω) c
  have _ : IsScalarTower Fq k' F' := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have _ : IsScalarTower k' F' Ω := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have hfinrank_F' : Module.finrank F F' = δ :=
    (TauCeti.finrank_constantCompositum_eq_finrank_of_isSeparable F k' Ω hex).trans hfinrank_k'
  have _ : FiniteDimensional F F' := FiniteDimensional.of_finrank_pos (by rw [hfinrank_F']; positivity)
  set polyF : Polynomial F := Polynomial.X ^ (q ^ δ) - Polynomial.X
  have hpolyF_ne : polyF ≠ 0 := Polynomial.X_pow_sub_X_ne_zero hqd_gt1
  have hpolyF_spl : (polyF.map (algebraMap F F')).Splits := by
    have hsp_k' := splits_X_pow_sub_X_of_dvd (q ^ δ) 1 hqd_gt1 le_rfl (by rw [hcard_k', pow_one])
    rw [show polyF.map (algebraMap F F') = (Polynomial.X ^ (q ^ δ) - Polynomial.X : Polynomial k').map (algebraMap k' F') by simp [polyF]]
    exact hsp_k'.map _
  have hroot_F' : IntermediateField.adjoin F (polyF.rootSet F') = ⊤ := eq_top_iff.mpr fun x _ ↦ by
    let S_root : IntermediateField F Ω := (IntermediateField.adjoin F (polyF.rootSet F')).map F'Int.val
    have hle_root : TauCeti.constantCompositum F k' Ω ≤ S_root := (TauCeti.constantCompositum_le_iff F k' Ω).mpr fun c ↦ by
      rw [IntermediateField.mem_map]
      refine ⟨algebraMap k' F' c, IntermediateField.subset_adjoin F _ ?_, rfl⟩
      rw [Polynomial.mem_rootSet]; refine ⟨hpolyF_ne, ?_⟩
      simp only [polyF, map_sub, map_pow, Polynomial.aeval_X, sub_eq_zero]
      exact Subtype.ext <| by change ((c : Ω) ^ (q ^ δ)) = (c : Ω); exact (hmem_k' c).mp c.2
    obtain ⟨y, hy, hyx⟩ := (IntermediateField.mem_map _).mp (hle_root x.2)
    exact (Subtype.ext hyx) ▸ hy
  have : Polynomial.IsSplittingField F F' polyF :=
    _root_.isSplittingField_iff_intermediateField.mpr ⟨hpolyF_spl, hroot_F'⟩
  have : Normal F F' := Normal.of_isSplittingField polyF
  have : Algebra.IsSeparable F F' :=
    Algebra.isSeparable_of_separable_splitting_field F F' (galois_poly_separable p (q ^ δ) hp_dvd_qd)
  have : IsGalois F F' := ⟨⟩
  have hF' : TauCeti.IsFunctionField k' F' := (hF.finite_extension (E := F')).of_isAlgebraic
  have hex' : IsIntegrallyClosedIn k' F' :=
    IsIntegrallyClosedIn.of_constantCompositum_eq_top hex
      ((TauCeti.constantCompositum_eq_top_iff F k' Ω F'Int).mpr rfl)
  exact split_completely_zeta_contradiction hF hex hF' hex' (by omega) hcard_k' hfinrank_F'
    (isSplitCompletely_of_constant_roots hF hcard_k'
      (fun c ↦ Subtype.ext ((hmem_k' c).mp c.2)) hroot_F'
      fun r hr ↦ ⟨⟨(r : Ω), (hmem_k' (r : Ω)).mpr <|
        (SubmonoidClass.coe_pow r (q ^ δ)).symm.trans (congrArg Subtype.val hr)⟩, Subtype.ext rfl⟩)

end FKSchmidt

/-! ## Section 3: Zeta Polynomial Specification and Exact Trace Formula -/

section ZetaSpec

private theorem logOf_zetaSeries_complex {Fq F : Type*} [Field Fq] [Finite Fq] [Field F]
    [Algebra Fq F] (hF : TauCeti.IsFunctionField Fq F) :
    PowerSeries.logOf ((zetaSeries Fq F).map (algebraMap ℚ ℂ)) =
      PowerSeries.mk fun k ↦ (k : ℚ)⁻¹ • (zetaPlaceSum Fq F k : ℂ) := by
  have hQ := logOf_zetaSeries hF
  rw [PowerSeries.logOf_eq_mk_iff (constantCoeff_zetaSeries hF)] at hQ
  rw [PowerSeries.logOf_eq_mk_iff (by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff, PowerSeries.coeff_map,
      PowerSeries.coeff_zero_eq_constantCoeff, constantCoeff_zetaSeries hF, map_one])]
  ext m
  have hQm := congrArg (PowerSeries.coeff m) hQ
  rw [PowerSeries.coeff_mul, PowerSeries.coeff_derivative] at hQm
  have hC := congrArg (algebraMap ℚ ℂ) hQm
  rw [map_sum, map_mul] at hC
  rw [PowerSeries.coeff_derivative, PowerSeries.coeff_mul, PowerSeries.coeff_map]
  push_cast at hC ⊢
  rw [← hC]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  simp

private theorem list_map_prod_eq_fin_prod {M R : Type*} [CommMonoid M] (L : List R) (f : R → M) :
    (L.map f).prod = ∏ i : Fin L.length, f (L.get i) := by
  induction L with
  | nil => simp
  | cons a L ih =>
    rw [List.map_cons, List.prod_cons, ih]
    have hcast : (∏ i : Fin (a :: L).length, f ((a :: L).get i)) =
        ∏ i : Fin (L.length + 1),
          f ((a :: L).get (finCongr (@List.length_cons R a L).symm i)) :=
      (Fintype.prod_equiv (finCongr (@List.length_cons R a L)) _ _ fun i ↦ by simp).symm
    rw [hcast, Fin.prod_univ_succ]
    simp

private theorem reverse_X_sub_C {R : Type*} [CommRing R] [Nontrivial R] (r : R) :
    (Polynomial.X - Polynomial.C r).reverse = 1 - Polynomial.C r * Polynomial.X := by
  have hdeg : (Polynomial.X - Polynomial.C r).natDegree = 1 := Polynomial.natDegree_X_sub_C r
  ext k
  rcases k with _ | (_ | k)
  · simp [Polynomial.coeff_reverse, hdeg, Polynomial.revAt]
  · simp [Polynomial.coeff_reverse, hdeg, Polynomial.revAt, Polynomial.coeff_one]
  · have hrev_deg : (Polynomial.X - Polynomial.C r).reverse.natDegree ≤ 1 :=
      le_trans (Polynomial.reverse_natDegree_le _) hdeg.le
    have h1 : (1 - Polynomial.C r * Polynomial.X : Polynomial R).natDegree ≤ 1 := by compute_degree!
    rw [Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hrev_deg (by omega)),
      Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt h1 (by omega))]

private theorem reverse_prod_fin {R : Type*} [CommRing R] [IsDomain R] {n : ℕ} (f : Fin n → R[X]) :
    (∏ i : Fin n, f i).reverse = ∏ i : Fin n, (f i).reverse := by
  induction n with
  | zero => simpa using Polynomial.reverse_C (1 : R)
  | succ n ih =>
    rw [Fin.prod_univ_succ, Polynomial.reverse_mul_of_domain, ih, Fin.prod_univ_succ]

private theorem reverse_reverse_of_coeff_zero_ne_zero {R : Type*} [CommRing R] {f : R[X]}
    (hf : f.coeff 0 ≠ 0) : f.reverse.reverse = f := by
  have htd : f.natTrailingDegree = 0 := Polynomial.natTrailingDegree_eq_zero.mpr (Or.inr hf)
  have hrev_deg : f.reverse.natDegree = f.natDegree := by
    rw [Polynomial.reverse_natDegree, htd, Nat.sub_zero]
  ext k
  by_cases hk : k ≤ f.natDegree
  · rw [Polynomial.coeff_reverse, hrev_deg, Polynomial.coeff_reverse,
      Polynomial.revAt_le hk, Polynomial.revAt_le (Nat.sub_le _ _), Nat.sub_sub_self hk]
  · have hlt : f.natDegree < k := by omega
    have hlt2 : f.reverse.reverse.natDegree < k := by
      calc f.reverse.reverse.natDegree ≤ f.reverse.natDegree := Polynomial.reverse_natDegree_le _
        _ = f.natDegree := hrev_deg
        _ < k := hlt
    rw [Polynomial.coeff_eq_zero_of_natDegree_lt hlt2, Polynomial.coeff_eq_zero_of_natDegree_lt hlt]

/-- Rationality, functional equation, reciprocal roots, and exact trace formula for `Z_F(T)`. -/
theorem zeta_polynomial_spec (Fq F : Type*) [Field Fq] [Finite Fq] [Field F] [Algebra Fq F]
    (hF : TauCeti.IsFunctionField Fq F) (hex : IsIntegrallyClosedIn Fq F) :
    ∃ (P : Polynomial ℤ) (α : Fin (2 * TauCeti.genus Fq F) → ℂ),
      P.coeff 0 = 1 ∧
      P.natDegree = 2 * TauCeti.genus Fq F ∧
      (∀ i ≤ 2 * TauCeti.genus Fq F,
        (Nat.card Fq : ℤ) ^ i * P.coeff (2 * TauCeti.genus Fq F - i) =
          (Nat.card Fq : ℤ) ^ TauCeti.genus Fq F * P.coeff i) ∧
      (∀ i, α i ≠ 0) ∧
      P.map (Int.castRingHom ℂ) =
        ∏ i : Fin (2 * TauCeti.genus Fq F), (1 - Polynomial.C (α i) * Polynomial.X) ∧
      (∀ n : ℕ, 1 ≤ n →
        (zetaPlaceSum Fq F n : ℂ) =
          (Nat.card Fq : ℂ) ^ n + 1 - ∑ i : Fin (2 * TauCeti.genus Fq F), α i ^ n) := by
  obtain ⟨D₁, hD₁⟩ := exists_divisor_degree_eq_one Fq F hF hex
  have hδ : divDegGcd hF = 1 := (exists_divisor_degree_eq_one_iff_divDegGcd_eq_one hF).mp ⟨D₁, hD₁⟩
  set P : Polynomial ℤ := zetaLPolyRed Fq F hF
  set g := TauCeti.genus Fq F; set q := Nat.card Fq
  have _ : Fintype Fq := Fintype.ofFinite Fq
  have hq1 : 1 < q := by dsimp only [q]; rw [Nat.card_eq_fintype_card]; exact Fintype.one_lt_card
  have hP0 : P.coeff 0 = 1 := zetaLPolyRed_coeff_zero hF
  have hP_rat_mul : (1 - PowerSeries.X) * (1 - PowerSeries.C (q : ℚ) * PowerSeries.X) *
      zetaSeries Fq F = ((P.map (Int.castRingHom ℚ) : Polynomial ℚ) : PowerSeries ℚ) := by
    have h := zetaLPolyRed_rat_mul_zetaSeriesRed hF hex
    have hZ : zetaSeriesRed Fq F hF = zetaSeries Fq F := by ext m; simp [zetaSeriesRed, zetaSeries, hδ]
    rwa [hZ, hδ, pow_one] at h
  have hPdeg : P.natDegree = 2 * g ∧
      ∀ i ≤ 2 * g, (q : ℤ) ^ i * P.coeff (2 * g - i) = (q : ℤ) ^ g * P.coeff i := by
    by_cases hg : g = 0
    · have hcoeff1 : P.coeff 1 = 0 := by
        have h := zetaLPolyRed_genus_zero_coeff_one hF hex hg
        rw [hδ, pow_one, sub_self, zero_div] at h
        exact Int.cast_injective (α := ℚ) (by simpa [P, Polynomial.coeff_map, eq_intCast] using h)
      have hdeg0 : P.natDegree ≤ 0 := Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun k hk ↦ by
        rcases k with _ | (_ | k)
        · omega
        · exact hcoeff1
        · have : P.natDegree ≤ 1 := (zetaLPolyRed_natDegree_le hF).trans_eq
            (by simp [zetaRedCutoff, show TauCeti.genus Fq F = 0 from hg])
          exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
      have hP1 : P = 1 := by rw [Polynomial.eq_C_of_natDegree_le_zero hdeg0, hP0, map_one]
      rw [hP1, hg]; simp
    · have hspec := zetaLPolyRed_genus_pos_eval_spec hF hex (Nat.pos_of_ne_zero hg)
      have hN : zetaRedCutoff hF + 1 = 2 * g := by
        simp only [zetaRedCutoff, show TauCeti.genus Fq F ≠ 0 from hg, ↓reduceIte, hδ, Nat.div_one]; omega
      rw [hN] at hspec
      have hfe_int : ∀ i ≤ 2 * g, (q : ℤ) ^ i * P.coeff (2 * g - i) = (q : ℤ) ^ g * P.coeff i := fun i hi ↦ by
        have hi_q := hspec.2.1 i hi
        rw [hδ, mul_one, show g - 1 + 1 = g by omega] at hi_q
        simp only [Polynomial.coeff_map, eq_intCast] at hi_q
        exact Int.cast_injective (α := ℚ) (by push_cast; exact hi_q.symm)
      have htop : P.coeff (2 * g) = (q : ℤ) ^ g := by simpa [hP0] using hfe_int 0 (Nat.zero_le _)
      refine ⟨le_antisymm ((Polynomial.natDegree_map_eq_of_injective (p := P)
        (Int.cast_injective (α := ℚ))).symm.trans_le hspec.1) (Polynomial.le_natDegree_of_ne_zero (by
          rw [htop]; exact pow_ne_zero g (by exact_mod_cast (lt_trans zero_lt_one hq1).ne'))), hfe_int⟩
  set P_C : Polynomial ℂ := P.map (Int.castRingHom ℂ)
  have hP_C0 : P_C.coeff 0 = 1 := by simp [P_C, hP0]
  have hP_Cdeg : P_C.natDegree = 2 * g := by
    rw [Polynomial.natDegree_map_eq_of_injective Int.cast_injective, hPdeg.1]
  have hP_C_top : P_C.coeff (2 * g) = (q : ℂ) ^ g := by
    have h0 := hPdeg.2 0 (Nat.zero_le _); simp only [pow_zero, one_mul, Nat.sub_zero, hP0, mul_one] at h0
    simp [P_C, Polynomial.coeff_map, h0]
  have hnatT0 : P_C.natTrailingDegree = 0 :=
    Polynomial.natTrailingDegree_eq_zero.mpr (Or.inr (by rw [hP_C0]; exact one_ne_zero))
  have hrev_monic : P_C.reverse.Monic := by
    rw [Polynomial.Monic, Polynomial.reverse_leadingCoeff, Polynomial.trailingCoeff, hnatT0, hP_C0]
  have hrev_deg : P_C.reverse.natDegree = 2 * g := by
    rw [Polynomial.reverse_natDegree, hnatT0, Nat.sub_zero, hP_Cdeg]
  have hsplits : P_C.reverse.Splits := IsAlgClosed.splits _
  have hroots_card : P_C.reverse.roots.card = 2 * g := hrev_deg ▸ Polynomial.splits_iff_card_roots.mp hsplits
  let L : List ℂ := P_C.reverse.roots.toList
  have hLlen : L.length = 2 * g := by simp [L, hroots_card]
  let α : Fin (2 * g) → ℂ := fun i ↦ L.get (Fin.cast hLlen.symm i)
  have hrev_prod : P_C.reverse = ∏ i : Fin (2 * g), (Polynomial.X - Polynomial.C (α i)) := by
    rw [hsplits.eq_prod_roots_of_monic hrev_monic, ← Multiset.coe_toList P_C.reverse.roots]
    change (List.map _ L).prod = _
    rw [list_map_prod_eq_fin_prod]
    exact Fintype.prod_equiv (finCongr hLlen) _ _ fun _ ↦ rfl
  have hα_ne : ∀ i : Fin (2 * g), α i ≠ 0 := fun i h0 ↦ by
    have hroot : P_C.reverse.IsRoot 0 := h0 ▸ Polynomial.isRoot_of_mem_roots (Multiset.mem_toList.mp (List.get_mem _ _))
    have hzero : P_C.reverse.coeff 0 = 0 := by rwa [Polynomial.coeff_zero_eq_eval_zero]
    rw [show P_C.reverse.coeff 0 = P_C.coeff (2 * g) by simp [Polynomial.coeff_reverse, hP_Cdeg, Polynomial.revAt],
      hP_C_top] at hzero
    exact pow_ne_zero g (by exact_mod_cast (lt_trans zero_lt_one hq1).ne') hzero
  have hP_prod : P_C = ∏ i : Fin (2 * g), (1 - Polynomial.C (α i) * Polynomial.X) := by
    calc P_C = P_C.reverse.reverse := (reverse_reverse_of_coeff_zero_ne_zero (by rw [hP_C0]; exact one_ne_zero)).symm
      _ = (∏ i : Fin (2 * g), (Polynomial.X - Polynomial.C (α i))).reverse := by rw [hrev_prod]
      _ = ∏ i : Fin (2 * g), (Polynomial.X - Polynomial.C (α i)).reverse := reverse_prod_fin _
      _ = ∏ i : Fin (2 * g), (1 - Polynomial.C (α i) * Polynomial.X) := Finset.prod_congr rfl fun i _ ↦ reverse_X_sub_C (α i)
  have htrace : ∀ n : ℕ, 1 ≤ n →
      (zetaPlaceSum Fq F n : ℂ) = (q : ℂ) ^ n + 1 - ∑ i : Fin (2 * g), α i ^ n := fun n hn ↦ by
    set Z_C : PowerSeries ℂ := (zetaSeries Fq F).map (algebraMap ℚ ℂ)
    have hmul_ps : (1 - PowerSeries.X) * (1 - PowerSeries.C (q : ℂ) * PowerSeries.X) * Z_C =
        ∏ i : Fin (2 * g), (1 - PowerSeries.C (α i) * PowerSeries.X) := by
      have hmap := congrArg (PowerSeries.map (algebraMap ℚ ℂ)) hP_rat_mul
      have hR : PowerSeries.map (algebraMap ℚ ℂ) (((P.map (Int.castRingHom ℚ) : Polynomial ℚ) : PowerSeries ℚ)) =
          ((P_C : Polynomial ℂ) : PowerSeries ℂ) := by ext k; simp [P_C, Polynomial.coeff_coe]
      rw [map_mul, map_mul, hR, hP_prod, coe_finset_prod] at hmap
      simpa [Z_C] using hmap
    have hZ_c : PowerSeries.constantCoeff Z_C = 1 := by
      rw [← PowerSeries.coeff_zero_eq_constantCoeff, PowerSeries.coeff_map,
        PowerSeries.coeff_zero_eq_constantCoeff, constantCoeff_zetaSeries hF, map_one]
    have hlog_lhs :
        PowerSeries.logOf ((1 - PowerSeries.X) * (1 - PowerSeries.C (q : ℂ) * PowerSeries.X) * Z_C) =
          PowerSeries.logOf (1 - PowerSeries.C (1 : ℂ) * PowerSeries.X) +
            PowerSeries.logOf (1 - PowerSeries.C (q : ℂ) * PowerSeries.X) + PowerSeries.logOf Z_C := by
      rw [PowerSeries.logOf_mul (by simp) hZ_c, PowerSeries.logOf_mul (by simp) (by simp)]; simp
    have hlog_eq := hlog_lhs.symm.trans (congrArg PowerSeries.logOf hmul_ps) |>.trans
      (PowerSeries.logOf_prod (fun i _ ↦ by simp))
    rw [PowerSeries.logOf_one_sub_C_mul_X, PowerSeries.logOf_one_sub_C_mul_X, logOf_zetaSeries_complex hF] at hlog_eq
    simp_rw [PowerSeries.logOf_one_sub_C_mul_X] at hlog_eq
    have hcoeff := congrArg (PowerSeries.coeff n) hlog_eq
    simp only [map_add, map_sum, PowerSeries.coeff_mk, Rat.smul_def] at hcoeff
    have hn_inv : ((n : ℚ)⁻¹ : ℂ) ≠ 0 := by exact_mod_cast inv_ne_zero (Nat.cast_ne_zero.mpr (by omega))
    have hcan := mul_left_cancel₀ hn_inv (by simpa [mul_add, Finset.mul_sum] using hcoeff :
      ((n : ℚ)⁻¹ : ℂ) * (-(1 : ℂ) ^ n + -(q : ℂ) ^ n + (zetaPlaceSum Fq F n : ℂ)) =
        ((n : ℚ)⁻¹ : ℂ) * ∑ i : Fin (2 * g), -(α i ^ n))
    rw [one_pow, Finset.sum_neg_distrib] at hcan
    linear_combination hcan
  exact ⟨P, α, hP0, hPdeg.1, hPdeg.2, hα_ne, hP_prod, htrace⟩

end ZetaSpec

/-! ## Section 4: Riemann Hypothesis for `α_i` and Hasse–Weil from Subsequence Bounds -/

section HasseWeil

private theorem norm_eq_sqrt_of_le_and_prod_eq {g : ℕ} {q : ℕ} (hq : 0 < q)
    {α : Fin (2 * g) → ℂ} (hle : ∀ i, ‖α i‖ ≤ Real.sqrt q)
    (hprod : ∏ i : Fin (2 * g), ‖α i‖ = (q : ℝ) ^ g) :
    ∀ i : Fin (2 * g), ‖α i‖ = Real.sqrt q := by
  classical
  have hsqrt_pos : 0 < Real.sqrt q := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hq)
  have hprod_sqrt : ∏ _i : Fin (2 * g), Real.sqrt q = (q : ℝ) ^ g := by
    rw [Finset.prod_const, Finset.card_fin, pow_mul, Real.sq_sqrt (Nat.cast_nonneg q)]
  intro i₀
  by_contra hne
  have hlt : ‖α i₀‖ < Real.sqrt q := lt_of_le_of_ne (hle i₀) hne
  have hprod_lt : ∏ i : Fin (2 * g), ‖α i‖ < ∏ _i : Fin (2 * g), Real.sqrt q := by
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i₀),
      ← Finset.mul_prod_erase Finset.univ (fun _ ↦ Real.sqrt q) (Finset.mem_univ i₀)]
    have hrest : ∏ i ∈ Finset.univ.erase i₀, ‖α i‖ ≤
        ∏ _i ∈ Finset.univ.erase i₀, Real.sqrt q := by
      have haux : ∀ s : Finset (Fin (2 * g)), ∏ i ∈ s, ‖α i‖ ≤ ∏ _i ∈ s, Real.sqrt q := by
        intro s
        induction s using Finset.induction_on with
        | empty => simp
        | @insert a s ha ih =>
          rw [Finset.prod_insert ha, Finset.prod_insert ha]
          exact mul_le_mul (hle a) ih (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _)
            hsqrt_pos.le
      exact haux (Finset.univ.erase i₀)
    have hrest_pos : 0 < ∏ _i ∈ Finset.univ.erase i₀, Real.sqrt q :=
      Finset.prod_pos fun _ _ ↦ hsqrt_pos
    exact mul_lt_mul_of_lt_of_le_of_nonneg_of_pos hlt hrest (norm_nonneg _) hrest_pos
  linarith [hprod, hprod_sqrt]

/-- Given a zeta polynomial `P` and reciprocal roots `α` satisfying the functional equation
and trace formula, any bound `|N_{d₀ r} - (q^{d₀ r} + 1)| ≤ C q^{d₀ r / 2}` along a progression
`d₀ * r` (`1 ≤ d₀`, `r ≥ 1`) forces `‖α i‖ = √q` for every `i`. -/
theorem zeta_roots_norm_eq_sqrt_of_subseq_bound {Fq F : Type*} [Field Fq] [Finite Fq] [Field F]
    [Algebra Fq F] {P : Polynomial ℤ} {α : Fin (2 * TauCeti.genus Fq F) → ℂ}
    (hP0 : P.coeff 0 = 1)
    (hPfe : ∀ i ≤ 2 * TauCeti.genus Fq F,
      (Nat.card Fq : ℤ) ^ i * P.coeff (2 * TauCeti.genus Fq F - i) =
        (Nat.card Fq : ℤ) ^ TauCeti.genus Fq F * P.coeff i)
    (hPprod : P.map (Int.castRingHom ℂ) =
      ∏ i : Fin (2 * TauCeti.genus Fq F), (1 - Polynomial.C (α i) * Polynomial.X))
    (htrace : ∀ n : ℕ, 1 ≤ n →
      (zetaPlaceSum Fq F n : ℂ) =
        (Nat.card Fq : ℂ) ^ n + 1 - ∑ i : Fin (2 * TauCeti.genus Fq F), α i ^ n)
    {d₀ : ℕ} (hd₀ : 1 ≤ d₀) (C : ℝ)
    (hbound : ∀ r : ℕ, 1 ≤ r →
      |(zetaPlaceSum Fq F (d₀ * r) : ℝ) - ((Nat.card Fq : ℝ) ^ (d₀ * r) + 1)| ≤
        C * (Nat.card Fq : ℝ) ^ (((d₀ * r : ℕ) : ℝ) / 2)) :
    ∀ i : Fin (2 * TauCeti.genus Fq F), ‖α i‖ = Real.sqrt (Nat.card Fq) := by
  classical
  let g := TauCeti.genus Fq F; let q := Nat.card Fq
  have _ : Fintype Fq := Fintype.ofFinite Fq
  have hq1 : 1 < q := by dsimp only [q]; rw [Nat.card_eq_fintype_card]; exact Fintype.one_lt_card
  have hqpos : 0 < q := lt_trans zero_lt_one hq1
  have hsqrt_pos : 0 < Real.sqrt q := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hqpos)
  have hle : ∀ i : Fin (2 * TauCeti.genus Fq F), ‖α i‖ ≤ Real.sqrt q := by
    by_cases hg : g = 0
    · intro i; have hi0 := i.2; dsimp only [g] at hg; omega
    · have h2g : 0 < 2 * TauCeti.genus Fq F := by dsimp only [g] at hg; omega
      have _ : Nonempty (Fin (2 * TauCeti.genus Fq F)) := ⟨⟨0, h2g⟩⟩
      let β : Fin (2 * TauCeti.genus Fq F) → ℂ := fun i ↦ α i ^ d₀
      let S : Finset ℂ := Finset.univ.image β
      have hS_ne : S.Nonempty := Finset.univ_nonempty.image β
      let mult : ℂ → ℕ := fun γ ↦ (Finset.univ.filter fun i : Fin (2 * TauCeti.genus Fq F) ↦ β i = γ).card
      have hmult_pos : ∀ γ ∈ S, 1 ≤ mult γ := fun γ hγ ↦ by
        obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hγ
        exact Finset.card_pos.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩
      have hC_nn : 0 ≤ C := nonneg_of_mul_nonneg_left (le_trans (abs_nonneg _) (hbound 1 le_rfl))
        (Real.rpow_pos_of_pos (Nat.cast_pos.mpr hqpos) _)
      obtain ⟨γ₀, hγ₀S, hγ₀max⟩ := S.exists_max_image norm hS_ne
      by_contra hnot; push Not at hnot; obtain ⟨i₀, hi₀⟩ := hnot
      have hγ₀_gt : (Real.sqrt q) ^ d₀ < ‖γ₀‖ := lt_of_lt_of_le
        (by simpa [β, norm_pow] using pow_lt_pow_left₀ hi₀ hsqrt_pos.le (by omega))
        (hγ₀max (β i₀) (Finset.mem_image_of_mem _ (Finset.mem_univ _)))
      have hγ₀_pos : 0 < ‖γ₀‖ := lt_trans (pow_pos hsqrt_pos d₀) hγ₀_gt
      have hγ₀_ne : γ₀ ≠ 0 := norm_pos_iff.mp hγ₀_pos
      let w : ℂ := γ₀⁻¹; let ρ : ℝ := (Real.sqrt q) ^ d₀ * ‖w‖
      have hρ0 : 0 ≤ ρ := mul_nonneg (pow_nonneg hsqrt_pos.le _) (norm_nonneg _)
      have hρ_lt : ρ < 1 := by
        simpa [ρ, w, norm_inv, mul_inv_cancel₀ hγ₀_pos.ne'] using mul_lt_mul_of_pos_right hγ₀_gt (inv_pos.mpr hγ₀_pos)
      let s : ℕ → ℂ := fun r ↦ if r = 0 then 0 else ∑ i : Fin (2 * TauCeti.genus Fq F), β i ^ r
      have hs_group : ∀ r : ℕ, 1 ≤ r → s r = ∑ γ ∈ S, (mult γ : ℂ) * γ ^ r := fun r hr ↦ by
        simp only [s, show r ≠ 0 by omega, ↓reduceIte]
        rw [← Finset.sum_fiberwise_of_maps_to (g := β) (t := S) (fun i _ ↦ Finset.mem_image_of_mem _ (Finset.mem_univ _))]
        refine Finset.sum_congr rfl fun γ _ ↦ ?_
        rw [Finset.sum_congr rfl fun i hi ↦ by rw [(Finset.mem_filter.mp hi).2], Finset.sum_const, nsmul_eq_mul]
      have hs_bound : ∀ r : ℕ, 1 ≤ r → ‖s r * w ^ r‖ ≤ C * ρ ^ r := fun r hr ↦ by
        have hsr_eq : s r = (q : ℂ) ^ (d₀ * r) + 1 - (zetaPlaceSum Fq F (d₀ * r) : ℂ) := by
          simp only [s, show r ≠ 0 by omega, ↓reduceIte, htrace (d₀ * r) (Nat.mul_pos hd₀ hr)]
          have hpow : ∑ i : Fin (2 * TauCeti.genus Fq F), β i ^ r = ∑ i, α i ^ (d₀ * r) :=
            Finset.sum_congr rfl fun i _ ↦ by dsimp only [β]; rw [← pow_mul]
          rw [hpow]; ring
        have hnorm_sr : ‖s r‖ ≤ C * ((Real.sqrt q) ^ d₀) ^ r := by
          rw [hsr_eq, show (q : ℂ) ^ (d₀ * r) + 1 - (zetaPlaceSum Fq F (d₀ * r) : ℂ) =
              (((q : ℝ) ^ (d₀ * r) + 1 - (zetaPlaceSum Fq F (d₀ * r) : ℝ) : ℝ) : ℂ) by push_cast; rfl,
            Complex.norm_real, Real.norm_eq_abs, abs_sub_comm]
          have hrpow : (q : ℝ) ^ (((d₀ * r : ℕ) : ℝ) / 2) = ((Real.sqrt q) ^ d₀) ^ r := by
            rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast ((q : ℝ) ^ (1 / 2 : ℝ)) d₀,
              ← Real.rpow_natCast _ r, ← Real.rpow_mul (Nat.cast_nonneg q), ← Real.rpow_mul (Nat.cast_nonneg q)]
            congr 1; push_cast; ring
          exact hrpow ▸ hbound r hr
        calc ‖s r * w ^ r‖ = ‖s r‖ * ‖w‖ ^ r := by rw [norm_mul, norm_pow]
          _ ≤ (C * ((Real.sqrt q) ^ d₀) ^ r) * ‖w‖ ^ r := mul_le_mul_of_nonneg_right hnorm_sr (pow_nonneg (norm_nonneg _) _)
          _ = C * ρ ^ r := by rw [mul_pow, mul_assoc]
      let D₀ : Polynomial ℂ := ∏ γ ∈ S, (1 - Polynomial.C γ * Polynomial.X)
      let H₀ : Polynomial ℂ := ∑ γ ∈ S,
        Polynomial.C (mult γ : ℂ) * (Polynomial.C γ * Polynomial.X) * ∏ η ∈ S.erase γ, (1 - Polynomial.C η * Polynomial.X)
      let G : PowerSeries ℂ := PowerSeries.mk s
      have hDG : (D₀ : PowerSeries ℂ) * G = (H₀ : PowerSeries ℂ) := by
        have hG_sum : G = ∑ γ ∈ S, PowerSeries.C (mult γ : ℂ) * (PowerSeries.C γ * PowerSeries.X * PowerSeries.mk fun r ↦ γ ^ r) := by
          ext r; rcases r with _ | r
          · simp [G, s]
          · simp only [G, s, PowerSeries.coeff_mk, map_sum, PowerSeries.coeff_C_mul, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte]
            have hgr := hs_group (r + 1) (Nat.succ_pos r)
            simp only [s, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte] at hgr
            rw [hgr]
            exact Finset.sum_congr rfl fun γ _ ↦ by
              rw [mul_assoc (PowerSeries.C γ), PowerSeries.coeff_C_mul, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_mk, pow_succ']
        have hD_ps : (D₀ : PowerSeries ℂ) = ∏ η ∈ S, (1 - PowerSeries.C η * PowerSeries.X) := by simp [D₀, coe_finset_prod]
        have hH_ps : (H₀ : PowerSeries ℂ) = ∑ γ ∈ S, PowerSeries.C (mult γ : ℂ) * (PowerSeries.C γ * PowerSeries.X) *
            ∏ η ∈ S.erase γ, (1 - PowerSeries.C η * PowerSeries.X) := by
          dsimp only [H₀]
          rw [← Polynomial.coeToPowerSeries.ringHom_apply, map_sum]
          refine Finset.sum_congr rfl fun γ _ ↦ ?_
          simp only [Polynomial.coeToPowerSeries.ringHom_apply, Polynomial.coe_mul, Polynomial.coe_C,
            Polynomial.coe_X, coe_finset_prod, Polynomial.coe_sub, Polynomial.coe_one]
        rw [hD_ps, hG_sum, hH_ps, Finset.mul_sum]
        refine Finset.sum_congr rfl fun γ hγS ↦ ?_
        rw [← Finset.mul_prod_erase S (fun η ↦ 1 - PowerSeries.C η * PowerSeries.X) hγS]
        have hgeo : (1 - PowerSeries.C γ * PowerSeries.X) * PowerSeries.mk (fun r ↦ γ ^ r) = 1 := by
          rw [mul_comm]; exact powerSeries_mk_pow_mul_one_sub_C_mul_X_eq_one γ
        calc ((1 - PowerSeries.C γ * PowerSeries.X) * ∏ η ∈ S.erase γ, (1 - PowerSeries.C η * PowerSeries.X)) *
              (PowerSeries.C (mult γ : ℂ) * (PowerSeries.C γ * PowerSeries.X * PowerSeries.mk fun r ↦ γ ^ r))
            = PowerSeries.C (mult γ : ℂ) * (PowerSeries.C γ * PowerSeries.X) *
                ((1 - PowerSeries.C γ * PowerSeries.X) * PowerSeries.mk fun r ↦ γ ^ r) *
                ∏ η ∈ S.erase γ, (1 - PowerSeries.C η * PowerSeries.X) := by ring
          _ = _ := by rw [hgeo, mul_one]
      let m := S.card
      have hD_deg : D₀.natDegree ≤ m := by
        simpa [D₀, m] using (Polynomial.natDegree_prod_le _ _).trans <|
          (Finset.sum_le_sum fun _ _ ↦ by compute_degree! : (∑ _γ ∈ S, (_ : Polynomial ℂ).natDegree) ≤ ∑ _γ ∈ S, 1).trans (by simp)
      have hH_deg : H₀.natDegree ≤ m := Polynomial.natDegree_sum_le_of_forall_le _ _ fun γ hγS ↦
        Polynomial.natDegree_mul_le.trans <| (add_le_add (by compute_degree! : (Polynomial.C (mult γ : ℂ) * (Polynomial.C γ * Polynomial.X)).natDegree ≤ 1)
          ((Polynomial.natDegree_prod_le _ _).trans
            ((Finset.sum_le_sum fun _ _ ↦ by compute_degree! :
              (∑ η ∈ S.erase γ, (1 - Polynomial.C η * Polynomial.X : Polynomial ℂ).natDegree) ≤ ∑ _η ∈ S.erase γ, 1).trans_eq
              (by simp [Finset.card_erase_of_mem hγS])))).trans_eq
          (Nat.add_sub_of_le (Finset.card_pos.mpr hS_ne))
      have hD_eval_w : D₀.eval w = 0 := by
        dsimp only [D₀]; rw [Polynomial.eval_prod]; exact Finset.prod_eq_zero hγ₀S (by simp [w, mul_inv_cancel₀ hγ₀_ne])
      have hH_eval_ne : H₀.eval w ≠ 0 := by
        dsimp only [H₀]; rw [Polynomial.eval_finsetSum, Finset.sum_eq_single γ₀]
        · simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_one]
          rw [mul_inv_cancel₀ hγ₀_ne, mul_one]
          refine mul_ne_zero (Nat.cast_ne_zero.mpr (by have := hmult_pos γ₀ hγ₀S; omega)) (Finset.prod_ne_zero_iff.mpr fun η hη h1 ↦ ?_)
          exact (Finset.mem_erase.mp hη).1 (by
            calc η = (η * w) * γ₀ := by rw [mul_assoc, inv_mul_cancel₀ hγ₀_ne, mul_one]
              _ = γ₀ := by rw [(sub_eq_zero.mp h1).symm, one_mul])
        · intro γ _ hγne
          simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_one]
          rw [Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hγne.symm, hγ₀S⟩) (by simp [w, mul_inv_cancel₀ hγ₀_ne]), mul_zero]
        · intro hmem; exact absurd hγ₀S hmem
      have hrem : ∀ N : ℕ, m ≤ N → ‖H₀.eval w‖ ≤ (∑ k ∈ Finset.range (m + 1), ‖D₀.coeff k * w ^ k‖ * (k : ℝ) * C) * ρ ^ (N + 1 - m) := by
        intro N hNm
        have hsplit : D₀.eval w * (∑ r ∈ Finset.range (N + 1), s r * w ^ r) - H₀.eval w =
            ∑ k ∈ Finset.range (m + 1), D₀.coeff k * w ^ k * ∑ r ∈ Finset.Ico (N + 1 - k) (N + 1), s r * w ^ r := by
          rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hD_deg), Finset.sum_mul]
          have hk_split : ∀ k ∈ Finset.range (m + 1),
              D₀.coeff k * w ^ k * ∑ r ∈ Finset.range (N + 1), s r * w ^ r =
                (∑ r ∈ Finset.range (N + 1 - k), D₀.coeff k * s r * w ^ (k + r)) +
                  D₀.coeff k * w ^ k * ∑ r ∈ Finset.Ico (N + 1 - k) (N + 1), s r * w ^ r := fun k hk ↦ by
            have hk_le : k ≤ m := by rw [Finset.mem_range] at hk; omega
            rw [← Finset.sum_range_add_sum_Ico (fun r ↦ s r * w ^ r) (show N + 1 - k ≤ N + 1 by omega), mul_add, Finset.mul_sum]
            congr 1; exact Finset.sum_congr rfl fun r _ ↦ by rw [pow_add]; ring
          rw [Finset.sum_congr rfl hk_split, Finset.sum_add_distrib]
          have hmain : (∑ k ∈ Finset.range (m + 1), ∑ r ∈ Finset.range (N + 1 - k), D₀.coeff k * s r * w ^ (k + r)) = H₀.eval w := by
            rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le (le_trans hH_deg hNm))]
            have hH_coeff (j : ℕ) : H₀.coeff j = ∑ k ∈ Finset.range (min (j + 1) (m + 1)), D₀.coeff k * s (j - k) := by
              have hc := congrArg (PowerSeries.coeff j) hDG
              rw [PowerSeries.coeff_mul, Polynomial.coeff_coe] at hc; simp_rw [Polynomial.coeff_coe, G, PowerSeries.coeff_mk] at hc
              rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun a b ↦ D₀.coeff a * s b) j] at hc; rw [← hc]
              exact (Finset.sum_subset (Finset.range_mono (min_le_left _ _)) fun k hk hkn ↦ by
                simp only [Finset.mem_range, not_lt, min_le_iff] at hk hkn
                rw [Polynomial.coeff_eq_zero_of_natDegree_lt (hD_deg.trans_lt (by omega : m < k)), zero_mul]).symm
            have hH_mul (j : ℕ) : H₀.coeff j * w ^ j =
                ∑ k ∈ Finset.range (min (j + 1) (m + 1)), D₀.coeff k * s (j - k) * w ^ j := by
              rw [hH_coeff j, Finset.sum_mul]
            simp_rw [hH_mul]
            rw [Finset.sum_sigma', Finset.sum_sigma']
            refine (Finset.sum_bij' (i := fun x _ ↦ ⟨x.2, x.1 - x.2⟩) (j := fun y _ ↦ ⟨y.1 + y.2, y.1⟩)
              (fun ⟨a, b⟩ hx ↦ by
                simp only [Finset.mem_sigma, Finset.mem_range, lt_min_iff, Nat.lt_succ_iff] at hx ⊢
                omega)
              (fun ⟨a, b⟩ hy ↦ by
                simp only [Finset.mem_sigma, Finset.mem_range, lt_min_iff, Nat.lt_succ_iff] at hy ⊢
                omega)
              (fun ⟨a, b⟩ hx ↦ by
                simp only [Finset.mem_sigma, Finset.mem_range, lt_min_iff, Nat.lt_succ_iff] at hx
                dsimp only; exact Sigma.ext (Nat.add_sub_of_le (by omega)) (by simp))
              (fun ⟨a, b⟩ _ ↦ Sigma.ext rfl (heq_of_eq (Nat.add_sub_cancel_left _ _)))
              (fun ⟨a, b⟩ hx ↦ by
                simp only [Finset.mem_sigma, Finset.mem_range, lt_min_iff, Nat.lt_succ_iff] at hx
                dsimp only; rw [Nat.add_sub_of_le (by omega)])).symm
          rw [hmain]; ring
        rw [← norm_neg (H₀.eval w), show -H₀.eval w = _ by simpa [hD_eval_w] using hsplit]
        refine (norm_sum_le _ _).trans <| (Finset.sum_le_sum fun k hk ↦ ?_).trans_eq (by rw [Finset.sum_mul])
        have hk_le : k ≤ m := by rw [Finset.mem_range] at hk; omega
        rw [norm_mul]
        have hsum_k : ‖∑ r ∈ Finset.Ico (N + 1 - k) (N + 1), s r * w ^ r‖ ≤ (k : ℝ) * (C * ρ ^ (N + 1 - m)) :=
          (norm_sum_le _ _).trans <|
            (Finset.sum_le_sum (g := fun _ ↦ C * ρ ^ (N + 1 - m)) fun r hr ↦ by
              rw [Finset.mem_Ico] at hr
              exact (hs_bound r (by omega)).trans
                (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hρ0 hρ_lt.le (by omega)) hC_nn)).trans_eq
              (by rw [Finset.sum_const, Nat.card_Ico, show N + 1 - (N + 1 - k) = k by omega, nsmul_eq_mul])
        exact (mul_le_mul_of_nonneg_left hsum_k (norm_nonneg _)).trans_eq (by ring)
      let M_c : ℝ := ∑ k ∈ Finset.range (m + 1), ‖D₀.coeff k * w ^ k‖ * (k : ℝ) * C
      have htend : Filter.Tendsto (fun n : ℕ ↦ M_c * ρ ^ (n + 1)) Filter.atTop (nhds 0) := by
        simpa using tendsto_const_nhds.mul ((tendsto_pow_atTop_nhds_zero_of_lt_one hρ0 hρ_lt).comp (Filter.tendsto_add_atTop_nat 1))
      have hle0 : ‖H₀.eval w‖ ≤ 0 := ge_of_tendsto htend (Filter.eventually_atTop.mpr ⟨0, fun n _ ↦ by
        simpa [M_c, show n + m + 1 - m = n + 1 by omega] using hrem (n + m) (by omega)⟩)
      exact hH_eval_ne (norm_eq_zero.mp (le_antisymm hle0 (norm_nonneg _)))
  have hprod : ∏ i : Fin (2 * TauCeti.genus Fq F), ‖α i‖ = (q : ℝ) ^ TauCeti.genus Fq F := by
    have hcoeff_P : (P.map (Int.castRingHom ℂ)).coeff (2 * TauCeti.genus Fq F) = (q : ℂ) ^ TauCeti.genus Fq F := by
      have h0 := hPfe 0 (Nat.zero_le _); simp only [pow_zero, one_mul, Nat.sub_zero, hP0, mul_one] at h0
      simp only [Polynomial.coeff_map, h0, map_pow, eq_intCast, Int.cast_natCast]; rfl
    have heq := (congrArg (fun p : Polynomial ℂ ↦ p.coeff (2 * TauCeti.genus Fq F)) hPprod).symm.trans hcoeff_P
    rw [prod_one_sub_C_mul_X_coeff_top α] at heq
    simpa [norm_prod] using congrArg norm heq
  exact norm_eq_sqrt_of_le_and_prod_eq hqpos hle hprod

section Bounds

variable {Fq F : Type*} [Field Fq] [Finite Fq] [Field F] [Algebra Fq F]
  (hF : TauCeti.IsFunctionField Fq F) (hex : IsIntegrallyClosedIn Fq F)
  {d₀ : ℕ} (hd₀ : 1 ≤ d₀) (C : ℝ)
  (hbound : ∀ r : ℕ, 1 ≤ r →
    |(zetaPlaceSum Fq F (d₀ * r) : ℝ) - ((Nat.card Fq : ℝ) ^ (d₀ * r) + 1)| ≤
      C * (Nat.card Fq : ℝ) ^ (((d₀ * r : ℕ) : ℝ) / 2))

include hF hex hd₀ C hbound

/-- **Hasse–Weil bound** from any bound along a subsequence `d₀ * r`. -/
theorem hasse_weil_of_subseq_bound :
    |(cardDegOnePlaces Fq F : ℝ) - (Nat.card Fq + 1)| ≤
      2 * (TauCeti.genus Fq F : ℝ) * Real.sqrt (Nat.card Fq) := by
  obtain ⟨P, α, hP0, _, hPfe, _, hPprod, htrace⟩ := zeta_polynomial_spec Fq F hF hex
  have hnorm := zeta_roots_norm_eq_sqrt_of_subseq_bound hP0 hPfe hPprod htrace hd₀ C hbound
  have h1 := htrace 1 le_rfl
  rw [zetaPlaceSum_one Fq F, pow_one] at h1
  have hdiff : ((cardDegOnePlaces Fq F : ℝ) - ((Nat.card Fq : ℝ) + 1) : ℂ) =
      -(∑ i : Fin (2 * TauCeti.genus Fq F), α i) := by
    have : ∑ i : Fin (2 * TauCeti.genus Fq F), α i ^ 1 =
        ∑ i : Fin (2 * TauCeti.genus Fq F), α i := by simp
    rw [this] at h1; linear_combination h1
  have hnorm_diff : |(cardDegOnePlaces Fq F : ℝ) - (Nat.card Fq + 1)| =
      ‖∑ i : Fin (2 * TauCeti.genus Fq F), α i‖ := by
    have hn := congrArg norm hdiff
    rw [norm_neg] at hn
    have hreal : ((cardDegOnePlaces Fq F : ℝ) - ((Nat.card Fq : ℝ) + 1) : ℂ) =
        (((cardDegOnePlaces Fq F : ℝ) - (Nat.card Fq + 1) : ℝ) : ℂ) := by push_cast; rfl
    rwa [hreal, Complex.norm_real, Real.norm_eq_abs] at hn
  rw [hnorm_diff]
  calc ‖∑ i : Fin (2 * TauCeti.genus Fq F), α i‖
      ≤ ∑ i : Fin (2 * TauCeti.genus Fq F), ‖α i‖ := norm_sum_le _ _
    _ = ∑ _i : Fin (2 * TauCeti.genus Fq F), Real.sqrt (Nat.card Fq) :=
        Finset.sum_congr rfl fun i _ ↦ hnorm i
    _ = 2 * (TauCeti.genus Fq F : ℝ) * Real.sqrt (Nat.card Fq) := by
        rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul, Nat.cast_mul, Nat.cast_ofNat]

/-- Packages reciprocal roots `α` with `‖α i‖ = √q` and the exact `zetaPlaceSum` trace formula
from any subsequence bound along `d₀ * r`. -/
theorem zeta_roots_with_functional_bound :
    ∃ α : Fin (2 * TauCeti.genus Fq F) → ℂ,
      (∀ i, ‖α i‖ = Real.sqrt (Nat.card Fq)) ∧
      (∀ n : ℕ, 1 ≤ n →
        (zetaPlaceSum Fq F n : ℂ) =
          (Nat.card Fq : ℂ) ^ n + 1 - ∑ i : Fin (2 * TauCeti.genus Fq F), α i ^ n) := by
  obtain ⟨P, α, hP0, _, hPfe, _, hPprod, htrace⟩ := zeta_polynomial_spec Fq F hF hex
  exact ⟨α, zeta_roots_norm_eq_sqrt_of_subseq_bound hP0 hPfe hPprod htrace hd₀ C hbound, htrace⟩

end Bounds

end HasseWeil

end Kummer.Preliminaries
