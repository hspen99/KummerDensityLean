/-
Copyright (c) 2026 Kummer Formalisation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Kummer.Section5
public import Kummer.Preliminaries.AnalyticEstimates
public import Kummer.Preliminaries.TwoDescentAndCM
import Mathlib.Analysis.Complex.ExponentialBounds
import Kummer.Schoof.ExponentBound

/-!
# Section 6: Solving the finite-field generation problem

Formalizes §6 of `p_adic_Kummer_density_v2-2.pdf`:

1. **Notation 6.3 (`yCutoff`, `prodP1`, `smallP2Part`, `truncSpanNat`, `truncSpanNatWithout`,
   `maxLargeP2`, `midP2Part`)**: Truncation at `y = (1 / 16) log p` and the split of `P₂`
   into small primes `< y`, intermediate primes `y ≤ q < q*`, and the largest prime `q*`.
2. **Small and large primes (NO external assumptions)**:
   - `lemma_6_4` (`lemma_6_4_dvd`): `B(n_y) ≪ p^(2/3)`.
   - `lemma_6_5` (`lemma_6_5_dvd`): `T(n_y) ≫ p / log log p`.
   - `prop_6_6` and `prop_6_6_of_subgroup`: `#A_{n_y} ≫ p / log log p`.
   - `lemma_6_7`: `∏_{q ∈ P₂} q ≤ √p + 1`, count and reciprocal sum bounds for `q ∈ P₂` with
     `q ≥ X ≥ 3`.
   - `prop_6_8` and `prop_6_8_of_subgroup`: `#A_{n_y k} ≫ p / log log p` (plus
     `prop_6_8_of_subgroup_and_maxP2_bound` when `q*` satisfies an external upper bound, and
     ramification-avoidance / `prop_3_4` bridges).
3. **Schoof's bound and main finite-field generation results (NO external assumptions)**:
   - `lemma_6_9`: `q ≪_E √p (log log p)² / log p` uniformly over `d₀ ∈ 𝔽_p^×` and `q ∈ P₂`.
   - `theorem_6_1_count`, `theorem_6_1`, `theorem_6_1_padic_dense`: full generation of
     `E_{d₀}(𝔽_p)` under `(H0)–(H3)` for non-CM `E` and `p ∤ #G`, with unramified `t₀` and
     `p`-adic dense lift `D = g(s)`.
   - `prop_6_11` and `prop_6_11_exists_unramified`: prescribing `Λ`-primary components `R ∈ G_Λ^2`.
-/

@[expose] public section

open WeierstrassCurve WeierstrassCurve.Affine Polynomial
open scoped Classical

namespace Kummer

/-! ## Section 6.1: Notation 6.3 and Elementary Product / Structure Helpers -/

section Notation63AndHelpers

/-- **Notation 6.3**: truncation threshold `y = (1 / 16) log p`. -/
noncomputable def yCutoff (p : ℕ) : ℝ :=
  (1 / 16 : ℝ) * Real.log p

/-- Product `W₁ = ∏_{r ∈ P₁} r` of primes in `P₁`. -/
noncomputable def prodP1 (P₁ : Finset ℕ) : ℕ :=
  ∏ r ∈ P₁, r

/-- Product `m_X = ∏_{q ∈ P₂, q < X} q` of small primes in `P₂`. -/
noncomputable def smallP2Part (P₂ : Finset ℕ) (X : ℝ) : ℕ :=
  ∏ q ∈ P₂.filter (fun q : ℕ ↦ (q : ℝ) < X), q

/-- **Notation 6.3**: `n_X = (∏_{r ∈ P₁} r) * (∏_{q ∈ P₂, q < X} q)`. -/
noncomputable def truncSpanNat (P₁ P₂ : Finset ℕ) (X : ℝ) : ℕ :=
  prodP1 P₁ * smallP2Part P₂ X

/-- Excluded-prime variant `n_X^Λ` omitting primes in `Λ`. -/
noncomputable def truncSpanNatWithout (P₁ P₂ Λ : Finset ℕ) (X : ℝ) : ℕ :=
  (∏ r ∈ P₁ \ Λ, r) * (∏ q ∈ (P₂.filter (fun q : ℕ ↦ (q : ℝ) < X)) \ Λ, q)

/-- Largest prime `q* = max {q ∈ P₂ : X ≤ q}`, or `1` if empty. -/
noncomputable def maxLargeP2 (P₂ : Finset ℕ) (X : ℝ) : ℕ :=
  let S := P₂.filter (fun q : ℕ ↦ X ≤ (q : ℝ))
  if h : S.Nonempty then S.max' h else 1

/-- Intermediate product `k = ∏_{q ∈ P₂, X ≤ q < q*} q` (`1` if empty). -/
noncomputable def midP2Part (P₂ : Finset ℕ) (X : ℝ) : ℕ :=
  let S := P₂.filter (fun q : ℕ ↦ X ≤ (q : ℝ))
  if h : S.Nonempty then ∏ q ∈ S.erase (S.max' h), q else 1

section PrimeProdHelpers

section PrimeSetProd

variable {S : Finset ℕ} (hS : ∀ ℓ ∈ S, ℓ.Prime)
include hS

lemma prod_primes_pos : 0 < ∏ ℓ ∈ S, ℓ :=
  Finset.prod_pos fun ℓ hℓ ↦ (hS ℓ hℓ).pos

lemma squarefree_prod_primes : Squarefree (∏ ℓ ∈ S, ℓ) :=
  Finset.squarefree_prod_of_pairwise_isCoprime
    (fun a ha b hb hab ↦ Nat.coprime_iff_isRelPrime.mp ((hS a ha).coprime_iff_not_dvd.mpr fun hd ↦
      hab ((Nat.prime_dvd_prime_iff_eq (hS a ha) (hS b hb)).mp hd)))
    fun ℓ hℓ ↦ (hS ℓ hℓ).squarefree

lemma primeFactors_prod_primes : (∏ ℓ ∈ S, ℓ).primeFactors = S :=
  Nat.primeFactors_prod hS

lemma card_divisors_prod_primes : (∏ ℓ ∈ S, ℓ).divisors.card = 2 ^ S.card := by
  let m := ∏ ℓ ∈ S, ℓ
  rw [Nat.card_divisors (prod_primes_pos hS).ne', primeFactors_prod_primes hS]
  have hfac : ∀ q ∈ S, m.factorization q + 1 = 2 := by
    intro q hq
    have hqp : q.Prime := hS q hq
    have hS' : ∀ ℓ ∈ S.erase q, ℓ.Prime := fun ℓ hℓ ↦ hS ℓ (Finset.erase_subset _ _ hℓ)
    have hndvd : ¬ q ∣ ∏ ℓ ∈ S.erase q, ℓ := fun hd ↦ by
      rw [hqp.prime.dvd_finsetProd_iff] at hd
      rcases hd with ⟨ℓ, hℓ, hqℓ⟩
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hqp (hS' ℓ hℓ)).mp hqℓ
      exact Finset.notMem_erase q S hℓ
    rw [show m = q * ∏ ℓ ∈ S.erase q, ℓ from (Finset.mul_prod_erase S _ hq).symm,
      Nat.factorization_mul hqp.ne_zero (prod_primes_pos hS').ne']
    simp [hqp.factorization_self, Nat.factorization_eq_zero_of_not_dvd hndvd]
  rw [Finset.prod_congr rfl hfac, Finset.prod_const, Finset.card_eq_sum_ones]

end PrimeSetProd

lemma prod_primes_dvd_of_subset_primeFactors {S : Finset ℕ} {N : ℕ} (_hN : 0 < N)
    (hsub : S ⊆ N.primeFactors) :
    (∏ ℓ ∈ S, ℓ) ∣ N :=
  (Finset.prod_dvd_prod_of_subset _ _ _ hsub).trans N.prod_primeFactors_dvd

lemma mainTermT_le_of_dvd {p : ℕ} {P₁ P₂ : Finset ℕ}
    (hP₁ : ∀ r ∈ P₁, r.Prime) (hP₂ : ∀ q ∈ P₂, q.Prime)
    {m n : ℕ} (_hn_pos : 0 < n) (hmn : m ∣ n) :
    mainTermT p P₁ P₂ n ≤ mainTermT p P₁ P₂ m := by
  have hsub₁ : P₁.filter (· ∣ m) ⊆ P₁.filter (· ∣ n) := fun r hr ↦
    Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hr).1, (Finset.mem_filter.mp hr).2.trans hmn⟩
  have hsub₂ : P₂.filter (· ∣ m) ⊆ P₂.filter (· ∣ n) := fun q hq ↦
    Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hq).1, (Finset.mem_filter.mp hq).2.trans hmn⟩
  have hfac₁ : ∀ r ∈ P₁.filter (· ∣ n),
      0 ≤ (1 - 1 / (r : ℝ) ^ 2) ∧ (1 - 1 / (r : ℝ) ^ 2) ≤ 1 := fun r hr ↦ by
    have hr1 : (1 : ℝ) ≤ r := by exact_mod_cast (hP₁ r (Finset.mem_filter.mp hr).1).one_le
    have hdiv : 1 / (r : ℝ) ^ 2 ≤ 1 := div_le_one_of_le₀ (by nlinarith) (by positivity)
    exact ⟨by linarith, by linarith [show (0 : ℝ) ≤ 1 / (r : ℝ) ^ 2 by positivity]⟩
  have hfac₂ : ∀ q ∈ P₂.filter (· ∣ n),
      0 ≤ (1 - 1 / (q : ℝ)) * (1 - 1 / (q : ℝ) ^ 2) ∧
        (1 - 1 / (q : ℝ)) * (1 - 1 / (q : ℝ) ^ 2) ≤ 1 := fun q hq ↦ by
    have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast (hP₂ q (Finset.mem_filter.mp hq).1).one_le
    have h1 : 1 / (q : ℝ) ≤ 1 := div_le_one_of_le₀ hq1 (by positivity)
    have h2 : 1 / (q : ℝ) ^ 2 ≤ 1 := div_le_one_of_le₀ (by nlinarith) (by positivity)
    exact ⟨mul_nonneg (by linarith) (by linarith),
      by nlinarith [show (0 : ℝ) ≤ 1 / (q : ℝ) by positivity, show (0 : ℝ) ≤ 1 / (q : ℝ) ^ 2 by positivity]⟩
  have hp1 := Finset.prod_le_prod_of_subset_of_le_one₀ hsub₁
    (fun r hr ↦ (hfac₁ r hr).1) (fun r hr _ ↦ (hfac₁ r hr).2)
  have hp2 := Finset.prod_le_prod_of_subset_of_le_one₀ hsub₂
    (fun q hq ↦ (hfac₂ q hq).1) (fun q hq _ ↦ (hfac₂ q hq).2)
  have hp1_nn : 0 ≤ ∏ r ∈ P₁.filter (· ∣ n), (1 - 1 / (r : ℝ) ^ 2) :=
    Finset.prod_nonneg fun r hr ↦ (hfac₁ r hr).1
  dsimp only [mainTermT]
  exact mul_le_mul (mul_le_mul_of_nonneg_left hp1 (by positivity)) hp2
    (Finset.prod_nonneg fun q hq ↦ (hfac₂ q hq).1) (mul_nonneg (by positivity) (hp1_nn.trans hp1))

lemma errorTermB_le_of_dvd {p : ℕ} {P₁ P₂ : Finset ℕ}
    {m n : ℕ} (_hn_pos : 0 < n) (hmn : m ∣ n) :
    errorTermB p P₁ P₂ m ≤ errorTermB p P₁ P₂ n := by
  have hsub₁ : P₁.filter (· ∣ m) ⊆ P₁.filter (· ∣ n) := fun r hr ↦
    Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hr).1, (Finset.mem_filter.mp hr).2.trans hmn⟩
  have hsub₂ : P₂.filter (· ∣ m) ⊆ P₂.filter (· ∣ n) := fun q hq ↦
    Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hq).1, (Finset.mem_filter.mp hq).2.trans hmn⟩
  have hpow : (2 : ℝ) ^ (P₁.filter (· ∣ m)).card ≤ (2 : ℝ) ^ (P₁.filter (· ∣ n)).card :=
    pow_le_pow_right₀ (by norm_num) (Finset.card_le_card hsub₁)
  have hprod : ∏ q ∈ P₂.filter (· ∣ m), (2 * (q : ℝ) + 2) ≤
      ∏ q ∈ P₂.filter (· ∣ n), (2 * (q : ℝ) + 2) :=
    Finset.prod_le_prod_of_subset_of_one_le₀ hsub₂
      (fun _ _ ↦ by positivity) (fun q _ _ ↦ by linarith [show (0 : ℝ) ≤ q by positivity])
  dsimp only [errorTermB]
  exact mul_le_mul (mul_le_mul_of_nonneg_left hpow (Real.sqrt_nonneg p)) hprod
    (Finset.prod_nonneg fun _ _ ↦ by positivity) (by positivity)

end PrimeProdHelpers

section EllipticStructureAndHasse

section EllipticCardBounds

variable (p : ℕ) [Fact p.Prime] (W : WeierstrassCurve (ZMod p)) [W.IsElliptic]

/-- Hasse bound for elliptic curves over `𝔽_p`: `#W(𝔽_p) ≤ (√p + 1)²`. -/
lemma elliptic_zmod_card_le : (Nat.card W.toAffine.Point : ℝ) ≤ (Real.sqrt p + 1) ^ 2 := by
  have htr_sq := W.frobeniusTrace_sq_le_four_mul_card
  have htr_eq := W.frobeniusTrace_eq_card_point (F := ZMod p)
  rw [Nat.card_zmod] at htr_sq htr_eq
  have htr_sqR : (W.frobeniusTrace : ℝ) ^ 2 ≤ (2 * Real.sqrt p) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by positivity)]
    exact_mod_cast htr_sq
  have htr_ge : -(2 * Real.sqrt p) ≤ (W.frobeniusTrace : ℝ) :=
    (abs_le_of_sq_le_sq' htr_sqR (by positivity)).1
  have hcardR : (Nat.card W.toAffine.Point : ℝ) = (p : ℝ) + 1 - (W.frobeniusTrace : ℝ) := by
    have htrR : (W.frobeniusTrace : ℝ) = (p : ℝ) + 1 - (Nat.card W.toAffine.Point : ℝ) := by
      exact_mod_cast htr_eq
    linarith
  nlinarith [Real.sq_sqrt (by positivity : (0 : ℝ) ≤ p)]

lemma elliptic_zmod_card_le_four_mul : (Nat.card W.toAffine.Point : ℝ) ≤ 4 * (p : ℝ) := by
  have hle := elliptic_zmod_card_le p W
  have hp1 : (1 : ℝ) ≤ Real.sqrt p := by
    simpa [Real.sqrt_one] using Real.sqrt_le_sqrt (by exact_mod_cast (Fact.out : p.Prime).one_le : (1 : ℝ) ≤ p)
  have hsq : (Real.sqrt p + 1) ^ 2 ≤ (2 * Real.sqrt p) ^ 2 := by nlinarith
  nlinarith [Real.sq_sqrt (by positivity : (0 : ℝ) ≤ p)]

end EllipticCardBounds

section EllipticP2Bound

variable {p : ℕ} [Fact p.Prime]

lemma elliptic_zmod_n1_n2_props (_hp3 : 3 ≤ p)
    (W : WeierstrassCurve (ZMod p)) [W.IsElliptic]
    {n₁ n₂ : ℕ} (hn₁ : 0 < n₁) (hdvd₁₂ : n₁ ∣ n₂)
    (e : W.toAffine.Point ≃+ ZMod n₁ × ZMod n₂) :
    let G := W.toAffine.Point
    haveI : Finite G := finite_point_of_finite W
    Nat.card G = n₁ * n₂ ∧
      AddMonoid.exponent G = n₂ ∧
      primeSetP2 G = n₁.primeFactors ∧
      (∏ q ∈ primeSetP2 G, q) ∣ n₁ ∧
      (n₁ : ℝ) ≤ Real.sqrt p + 1 ∧
      ∏ q ∈ primeSetP2 G, (q : ℝ) ≤ Real.sqrt p + 1 := by
  intro G
  have : Finite G := finite_point_of_finite W
  have hcard : Nat.card G = n₁ * n₂ := by rw [Nat.card_congr e.toEquiv, Nat.card_prod, Nat.card_zmod, Nat.card_zmod]
  have hn₂ : 0 < n₂ := Nat.pos_of_ne_zero fun h0 ↦ Nat.card_pos.ne' (by rw [hcard, h0, mul_zero])
  have hexp : AddMonoid.exponent G = n₂ := by
    rw [AddMonoid.exponent_eq_of_addEquiv e, AddMonoid.exponent_prod, ZMod.exponent, ZMod.exponent]
    exact Nat.lcm_eq_right hdvd₁₂
  have hP2_eq : primeSetP2 G = n₁.primeFactors := by
    ext ℓ
    rw [mem_primeSetP2_iff, Nat.mem_primeFactors]
    refine ⟨fun ⟨hℓ, hℓG, hdim⟩ ↦ ⟨hℓ, ?_, hn₁.ne'⟩, fun ⟨hℓ, hℓn₁, _⟩ ↦ ?_⟩
    · by_contra hnot
      have h1 := (ellMulQuot_finrank_of_structure hn₁ hdvd₁₂ e hℓ hℓG).1 hnot
      dsimp only [G] at hdim
      omega
    · have hℓG : ℓ ∣ Nat.card G := hcard ▸ dvd_mul_of_dvd_left hℓn₁ n₂
      exact ⟨hℓ, hℓG, (ellMulQuot_finrank_of_structure hn₁ hdvd₁₂ e hℓ hℓG).2 hℓn₁⟩
  have hprod_dvd : (∏ q ∈ primeSetP2 G, q) ∣ n₁ :=
    hP2_eq ▸ prod_primes_dvd_of_subset_primeFactors hn₁ Finset.Subset.rfl
  have hn₁_le : (n₁ : ℝ) ≤ Real.sqrt p + 1 := by
    have hsq : (n₁ : ℝ) ^ 2 ≤ (Nat.card G : ℝ) := by
      exact_mod_cast (by simpa [sq, hcard] using Nat.mul_le_mul_left n₁ (Nat.le_of_dvd hn₂ hdvd₁₂))
    nlinarith [hsq.trans (elliptic_zmod_card_le p W),
      show (0 : ℝ) ≤ n₁ by positivity, show (0 : ℝ) ≤ Real.sqrt p + 1 by positivity]
  have hprod_le : ∏ q ∈ primeSetP2 G, (q : ℝ) ≤ Real.sqrt p + 1 :=
    le_trans (by simpa only [Nat.cast_prod] using (Nat.cast_le (α := ℝ).mpr (Nat.le_of_dvd hn₁ hprod_dvd)))
      hn₁_le
  exact ⟨hcard, hexp, hP2_eq, hprod_dvd, hn₁_le, hprod_le⟩

lemma prod_primeSetP2_le_sqrt_add_one (hp3 : 3 ≤ p)
    (W : WeierstrassCurve (ZMod p)) [W.IsElliptic] :
    let G := W.toAffine.Point
    haveI : Finite G := finite_point_of_finite W
    ∏ q ∈ primeSetP2 G, (q : ℝ) ≤ Real.sqrt p + 1 := by
  intro G
  have : Finite G := finite_point_of_finite W
  obtain ⟨n₁, n₂, hn₁, hdvd₁₂, ⟨e⟩⟩ := elliptic_zmod_structure hp3 W
  exact (elliptic_zmod_n1_n2_props hp3 W hn₁ hdvd₁₂ e).2.2.2.2.2

end EllipticP2Bound

end EllipticStructureAndHasse

section TruncSpanProps

lemma truncSpanNat_eq_without_empty (P₁ P₂ : Finset ℕ) (X : ℝ) :
    truncSpanNat P₁ P₂ X = truncSpanNatWithout P₁ P₂ ∅ X := by
  simp [truncSpanNat, truncSpanNatWithout, prodP1, smallP2Part]

lemma truncSpanNatWithout_dvd_truncSpanNat (P₁ P₂ Λ : Finset ℕ) (X : ℝ) :
    truncSpanNatWithout P₁ P₂ Λ X ∣ truncSpanNat P₁ P₂ X :=
  mul_dvd_mul (Finset.prod_dvd_prod_of_subset _ _ _ Finset.sdiff_subset)
    (Finset.prod_dvd_prod_of_subset _ _ _ Finset.sdiff_subset)

section TruncSpanWithoutProps

variable {P₁ P₂ Λ : Finset ℕ} {X : ℝ} (hP₁ : ∀ r ∈ P₁, r.Prime) (hP₂ : ∀ q ∈ P₂, q.Prime)
include hP₁ hP₂

lemma truncSpanNatWithout_pos : 0 < truncSpanNatWithout P₁ P₂ Λ X :=
  mul_pos
    (prod_primes_pos fun r hr ↦ hP₁ r (Finset.sdiff_subset hr))
    (prod_primes_pos fun q hq ↦ hP₂ q (Finset.filter_subset _ _ (Finset.sdiff_subset hq)))

section TruncSpanWithoutDisj

variable (hdisj : Disjoint P₁ P₂)
include hdisj

lemma truncSpanNatWithout_squarefree : Squarefree (truncSpanNatWithout P₁ P₂ Λ X) := by
  have hdisjS : Disjoint (P₁ \ Λ) ((P₂.filter (fun q : ℕ ↦ (q : ℝ) < X)) \ Λ) :=
    hdisj.mono Finset.sdiff_subset (Finset.sdiff_subset.trans (Finset.filter_subset _ _))
  rw [show truncSpanNatWithout P₁ P₂ Λ X =
      ∏ ℓ ∈ (P₁ \ Λ) ∪ ((P₂.filter (fun q : ℕ ↦ (q : ℝ) < X)) \ Λ), ℓ from
    (Finset.prod_union hdisjS).symm]
  exact squarefree_prod_primes fun ℓ hℓ ↦
    (Finset.mem_union.mp hℓ).elim (fun h ↦ hP₁ ℓ (Finset.sdiff_subset h))
      (fun h ↦ hP₂ ℓ (Finset.filter_subset _ _ (Finset.sdiff_subset h)))

lemma truncSpanNatWithout_primeFactors :
    (truncSpanNatWithout P₁ P₂ Λ X).primeFactors =
      (P₁ \ Λ) ∪ ((P₂.filter (fun q : ℕ ↦ (q : ℝ) < X)) \ Λ) := by
  have hdisjS : Disjoint (P₁ \ Λ) ((P₂.filter (fun q : ℕ ↦ (q : ℝ) < X)) \ Λ) :=
    hdisj.mono Finset.sdiff_subset (Finset.sdiff_subset.trans (Finset.filter_subset _ _))
  rw [show truncSpanNatWithout P₁ P₂ Λ X =
      ∏ ℓ ∈ (P₁ \ Λ) ∪ ((P₂.filter (fun q : ℕ ↦ (q : ℝ) < X)) \ Λ), ℓ from
    (Finset.prod_union hdisjS).symm]
  exact primeFactors_prod_primes fun ℓ hℓ ↦
    (Finset.mem_union.mp hℓ).elim (fun h ↦ hP₁ ℓ (Finset.sdiff_subset h))
      (fun h ↦ hP₂ ℓ (Finset.filter_subset _ _ (Finset.sdiff_subset h)))

end TruncSpanWithoutDisj

end TruncSpanWithoutProps

section TruncSpanNoΛProps

variable {P₁ P₂ : Finset ℕ} {X : ℝ} (hP₁ : ∀ r ∈ P₁, r.Prime) (hP₂ : ∀ q ∈ P₂, q.Prime)
include hP₁ hP₂

lemma truncSpanNat_pos : 0 < truncSpanNat P₁ P₂ X :=
  truncSpanNat_eq_without_empty P₁ P₂ X ▸ truncSpanNatWithout_pos hP₁ hP₂

lemma truncSpanNat_squarefree (hdisj : Disjoint P₁ P₂) : Squarefree (truncSpanNat P₁ P₂ X) :=
  truncSpanNat_eq_without_empty P₁ P₂ X ▸ truncSpanNatWithout_squarefree hP₁ hP₂ hdisj

end TruncSpanNoΛProps

section TruncSpanCard

variable {G : Type*} [AddCommGroup G] [Finite G]

lemma truncSpanNatWithout_dvd_card
    (_hP₁ : ∀ r ∈ primeSetP1 G, r.Prime) (_hP₂ : ∀ q ∈ primeSetP2 G, q.Prime)
    (hdisj : Disjoint (primeSetP1 G) (primeSetP2 G))
    (hunion : primeSetP1 G ∪ primeSetP2 G = (Nat.card G).primeFactors)
    (Λ : Finset ℕ) (X : ℝ) :
    truncSpanNatWithout (primeSetP1 G) (primeSetP2 G) Λ X ∣ Nat.card G := by
  have hdisjS : Disjoint (primeSetP1 G \ Λ)
      (((primeSetP2 G).filter (fun q : ℕ ↦ (q : ℝ) < X)) \ Λ) :=
    hdisj.mono Finset.sdiff_subset (Finset.sdiff_subset.trans (Finset.filter_subset _ _))
  rw [show truncSpanNatWithout (primeSetP1 G) (primeSetP2 G) Λ X =
      ∏ ℓ ∈ (primeSetP1 G \ Λ) ∪ (((primeSetP2 G).filter (fun q : ℕ ↦ (q : ℝ) < X)) \ Λ), ℓ from
    (Finset.prod_union hdisjS).symm]
  refine prod_primes_dvd_of_subset_primeFactors Nat.card_pos fun ℓ hℓ ↦ hunion ▸ ?_
  exact (Finset.mem_union.mp hℓ).elim (fun h ↦ Finset.mem_union_left _ (Finset.sdiff_subset h))
    (fun h ↦ Finset.mem_union_right _ (Finset.filter_subset _ _ (Finset.sdiff_subset h)))

lemma truncSpanNat_dvd_card
    (hP₁ : ∀ r ∈ primeSetP1 G, r.Prime) (hP₂ : ∀ q ∈ primeSetP2 G, q.Prime)
    (hdisj : Disjoint (primeSetP1 G) (primeSetP2 G))
    (hunion : primeSetP1 G ∪ primeSetP2 G = (Nat.card G).primeFactors) (X : ℝ) :
    truncSpanNat (primeSetP1 G) (primeSetP2 G) X ∣ Nat.card G :=
  truncSpanNat_eq_without_empty _ _ _ ▸ truncSpanNatWithout_dvd_card hP₁ hP₂ hdisj hunion ∅ X

end TruncSpanCard

section MidP2Props

variable {P₂ : Finset ℕ} (hP₂ : ∀ q ∈ P₂, q.Prime) (X : ℝ)
include hP₂

lemma midP2Part_pos : 0 < midP2Part P₂ X := by
  dsimp only [midP2Part]
  split_ifs with h
  · exact prod_primes_pos fun q hq ↦ hP₂ q (Finset.filter_subset _ _ (Finset.erase_subset _ _ hq))
  · exact Nat.one_pos

lemma midP2Part_squarefree : Squarefree (midP2Part P₂ X) := by
  dsimp only [midP2Part]
  split_ifs with h
  · exact squarefree_prod_primes fun q hq ↦ hP₂ q (Finset.filter_subset _ _ (Finset.erase_subset _ _ hq))
  · exact squarefree_one

lemma midP2Part_primeFactors :
    (midP2Part P₂ X).primeFactors =
      if h : (P₂.filter (fun q : ℕ ↦ X ≤ (q : ℝ))).Nonempty
      then (P₂.filter (fun q : ℕ ↦ X ≤ (q : ℝ))).erase
        ((P₂.filter (fun q : ℕ ↦ X ≤ (q : ℝ))).max' h)
      else ∅ := by
  dsimp only [midP2Part]
  split_ifs with h
  · exact primeFactors_prod_primes fun q hq ↦
      hP₂ q (Finset.filter_subset _ _ (Finset.erase_subset _ _ hq))
  · exact Nat.primeFactors_one

lemma midP2Part_primeFactors_subset : (midP2Part P₂ X).primeFactors ⊆ P₂ := by
  rw [midP2Part_primeFactors hP₂ X]
  split_ifs
  · exact (Finset.erase_subset _ _).trans (Finset.filter_subset _ _)
  · exact Finset.empty_subset _

end MidP2Props

end TruncSpanProps

end Notation63AndHelpers

/-! ## Section 6.2: Ramification Avoidance and Lifting Bridges (NO external classes) -/

section RamificationAndLifting

/-- Explicit polynomial-degree upper bound on the number of `t ∈ A` at which `ϕ` can ramify
(valid whenever `oddMorphismDeg ϕ < p`). -/
noncomputable def ramificationBadBound {E : EllipticModelℤ} {Crv : HyperellipticCurveData}
    (ϕ : OddMorphismData E Crv.g) : ℕ :=
  ϕ.xDen.natDegree + (rNormFrac ϕ).num.natDegree + (ϕ.xNum.natDegree + ϕ.xDen.natDegree)

private lemma derivative_ne_zero_of_natDegree_lt_prime {p : ℕ} [Fact p.Prime]
    {f : (ZMod p)[X]} (hpos : 0 < f.natDegree) (hlt : f.natDegree < p) :
    f.derivative ≠ 0 := by
  intro h0
  have hcoeff := congrArg (fun q : (ZMod p)[X] ↦ q.coeff (f.natDegree - 1)) h0
  have hdeg_cast : ((f.natDegree - 1 : ℕ) : ZMod p) + 1 = (f.natDegree : ZMod p) := by
    rw [← Nat.cast_succ, Nat.succ_eq_add_one, Nat.sub_add_cancel hpos]
  rw [Polynomial.coeff_derivative, Polynomial.coeff_zero, Nat.sub_add_cancel hpos,
    hdeg_cast] at hcoeff
  have hnat_nz : (f.natDegree : ZMod p) ≠ 0 := fun hz ↦ by
    have := Nat.le_of_dvd hpos ((ZMod.natCast_eq_zero_iff f.natDegree p).mp hz)
    omega
  exact hnat_nz ((mul_eq_zero.mp hcoeff).resolve_left
    (Polynomial.leadingCoeff_ne_zero.mpr (Polynomial.ne_zero_of_natDegree_gt hpos)))

private lemma card_fiber_t_le_two {p : ℕ} [Fact p.Prime] {gK : Polynomial (ZMod p)}
    {d₀ : ZMod p} [Fintype (HyperellipticAffinePoint gK d₀)] (hd₀ : d₀ ≠ 0) (t₀ : ZMod p) :
    (Finset.univ.filter (fun c : HyperellipticAffinePoint gK d₀ ↦ c.t = t₀)).card ≤ 2 := by
  let S := Finset.univ.filter (fun c : HyperellipticAffinePoint gK d₀ ↦ c.t = t₀)
  rcases S.eq_empty_or_nonempty with h0 | ⟨c₀, hc₀⟩
  · simp [S, h0]
  · have ht₀ : c₀.t = t₀ := (Finset.mem_filter.mp hc₀).2
    let f : ↥S → Bool := fun c ↦ decide (c.1.w = c₀.w)
    have hf : Function.Injective f := fun ⟨c₁, hc₁⟩ ⟨c₂, hc₂⟩ hfc ↦ by
      have ht₁ : c₁.t = t₀ := (Finset.mem_filter.mp hc₁).2
      have ht₂ : c₂.t = t₀ := (Finset.mem_filter.mp hc₂).2
      have hsq₁ : c₁.w ^ 2 = c₀.w ^ 2 :=
        mul_left_cancel₀ hd₀ (c₁.eq.trans (by rw [ht₁, ← ht₀, c₀.eq]))
      have hsq₂ : c₂.w ^ 2 = c₀.w ^ 2 :=
        mul_left_cancel₀ hd₀ (c₂.eq.trans (by rw [ht₂, ← ht₀, c₀.eq]))
      have hfc' : decide (c₁.w = c₀.w) = decide (c₂.w = c₀.w) := hfc
      have hw : c₁.w = c₂.w := by
        rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq₁ with h1 | h1 <;>
          rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq₂ with h2 | h2 <;>
          simp_all
      exact Subtype.ext (HyperellipticAffinePoint.ext (ht₁.trans ht₂.symm) hw)
    simpa [Fintype.card_coe, Fintype.card_bool] using Fintype.card_le_of_injective f hf

section SingleMorphismRamification

variable {E : EllipticModelℤ} {Crv : HyperellipticCurveData}
  (ϕ : OddMorphismData E Crv.g) {p : ℕ} [Fact p.Prime] (hp : ϕ.HasGoodReductionAt p)
include hp

private lemma rNormFrac_num_map_zmod_ne_zero :
    (rNormFrac ϕ).num.map (Int.castRingHom (ZMod p)) ≠ 0 := by
  intro h0
  let R := rNormFrac ϕ
  have hm_zp : (R.m : ZMod p) ≠ 0 :=
    fun hm ↦ rNormFrac_not_dvd_m ϕ hp ((ZMod.intCast_zmod_eq_zero_iff_dvd R.m p).mp hm)
  have ha_zp : R.a₀.map (Int.castRingHom (ZMod p)) = 0 := by
    have h1 : Polynomial.C (R.m : ZMod p) * R.a₀.map (Int.castRingHom (ZMod p)) = 0 := by
      simpa [NormalizedFrac.num, Polynomial.map_mul, Polynomial.map_C] using h0
    exact (mul_eq_zero.mp h1).resolve_left (Polynomial.C_ne_zero.mpr hm_zp)
  have hdvd_a : Polynomial.C (p : ℤ) ∣ R.a₀ := by
    rw [Polynomial.C_dvd_iff_dvd_coeff]
    intro i
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    simpa using congrArg (fun q : Polynomial (ZMod p) ↦ q.coeff i) ha_zp
  exact (Fact.out : p.Prime).ne_one (Nat.isUnit_iff.mp (Int.ofNat_isUnit.mp
    (Polynomial.isPrimitive_iff_isUnit_of_C_dvd.mp R.ha₀_prim (p : ℤ) hdvd_a)))

section SingleMorphismRamificationDeg

variable (hdeg : oddMorphismDeg ϕ < p)
include hdeg

private lemma wronskian_zmod_ne_zero_of_deg_lt :
    (ϕ.xNumK (ZMod p)).derivative * ϕ.xDenK (ZMod p) -
      ϕ.xNumK (ZMod p) * (ϕ.xDenK (ZMod p)).derivative ≠ 0 := by
  let a := ϕ.xNumK (ZMod p)
  let b := ϕ.xDenK (ZMod p)
  have hcop : IsCoprime a b := hp.coprime_zmod
  have hmax_pos : 0 < max a.natDegree b.natDegree := by
    rw [hp.max_natDegree_eq]; exact hp.max_natDegree_rat_pos
  have hmax_eq : max a.natDegree b.natDegree = oddMorphismDeg ϕ := by
    have h1 := finrank_ratFunc_div_eq_max_natDegree hp.xDenK_ne_zero_zmod hcop hmax_pos
    have h2 : algebraMap (ZMod p)[X] (RatFunc (ZMod p)) a /
        algebraMap (ZMod p)[X] (RatFunc (ZMod p)) b = ϕ.xRat (ZMod p) := rfl
    rw [h2, hp.finrank_xRat_zmod_eq_rat] at h1
    exact h1.symm
  have ha_lt : a.natDegree < p := by omega
  have hb_lt : b.natDegree < p := by omega
  have ha_ne : a ≠ 0 := fun ha0 ↦ by
    rw [ha0] at hcop
    have hb0 := Polynomial.natDegree_eq_zero_of_isUnit (isCoprime_zero_left.mp hcop)
    rw [ha0, Polynomial.natDegree_zero, hb0] at hmax_pos
    omega
  intro hzero
  have heq : a.derivative * b = a * b.derivative := sub_eq_zero.mp hzero
  by_cases ha_deg : a.natDegree = 0
  · obtain ⟨x, hx⟩ := Polynomial.natDegree_eq_zero.mp ha_deg
    have ha_deriv : a.derivative = 0 := by rw [← hx, Polynomial.derivative_C]
    have hb_deriv := derivative_ne_zero_of_natDegree_lt_prime (by omega) hb_lt
    rw [ha_deriv, zero_mul] at heq
    exact mul_ne_zero ha_ne hb_deriv heq.symm
  · have ha_pos : 0 < a.natDegree := Nat.pos_of_ne_zero ha_deg
    have ha_deriv := derivative_ne_zero_of_natDegree_lt_prime ha_pos ha_lt
    have hdvd : a ∣ a.derivative := hcop.dvd_of_dvd_mul_left ⟨b.derivative, by rw [← heq, mul_comm]⟩
    have hle := Polynomial.natDegree_le_of_dvd hdvd ha_deriv
    have hlt := Polynomial.natDegree_derivative_lt ha_pos.ne'
    omega

section SingleMorphismRamificationD0

variable {d₀ : ZMod p} (hd₀ : d₀ ≠ 0)

lemma card_ramified_goodTSet_le :
    let gK := Crv.g.map (Int.castRingHom (ZMod p))
    ((goodTSet gK d₀).filter (fun t ↦
      ∃ ht : t ∈ goodTSet gK d₀, ¬ ϕ.IsUnramifiedAt hp hd₀ (chosenPoint gK d₀ ht))).card ≤
      ramificationBadBound ϕ := by
  intro gK
  let P₁ := ϕ.xDenK (ZMod p)
  let P₂ := (rNormFrac ϕ).num.map (Int.castRingHom (ZMod p))
  let P₃ := (ϕ.xNumK (ZMod p)).derivative * ϕ.xDenK (ZMod p) - ϕ.xNumK (ZMod p) * (ϕ.xDenK (ZMod p)).derivative
  have hP₁ : P₁ ≠ 0 := hp.xDenK_ne_zero_zmod
  have hP₂ : P₂ ≠ 0 := rNormFrac_num_map_zmod_ne_zero ϕ hp
  have hP₃ : P₃ ≠ 0 := wronskian_zmod_ne_zero_of_deg_lt ϕ hp hdeg
  have hsub : (goodTSet gK d₀).filter (fun t ↦
      ∃ ht : t ∈ goodTSet gK d₀, ¬ ϕ.IsUnramifiedAt hp hd₀ (chosenPoint gK d₀ ht)) ⊆
      P₁.roots.toFinset ∪ (P₂.roots.toFinset ∪ P₃.roots.toFinset) := fun t ht ↦ by
    obtain ⟨_, htA, hnot⟩ := Finset.mem_filter.mp ht
    let pt := chosenPoint gK d₀ htA; have hw₀ : pt.w ≠ 0 := chosenW_ne_zero gK d₀ htA
    simp only [Finset.mem_union, Multiset.mem_toFinset, Polynomial.mem_roots hP₁, Polynomial.mem_roots hP₂, Polynomial.mem_roots hP₃]
    by_cases hxd : P₁.eval t = 0; · exact Or.inl hxd
    · by_cases hrn : P₂.eval t = 0; · exact Or.inr (Or.inl hrn)
      · have h3 := not_not.mp ((isUnramifiedAt_iff_case1 ϕ hp hd₀ pt hw₀ hxd hrn).not.mp hnot)
        exact Or.inr (Or.inr (by simpa [P₃, pt, Polynomial.eval_sub, Polynomial.eval_mul] using h3))
  have hc1 : P₁.roots.toFinset.card ≤ ϕ.xDen.natDegree := (Multiset.toFinset_card_le _).trans ((Polynomial.card_roots' P₁).trans Polynomial.natDegree_map_le)
  have hc2 : P₂.roots.toFinset.card ≤ (rNormFrac ϕ).num.natDegree := (Multiset.toFinset_card_le _).trans ((Polynomial.card_roots' P₂).trans Polynomial.natDegree_map_le)
  have hdeg_deriv : ∀ f : (ZMod p)[X], f.derivative.natDegree ≤ f.natDegree := fun f ↦
    if hf : f.natDegree = 0 then by obtain ⟨x, hx⟩ := Polynomial.natDegree_eq_zero.mp hf; rw [← hx, Polynomial.derivative_C, Polynomial.natDegree_zero]; exact Nat.zero_le _
    else (Polynomial.natDegree_derivative_lt hf).le
  have hc3 : P₃.roots.toFinset.card ≤ ϕ.xNum.natDegree + ϕ.xDen.natDegree := by
    refine (Multiset.toFinset_card_le _).trans ((Polynomial.card_roots' P₃).trans ((Polynomial.natDegree_sub_le _ _).trans (max_le ?_ ?_)))
    · exact Polynomial.natDegree_mul_le.trans (Nat.add_le_add ((hdeg_deriv _).trans Polynomial.natDegree_map_le) Polynomial.natDegree_map_le)
    · exact Polynomial.natDegree_mul_le.trans (Nat.add_le_add Polynomial.natDegree_map_le ((hdeg_deriv _).trans Polynomial.natDegree_map_le))
  have hle := (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans (Nat.add_le_add_left (Finset.card_union_le _ _) _))
  dsimp [ramificationBadBound]; omega

lemma card_ramified_pts_le
    (S : Finset (HyperellipticAffinePoint (Crv.g.map (Int.castRingHom (ZMod p))) d₀))
    (hw : ∀ c ∈ S, c.w ≠ 0) :
    (S.filter (fun c ↦ ¬ ϕ.IsUnramifiedAt hp hd₀ c)).card ≤ 2 * ramificationBadBound ϕ := by
  let gK := Crv.g.map (Int.castRingHom (ZMod p))
  have : Finite (HyperellipticAffinePoint gK d₀) := Finite.of_equiv _ (HyperellipticAffinePoint.equivProd gK d₀).symm
  let _ : Fintype (HyperellipticAffinePoint gK d₀) := Fintype.ofFinite _
  let badT := (goodTSet gK d₀).filter (fun t ↦ ∃ ht : t ∈ goodTSet gK d₀, ¬ ϕ.IsUnramifiedAt hp hd₀ (chosenPoint gK d₀ ht))
  have hbadT_le : badT.card ≤ ramificationBadBound ϕ := card_ramified_goodTSet_le ϕ hp hdeg hd₀
  have hsub : S.filter (fun c ↦ ¬ ϕ.IsUnramifiedAt hp hd₀ c) ⊆
      badT.biUnion (fun t₀ ↦ Finset.univ.filter (fun c : HyperellipticAffinePoint gK d₀ ↦ c.t = t₀)) := fun c hc ↦ by
    obtain ⟨hcS, hnot⟩ := Finset.mem_filter.mp hc
    have hcw := hw c hcS; have hctA : c.t ∈ goodTSet gK d₀ := mem_goodTSet_iff.mpr ⟨c.w, hcw, c.eq⟩
    refine Finset.mem_biUnion.mpr ⟨c.t, Finset.mem_filter.mpr ⟨hctA, hctA, ?_⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩
    let pt := chosenPoint gK d₀ hctA; have hpt_w := chosenW_ne_zero gK d₀ hctA
    by_cases hxd : (ϕ.xDenK (ZMod p)).eval c.t = 0
    · exact (isUnramifiedAt_iff_case3 ϕ hp hd₀ pt hpt_w hxd).not.mpr ((isUnramifiedAt_iff_case3 ϕ hp hd₀ c hcw hxd).not.mp hnot)
    · by_cases hrn : ((rNormFrac ϕ).num.map (Int.castRingHom (ZMod p))).eval c.t = 0
      · exact (isUnramifiedAt_iff_case2 ϕ hp hd₀ pt hpt_w hxd hrn).not.mpr ((isUnramifiedAt_iff_case2 ϕ hp hd₀ c hcw hxd hrn).not.mp hnot)
      · exact (isUnramifiedAt_iff_case1 ϕ hp hd₀ pt hpt_w hxd hrn).not.mpr ((isUnramifiedAt_iff_case1 ϕ hp hd₀ c hcw hxd hrn).not.mp hnot)
  calc (S.filter (fun c ↦ ¬ ϕ.IsUnramifiedAt hp hd₀ c)).card
    _ ≤ (badT.biUnion (fun t₀ ↦ Finset.univ.filter (fun c : HyperellipticAffinePoint gK d₀ ↦ c.t = t₀))).card := Finset.card_le_card hsub
    _ ≤ ∑ t₀ ∈ badT, (Finset.univ.filter (fun c : HyperellipticAffinePoint gK d₀ ↦ c.t = t₀)).card := Finset.card_biUnion_le
    _ ≤ ∑ _t₀ ∈ badT, 2 := Finset.sum_le_sum fun t₀ _ ↦ card_fiber_t_le_two hd₀ t₀
    _ ≤ 2 * ramificationBadBound ϕ := by simp; omega

/-- Any subset `S ⊆ goodTSet` larger than `ramificationBadBound ϕ₁` contains a point `t₀` at which
`ϕ₁` is unramified at `chosenPoint`. -/
lemma exists_unramified_mem_of_card_gt
    (S : Finset (ZMod p)) (hSA : S ⊆ goodTSet (Crv.g.map (Int.castRingHom (ZMod p))) d₀)
    (hcard : ramificationBadBound ϕ < S.card) :
    ∃ t₀ ∈ S, ∃ ht₀ : t₀ ∈ goodTSet (Crv.g.map (Int.castRingHom (ZMod p))) d₀,
      ϕ.IsUnramifiedAt hp hd₀ (chosenPoint (Crv.g.map (Int.castRingHom (ZMod p))) d₀ ht₀) := by
  let gK := Crv.g.map (Int.castRingHom (ZMod p))
  let bad := (goodTSet gK d₀).filter (fun t ↦
    ∃ ht : t ∈ goodTSet gK d₀, ¬ ϕ.IsUnramifiedAt hp hd₀ (chosenPoint gK d₀ ht))
  have hbad_le : bad.card ≤ ramificationBadBound ϕ := card_ramified_goodTSet_le ϕ hp hdeg hd₀
  have hne : (S \ bad).Nonempty := Finset.nonempty_of_ne_empty fun hemp ↦ by
    have := Finset.card_le_card (Finset.sdiff_eq_empty_iff_subset.mp hemp)
    omega
  obtain ⟨t₀, ht₀_sdiff⟩ := hne
  obtain ⟨ht₀S, ht₀_not⟩ := Finset.mem_sdiff.mp ht₀_sdiff
  have ht₀A : t₀ ∈ goodTSet gK d₀ := hSA ht₀S
  exact ⟨t₀, ht₀S, ht₀A, by_contra fun hnot ↦ ht₀_not (Finset.mem_filter.mpr ⟨ht₀A, ht₀A, hnot⟩)⟩

/-- Any finset `S` of affine points on `C_{d₀}(𝔽_p)` with `w ≠ 0` and `#S > 2 * ramificationBadBound ϕ`
contains an unramified point. -/
lemma exists_unramified_pt_of_card_gt
    (S : Finset (HyperellipticAffinePoint (Crv.g.map (Int.castRingHom (ZMod p))) d₀))
    (hw : ∀ c ∈ S, c.w ≠ 0) (hcard : 2 * ramificationBadBound ϕ < S.card) :
    ∃ c ∈ S, ϕ.IsUnramifiedAt hp hd₀ c := by
  let bad := S.filter (fun c ↦ ¬ ϕ.IsUnramifiedAt hp hd₀ c)
  have hbad_le : bad.card ≤ 2 * ramificationBadBound ϕ := card_ramified_pts_le ϕ hp hdeg hd₀ S hw
  have hne : (S \ bad).Nonempty := Finset.nonempty_of_ne_empty fun hemp ↦ by
    have := Finset.card_le_card (Finset.sdiff_eq_empty_iff_subset.mp hemp)
    omega
  obtain ⟨c, hc⟩ := hne
  obtain ⟨hcS, hcnot⟩ := Finset.mem_sdiff.mp hc
  exact ⟨c, hcS, by_contra fun hnot ↦ hcnot (Finset.mem_filter.mpr ⟨hcS, hnot⟩)⟩

end SingleMorphismRamificationD0

end SingleMorphismRamificationDeg

end SingleMorphismRamification

/-- From `t₀ ∈ spanSquarefreeSet ... (Nat.card G)`, the images `ϕ₁(c_{t₀})` and `ϕ₂(c_{t₀})`
generate `E_{d₀}(𝔽_p)` (both as `zmultiples ⊔ zmultiples = ⊤` and `AddSubgroup.closure = ⊤`). -/
lemma span_eq_top_of_mem_spanSquarefreeSet {E : EllipticModelℤ} {Crv : HyperellipticCurveData}
    (ϕ₁ ϕ₂ : OddMorphismData E Crv.g) {p : ℕ} [Fact p.Prime]
    (hp₁ : ϕ₁.HasGoodReductionAt p) (hp₂ : ϕ₂.HasGoodReductionAt p)
    {d₀ : ZMod p} (hd₀ : d₀ ≠ 0) {t₀ : ZMod p}
    (ht₀ : t₀ ∈ spanSquarefreeSet ϕ₁ ϕ₂ hp₁ hp₂ hd₀
      (haveI : (E.toWeierstrassCurve (ZMod p)).IsElliptic := E.isElliptic_zmod hp₁.elliptic_good
       haveI : (E.twistCurve d₀).IsElliptic := isElliptic_twist_of_isElliptic E hd₀
       Nat.card (E.twistCurve d₀).toAffine.Point)) :
    haveI : (E.toWeierstrassCurve (ZMod p)).IsElliptic := E.isElliptic_zmod hp₁.elliptic_good
    haveI : (E.twistCurve d₀).IsElliptic := isElliptic_twist_of_isElliptic E hd₀
    let htA := (Finset.mem_filter.mp ht₀).1
    let ct := chosenPoint (Crv.g.map (Int.castRingHom (ZMod p))) d₀ htA
    (AddSubgroup.zmultiples (evalPointZMod ϕ₁ hp₁ hd₀ ct) ⊔
        AddSubgroup.zmultiples (evalPointZMod ϕ₂ hp₂ hd₀ ct) = ⊤) ∧
      (AddSubgroup.closure
        ({evalPointZMod ϕ₁ hp₁ hd₀ ct, evalPointZMod ϕ₂ hp₂ hd₀ ct} :
          Set (E.twistCurve d₀).toAffine.Point) = ⊤) := by
  intro htA ct
  have : (E.toWeierstrassCurve (ZMod p)).IsElliptic := E.isElliptic_zmod hp₁.elliptic_good
  have : (E.twistCurve d₀).IsElliptic := isElliptic_twist_of_isElliptic E hd₀
  have h1 := (lemma_3_9_spanSquarefree ϕ₁ ϕ₂ hp₁ hp₂ hd₀ htA).mpr ht₀
  refine ⟨h1, ?_⟩
  rwa [← Set.singleton_union, AddSubgroup.closure_union,
    ← AddSubgroup.zmultiples_eq_closure, ← AddSubgroup.zmultiples_eq_closure]

/-- Bridge from an unramified `t₀ ∈ spanSquarefreeSet ... (Nat.card G)` to simultaneous `p`-adic
lifting / dense global twists `D = g(s)` via `prop_3_4_two_morphisms_of_spanSquarefree`. -/
lemma padic_dense_lift_of_mem_spanSquarefreeSet_unramified
    {E : EllipticModelℤ} {Crv : HyperellipticCurveData}
    (ϕ₁ ϕ₂ : OddMorphismData E Crv.g) {p : ℕ} [Fact p.Prime] (hp7 : 7 ≤ p)
    (hp₁ : ϕ₁.HasGoodReductionAt p) (hp₂ : ϕ₂.HasGoodReductionAt p)
    (d : ℚ_[p]) (hd : d ≠ 0) (hdv : d.valuation = 0)
    (hp_ndvd :
      haveI : (E.toWeierstrassCurve (ZMod p)).IsElliptic := E.isElliptic_zmod hp₁.elliptic_good
      haveI : (E.twistCurve (padicUnitMod d hd hdv)).IsElliptic :=
        isElliptic_twist_of_isElliptic E (padicUnitMod_ne_zero d hd hdv)
      ¬ p ∣ Nat.card (E.twistCurve (padicUnitMod d hd hdv)).toAffine.Point)
    (t₀ : ZMod p)
    (ht₀ : t₀ ∈ spanSquarefreeSet ϕ₁ ϕ₂ hp₁ hp₂ (padicUnitMod_ne_zero d hd hdv)
      (haveI : (E.toWeierstrassCurve (ZMod p)).IsElliptic := E.isElliptic_zmod hp₁.elliptic_good
       haveI : (E.twistCurve (padicUnitMod d hd hdv)).IsElliptic :=
         isElliptic_twist_of_isElliptic E (padicUnitMod_ne_zero d hd hdv)
       Nat.card (E.twistCurve (padicUnitMod d hd hdv)).toAffine.Point))
    (hunr : ϕ₁.IsUnramifiedAt hp₁ (padicUnitMod_ne_zero d hd hdv)
      (chosenPoint (Crv.g.map (Int.castRingHom (ZMod p))) (padicUnitMod d hd hdv)
        (Finset.mem_filter.mp ht₀).1)) :
    ∃ s₀ : ℤ, (s₀ : ZMod p) = t₀ ∧
      ∀ (s : ℤ), (p : ℤ) ^ 2 ∣ s - s₀ →
        let D : ℚ := ((Crv.g.eval s : ℤ) : ℚ)
        D ≠ 0 ∧ IsSquare (d / (D : ℚ_[p])) ∧ IsPadicDenseTwist E p D := by
  have hne :
      haveI : (E.toWeierstrassCurve (ZMod p)).IsElliptic := E.isElliptic_zmod hp₁.elliptic_good
      haveI : (E.twistCurve (padicUnitMod d hd hdv)).IsElliptic :=
        isElliptic_twist_of_isElliptic E (padicUnitMod_ne_zero d hd hdv)
      Nat.card (E.twistCurve (padicUnitMod d hd hdv)).toAffine.Point ≠ p :=
    fun heq ↦ hp_ndvd (heq.symm ▸ dvd_refl p)
  exact prop_3_4_two_morphisms_of_spanSquarefree ϕ₁ ϕ₂ hp7 hp₁ hp₂ d hd hdv t₀ ht₀ hunr hne

end RamificationAndLifting

/-! ## Section 6.3: Small Primes and Large Primes (Lemmas 6.4, 6.5, 6.7; Props 6.6, 6.8; NO external classes) -/

section SmallAndLargePrimes

private lemma log_four_lt_five_thirds : Real.log 4 < 5 / 3 := by
  have hexp1 : (2.7182818283 : ℝ) < Real.exp 1 := Real.exp_one_gt_d9
  have hpow5 : (64 : ℝ) < (Real.exp 1) ^ 5 := by
    have h64 : (64 : ℝ) < (2.7182818283 : ℝ) ^ 5 := by norm_num
    exact h64.trans (pow_lt_pow_left₀ hexp1 (by norm_num) (by decide))
  have hexp5 : (Real.exp 1) ^ 5 = Real.exp (5 : ℝ) := by
    rw [← Real.exp_nat_mul]
    norm_num
  have hexp3 : Real.exp (5 : ℝ) = (Real.exp (5 / 3 : ℝ)) ^ 3 := by
    rw [← Real.exp_nat_mul]
    ring_nf
  have hlt3 : (4 : ℝ) ^ 3 < (Real.exp (5 / 3 : ℝ)) ^ 3 := by
    rw [← hexp3, ← hexp5]
    linarith
  have hlt4 : (4 : ℝ) < Real.exp (5 / 3 : ℝ) := by
    by_contra hle
    push Not at hle
    have := pow_le_pow_left₀ (Real.exp_pos _).le hle 3
    linarith
  exact (Real.log_lt_iff_lt_exp (by norm_num)).mpr hlt4

private lemma filter_primeSet_dvd_truncSpanNat {P₁ P₂ : Finset ℕ} {X : ℝ}
    (hP₁ : ∀ r ∈ P₁, r.Prime) (hP₂ : ∀ q ∈ P₂, q.Prime) (hdisj : Disjoint P₁ P₂) :
    let P₂_X := P₂.filter (fun q : ℕ ↦ (q : ℝ) < X)
    let n_X := truncSpanNat P₁ P₂ X
    P₁.filter (· ∣ n_X) = P₁ ∧ P₂.filter (· ∣ n_X) = P₂_X := by
  intro P₂_X n_X
  have hprod : n_X = ∏ ℓ ∈ P₁ ∪ P₂_X, ℓ :=
    (Finset.prod_union (hdisj.mono_right (Finset.filter_subset _ _))).symm
  constructor <;> ext q <;> simp only [Finset.mem_filter]
  · exact ⟨And.left, fun h ↦ ⟨h, hprod ▸ Finset.dvd_prod_of_mem _ (Finset.mem_union_left _ h)⟩⟩
  · refine ⟨fun ⟨hq₂, hdvd⟩ ↦ ?_, fun hq ↦
      ⟨Finset.filter_subset _ _ hq, hprod ▸ Finset.dvd_prod_of_mem _ (Finset.mem_union_right _ hq)⟩⟩
    rw [hprod] at hdvd
    rw [(hP₂ q hq₂).prime.dvd_finsetProd_iff] at hdvd
    rcases hdvd with ⟨ℓ, hℓ, hqℓ⟩
    have hℓ_p : ℓ.Prime :=
      (Finset.mem_union.mp hℓ).elim (hP₁ ℓ) (fun h ↦ hP₂ ℓ (Finset.filter_subset _ _ h))
    obtain rfl := (Nat.prime_dvd_prime_iff_eq (hP₂ q hq₂) hℓ_p).mp hqℓ
    exact (Finset.mem_union.mp hℓ).resolve_left (Finset.disjoint_right.mp hdisj hq₂)

/-- **Lemma 6.4**: `B(n_y) ≪ p^(2/3)` with a universal implied constant independent of `E, p, d₀`. -/
theorem lemma_6_4 :
    ∃ C : ℝ, 0 < C ∧
      ∀ (E : EllipticModelℤ) {p : ℕ} [Fact p.Prime], 3 ≤ p → ∀ (hpE : E.HasGoodReductionAt p),
        ∀ {d₀ : ZMod p} (hd₀ : d₀ ≠ 0),
          haveI : (E.toWeierstrassCurve (ZMod p)).IsElliptic := E.isElliptic_zmod hpE
          haveI : (E.twistCurve d₀).IsElliptic := isElliptic_twist_of_isElliptic E hd₀
          let G := (E.twistCurve d₀).toAffine.Point
          haveI : Finite G := finite_point_of_finite _
          errorTermB p (primeSetP1 G) (primeSetP2 G)
            (truncSpanNat (primeSetP1 G) (primeSetP2 G) (yCutoff p)) ≤
            C * (p : ℝ) ^ ((2 : ℝ) / 3) := by
  obtain ⟨Cτ, hCτ, hdiv_bd⟩ := divisor_count_sq_bound
  refine ⟨Cτ * (4 : ℝ) ^ ((1 : ℝ) / 16), by positivity, ?_⟩
  intro E p _ hp3 hpE d₀ hd₀ G
  have : (E.toWeierstrassCurve (ZMod p)).IsElliptic := E.isElliptic_zmod hpE
  have : (E.twistCurve d₀).IsElliptic := isElliptic_twist_of_isElliptic E hd₀
  have : Finite G := finite_point_of_finite _
  obtain ⟨_, hdisj, hunion⟩ := remark_3_6_partition E hp3 hpE hd₀
  let P₁ := primeSetP1 G; let P₂ := primeSetP2 G; let y := yCutoff p
  let P₂_y := P₂.filter (fun q : ℕ ↦ (q : ℝ) < y)
  have hP₁_p : ∀ r ∈ P₁, r.Prime := fun r hr ↦ (mem_primeSetP1_iff.mp hr).1
  have hP₂_p : ∀ q ∈ P₂, q.Prime := fun q hq ↦ (mem_primeSetP2_iff.mp hq).1
  have hP₂y_p : ∀ q ∈ P₂_y, q.Prime := fun q hq ↦ hP₂_p q (Finset.filter_subset _ _ hq)
  let W₁ := prodP1 P₁; let m_y := smallP2Part P₂ y; let n_y := truncSpanNat P₁ P₂ y
  have hdisj_y : Disjoint P₁ P₂_y := hdisj.mono_right (Finset.filter_subset _ _)
  obtain ⟨hfilt₁, hfilt₂⟩ := filter_primeSet_dvd_truncSpanNat hP₁_p hP₂_p hdisj (X := y)
  have htau_W₁ : (2 : ℝ) ^ P₁.card = (W₁.divisors.card : ℝ) := by
    exact_mod_cast (card_divisors_prod_primes hP₁_p).symm
  have htau_my : (4 : ℝ) ^ P₂_y.card = (m_y.divisors.card : ℝ) ^ 2 := by
    have h1 : m_y.divisors.card = 2 ^ P₂_y.card := card_divisors_prod_primes hP₂y_p
    rw [h1]; push_cast; rw [← pow_mul, mul_comm, pow_mul]; norm_num
  have hprod_my : ∏ q ∈ P₂_y, (2 * (q : ℝ) + 2) ≤ (m_y.divisors.card : ℝ) ^ 2 * (m_y : ℝ) := by
    have hterm : ∏ q ∈ P₂_y, (2 * (q : ℝ) + 2) ≤ ∏ q ∈ P₂_y, (4 : ℝ) * (q : ℝ) :=
      Finset.prod_le_prod₀ (fun _ _ ↦ by positivity) fun q hq ↦ by
        have : (2 : ℝ) ≤ q := by exact_mod_cast (hP₂y_p q hq).two_le
        linarith
    refine hterm.trans_eq ?_
    rw [Finset.prod_mul_distrib, Finset.prod_const, htau_my]; dsimp only [m_y, smallP2Part, P₂_y]; push_cast; rfl
  have htau_sq : (W₁.divisors.card : ℝ) * (m_y.divisors.card : ℝ) ^ 2 ≤ ((Nat.card G).divisors.card : ℝ) ^ 2 := by
    have hW₁_ge1 : (1 : ℝ) ≤ W₁.divisors.card := by
      exact_mod_cast Finset.card_pos.mpr ⟨1, Nat.one_mem_divisors.mpr (prod_primes_pos hP₁_p).ne'⟩
    have hny_card : n_y.divisors.card = W₁.divisors.card * m_y.divisors.card := by
      rw [show n_y = ∏ ℓ ∈ P₁ ∪ P₂_y, ℓ from (Finset.prod_union hdisj_y).symm,
        card_divisors_prod_primes (fun ℓ hℓ ↦ (Finset.mem_union.mp hℓ).elim (hP₁_p ℓ) (hP₂y_p ℓ)),
        Finset.card_union_of_disjoint hdisj_y, pow_add]
      dsimp only [W₁, m_y, prodP1, smallP2Part, P₂_y]
      rw [card_divisors_prod_primes hP₁_p, card_divisors_prod_primes hP₂y_p]
    have hny_le_G : (W₁.divisors.card : ℝ) * (m_y.divisors.card : ℝ) ≤ ((Nat.card G).divisors.card : ℝ) := by
      exact_mod_cast hny_card ▸ Finset.card_le_card
        (Nat.divisors_subset_of_dvd Nat.card_pos.ne' (truncSpanNat_dvd_card hP₁_p hP₂_p hdisj hunion y))
    have hsq2 := pow_le_pow_left₀ (by positivity) hny_le_G 2
    nlinarith [show (0 : ℝ) ≤ m_y.divisors.card by positivity]
  have hp_pos : (0 : ℝ) < p := by positivity
  have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast (by omega : 1 ≤ p)
  have hG_div : ((Nat.card G).divisors.card : ℝ) ^ 2 ≤ Cτ * (4 : ℝ) ^ ((1 : ℝ) / 16) * (p : ℝ) ^ ((1 : ℝ) / 16) := by
    have hrpow := Real.rpow_le_rpow (by positivity) (elliptic_zmod_card_le_four_mul p (E.twistCurve d₀)) (by norm_num : (0 : ℝ) ≤ 1 / 16)
    rw [Real.mul_rpow (by norm_num) (by positivity)] at hrpow
    nlinarith [hdiv_bd (Nat.card G) Nat.card_pos, hCτ]
  have hmy_le : (m_y : ℝ) ≤ (p : ℝ) ^ (Real.log 4 / 16) := by
    have hsub : P₂_y ⊆ Nat.primesLE ⌊y⌋₊ := fun q hq ↦ Nat.mem_primesLE.mpr ⟨Nat.le_floor (Finset.mem_filter.mp hq).2.le, hP₂y_p q hq⟩
    have hprim := (Finset.prod_le_prod_of_subset_of_one_le₀ hsub (fun _ _ ↦ by positivity)
      fun ℓ hℓ _ ↦ by exact_mod_cast (Nat.mem_primesLE.mp hℓ).2.one_le).trans
        (primorial_prod_le_four_pow y (mul_nonneg (by positivity) (Real.log_nonneg hp1)))
    have h4y_eq : (4 : ℝ) ^ y = (p : ℝ) ^ (Real.log 4 / 16) := by
      rw [Real.rpow_def_of_pos (by norm_num), Real.rpow_def_of_pos hp_pos]; congr 1; dsimp only [y, yCutoff]; ring
    have hm_y_cast : (m_y : ℝ) = ∏ q ∈ P₂_y, (q : ℝ) := by
      dsimp only [m_y, smallP2Part, P₂_y]; push_cast; rfl
    exact hm_y_cast.symm ▸ hprim.trans_eq h4y_eq
  have hexp_le : (p : ℝ) ^ ((1 : ℝ) / 2) * (p : ℝ) ^ ((1 : ℝ) / 16) * (p : ℝ) ^ (Real.log 4 / 16) ≤ (p : ℝ) ^ ((2 : ℝ) / 3) := by
    rw [← Real.rpow_add hp_pos, ← Real.rpow_add hp_pos]
    exact Real.rpow_le_rpow_of_exponent_le hp1 (by linarith [log_four_lt_five_thirds])
  have hB_eq : errorTermB p P₁ P₂ n_y = Real.sqrt p * (2 : ℝ) ^ P₁.card * ∏ q ∈ P₂_y, (2 * (q : ℝ) + 2) := by
    dsimp only [errorTermB]; rw [hfilt₁, hfilt₂]
  rw [hB_eq, htau_W₁]
  calc Real.sqrt p * (W₁.divisors.card : ℝ) * ∏ q ∈ P₂_y, (2 * (q : ℝ) + 2)
    _ ≤ Real.sqrt p * ((W₁.divisors.card : ℝ) * ((m_y.divisors.card : ℝ) ^ 2 * (m_y : ℝ))) := by
        rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hprod_my (by positivity)) (Real.sqrt_nonneg _)
    _ = Real.sqrt p * ((W₁.divisors.card : ℝ) * (m_y.divisors.card : ℝ) ^ 2) * (m_y : ℝ) := by ring
    _ ≤ Real.sqrt p * (Cτ * (4 : ℝ) ^ ((1 : ℝ) / 16) * (p : ℝ) ^ ((1 : ℝ) / 16)) * (p : ℝ) ^ (Real.log 4 / 16) :=
        mul_le_mul (mul_le_mul_of_nonneg_left (htau_sq.trans hG_div) (Real.sqrt_nonneg _)) hmy_le (by positivity) (by positivity)
    _ = Cτ * (4 : ℝ) ^ ((1 : ℝ) / 16) * ((p : ℝ) ^ ((1 : ℝ) / 2) * (p : ℝ) ^ ((1 : ℝ) / 16) * (p : ℝ) ^ (Real.log 4 / 16)) := by
        rw [Real.sqrt_eq_rpow]; ring
    _ ≤ Cτ * (4 : ℝ) ^ ((1 : ℝ) / 16) * (p : ℝ) ^ ((2 : ℝ) / 3) := mul_le_mul_of_nonneg_left hexp_le (by positivity)

/-- Monotonic divisor version of **Lemma 6.4**: `B(m) ≪ p^(2/3)` for any `0 < m` with `m ∣ n_y`. -/
lemma lemma_6_4_dvd :
    ∃ C : ℝ, 0 < C ∧
      ∀ (E : EllipticModelℤ) {p : ℕ} [Fact p.Prime], 3 ≤ p → ∀ (hpE : E.HasGoodReductionAt p),
        ∀ {d₀ : ZMod p} (hd₀ : d₀ ≠ 0),
          haveI : (E.toWeierstrassCurve (ZMod p)).IsElliptic := E.isElliptic_zmod hpE
          haveI : (E.twistCurve d₀).IsElliptic := isElliptic_twist_of_isElliptic E hd₀
          let G := (E.twistCurve d₀).toAffine.Point
          haveI : Finite G := finite_point_of_finite _
          ∀ m : ℕ, 0 < m → m ∣ truncSpanNat (primeSetP1 G) (primeSetP2 G) (yCutoff p) →
            errorTermB p (primeSetP1 G) (primeSetP2 G) m ≤ C * (p : ℝ) ^ ((2 : ℝ) / 3) := by
  obtain ⟨C, hC, h64⟩ := lemma_6_4
  refine ⟨C, hC, ?_⟩
  intro E p _ hp3 hpE d₀ hd₀ G m _ hm_dvd
  have : (E.toWeierstrassCurve (ZMod p)).IsElliptic := E.isElliptic_zmod hpE
  have : (E.twistCurve d₀).IsElliptic := isElliptic_twist_of_isElliptic E hd₀
  have : Finite G := finite_point_of_finite _
  have hny_pos := truncSpanNat_pos (P₁ := primeSetP1 G) (P₂ := primeSetP2 G) (X := yCutoff p)
    (fun r hr ↦ (mem_primeSetP1_iff.mp hr).1) (fun q hq ↦ (mem_primeSetP2_iff.mp hq).1)
  exact (errorTermB_le_of_dvd hny_pos hm_dvd).trans (h64 E hp3 hpE hd₀)

private lemma log_three_gt_one : (1 : ℝ) < Real.log 3 := by
  rw [Real.lt_log_iff_exp_lt (by norm_num)]
  exact Real.exp_one_lt_d9.trans (by norm_num)

private lemma log_log_three_pos : 0 < Real.log (Real.log 3) :=
  Real.log_pos log_three_gt_one

private lemma log_log_ge_of_three_le {p : ℕ} (hp3 : 3 ≤ p) :
    Real.log (Real.log 3) ≤ Real.log (Real.log p) ∧ 0 < Real.log (Real.log p) := by
  have h := Real.log_le_log (by linarith [log_three_gt_one])
    (Real.log_le_log (by norm_num) (by exact_mod_cast hp3 : (3 : ℝ) ≤ p))
  exact ⟨h, log_log_three_pos.trans_le h⟩

private lemma le_rpow_inv_of_pow_le {K x : ℝ} (hK : 0 ≤ K) {n : ℕ} (hn : n ≠ 0)
    (h : K ^ n ≤ x) : K ≤ x ^ ((1 : ℝ) / n) := by
  have h1 := Real.rpow_le_rpow (pow_nonneg hK n) h (by positivity : (0 : ℝ) ≤ 1 / n)
  rwa [← Real.rpow_natCast K n, ← Real.rpow_mul hK, mul_one_div_cancel (Nat.cast_ne_zero.mpr hn),
    Real.rpow_one] at h1

private lemma log_sqrt_add_one_le {p : ℕ} (hp4 : 4 ≤ p) :
    Real.log (Real.sqrt p + 1) ≤ Real.log p := by
  have hp_ge4 : (4 : ℝ) ≤ p := by exact_mod_cast hp4
  have hsqrt2 : (2 : ℝ) ≤ Real.sqrt p := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
    exact Real.sqrt_le_sqrt (by linarith)
  have hp_eq : (p : ℝ) = Real.sqrt p * Real.sqrt p := (Real.mul_self_sqrt (by positivity)).symm
  exact Real.log_le_log (by positivity) (by nlinarith)

private lemma coprime_quot_bot_of_h3 {H : HypothesesH0ToH2} (h3 : HypothesisH3 H)
    {p : ℕ} [Fact p.Prime] {G : Type*} [AddCommGroup G]
    (hp_ndvd : ¬ p ∣ Nat.card G) :
    Nat.Coprime (Nat.card (G ⧸ (⊥ : AddSubgroup G))) (p * H.c_ker) := by
  rw [show H.c_ker = 1 from h3, mul_one, ← AddSubgroup.index_eq_card, AddSubgroup.index_bot]
  exact ((Fact.out : p.Prime).coprime_iff_not_dvd.mpr hp_ndvd).symm

private lemma coprime_of_primeFactors_subset {a b c : ℕ} (ha : a ≠ 0)
    (hsub : a.primeFactors ⊆ c.primeFactors) (hcb : Nat.Coprime c b) :
    Nat.Coprime a b :=
  Nat.coprime_of_dvd fun _ℓ hℓ hℓa hℓb ↦
    hℓ.not_dvd_one (hcb.gcd_eq_one ▸ Nat.dvd_gcd
      (Nat.dvd_of_mem_primeFactors (hsub (Nat.mem_primeFactors.mpr ⟨hℓ, hℓa, ha⟩))) hℓb)

/-- **Lemma 6.5**: `T(n_y) ≫ p / log log p` with a universal implied constant independent of `E, p, d₀`. -/
theorem lemma_6_5 :
    ∃ c : ℝ, 0 < c ∧
      ∀ (E : EllipticModelℤ) {p : ℕ} [Fact p.Prime], 3 ≤ p → ∀ (hpE : E.HasGoodReductionAt p),
        ∀ {d₀ : ZMod p} (hd₀ : d₀ ≠ 0),
          haveI : (E.toWeierstrassCurve (ZMod p)).IsElliptic := E.isElliptic_zmod hpE
          haveI : (E.twistCurve d₀).IsElliptic := isElliptic_twist_of_isElliptic E hd₀
          let G := (E.twistCurve d₀).toAffine.Point
          haveI : Finite G := finite_point_of_finite _
          c * (p : ℝ) / Real.log (Real.log p) ≤
            mainTermT p (primeSetP1 G) (primeSetP2 G)
              (truncSpanNat (primeSetP1 G) (primeSetP2 G) (yCutoff p)) := by
  obtain ⟨c₁, hc₁, hmert⟩ := mertens_prod_lower_bound_primesBelow
  refine ⟨min (c₁ / 4) (Real.log (Real.log 3) / 4),
    lt_min (by positivity) (div_pos log_log_three_pos (by norm_num)), ?_⟩
  intro E p _ hp3 hpE d₀ hd₀ G
  have : (E.toWeierstrassCurve (ZMod p)).IsElliptic := E.isElliptic_zmod hpE
  have : (E.twistCurve d₀).IsElliptic := isElliptic_twist_of_isElliptic E hd₀
  have : Finite G := finite_point_of_finite _
  obtain ⟨_, hdisj, _⟩ := remark_3_6_partition E hp3 hpE hd₀
  let P₁ := primeSetP1 G; let P₂ := primeSetP2 G; let y := yCutoff p
  let P₂_y := P₂.filter (fun q : ℕ ↦ (q : ℝ) < y); let n_y := truncSpanNat P₁ P₂ y
  have hP₁_p : ∀ r ∈ P₁, r.Prime := fun r hr ↦ (mem_primeSetP1_iff.mp hr).1
  have hP₂_p : ∀ q ∈ P₂, q.Prime := fun q hq ↦ (mem_primeSetP2_iff.mp hq).1
  have hP₂y_p : ∀ q ∈ P₂_y, q.Prime := fun q hq ↦ hP₂_p q (Finset.filter_subset _ _ hq)
  have hdisj_y : Disjoint P₁ P₂_y := hdisj.mono_right (Finset.filter_subset _ _)
  obtain ⟨hfilt₁, hfilt₂⟩ := filter_primeSet_dvd_truncSpanNat hP₁_p hP₂_p hdisj (X := y)
  have hsq_half : (1 / 2 : ℝ) < ∏ ℓ ∈ P₁ ∪ P₂_y, (1 - (ℓ : ℝ)⁻¹ ^ 2) :=
    prod_one_sub_inv_sq_ge_half fun ℓ hℓ ↦ (Finset.mem_union.mp hℓ).elim (hP₁_p ℓ) (hP₂y_p ℓ)
  have hT_eq : mainTermT p P₁ P₂ n_y = (p : ℝ) / 2 * (∏ ℓ ∈ P₁ ∪ P₂_y, (1 - (ℓ : ℝ)⁻¹ ^ 2)) * ∏ q ∈ P₂_y, (1 - (q : ℝ)⁻¹) := by
    dsimp only [mainTermT]; rw [hfilt₁, hfilt₂]; simp only [one_div, inv_pow, Finset.prod_mul_distrib, Finset.prod_union hdisj_y]; ring
  have hprod₂_nonneg : 0 ≤ ∏ q ∈ P₂_y, (1 - (q : ℝ)⁻¹) := Finset.prod_nonneg fun q _ ↦ sub_nonneg.mpr (Nat.cast_inv_le_one q)
  have hT_ge : (p : ℝ) / 4 * (∏ q ∈ P₂_y, (1 - (q : ℝ)⁻¹)) ≤ mainTermT p P₁ P₂ n_y := by
    rw [hT_eq]
    have hp0 : (0 : ℝ) ≤ (p : ℝ) / 2 := by positivity
    exact mul_le_mul_of_nonneg_right (by nlinarith) hprod₂_nonneg
  have hlogp_gt1 : (1 : ℝ) < Real.log p := log_three_gt_one.trans_le (Real.log_le_log (by norm_num) (by exact_mod_cast hp3))
  obtain ⟨hllp_ge, _⟩ := log_log_ge_of_three_le hp3
  by_cases hy2 : 2 ≤ y
  · have hsub_pb : P₂_y ⊆ (Nat.primesBelow ⌈y⌉₊).filter (· ∉ (∅ : Finset ℕ)) := fun q hq ↦ by
      rw [Finset.mem_filter, Nat.mem_primesBelow, Nat.lt_ceil]; exact ⟨⟨(Finset.mem_filter.mp hq).2, hP₂y_p q hq⟩, Finset.notMem_empty _⟩
    have hm_lb : c₁ / Real.log y ≤ ∏ q ∈ P₂_y, (1 - (q : ℝ)⁻¹) := (hmert ∅ y hy2).trans
      (Finset.prod_le_prod_of_subset_of_le_one₀ hsub_pb (fun q _ ↦ sub_nonneg.mpr (Nat.cast_inv_le_one q))
        fun _ _ _ ↦ sub_le_self (1 : ℝ) (by positivity))
    have hdiv_le : c₁ / Real.log (Real.log p) ≤ c₁ / Real.log y :=
      div_le_div_of_nonneg_left hc₁.le (Real.log_pos (by linarith)) (Real.log_le_log (by linarith) (by dsimp only [y, yCutoff]; linarith))
    calc min (c₁ / 4) (Real.log (Real.log 3) / 4) * (p : ℝ) / Real.log (Real.log p)
      _ ≤ (c₁ / 4) * (p : ℝ) / Real.log (Real.log p) := by gcongr; exact min_le_left _ _
      _ = (p : ℝ) / 4 * (c₁ / Real.log (Real.log p)) := by ring
      _ ≤ (p : ℝ) / 4 * (∏ q ∈ P₂_y, (1 - (q : ℝ)⁻¹)) := mul_le_mul_of_nonneg_left (hdiv_le.trans hm_lb) (by positivity)
      _ ≤ mainTermT p P₁ P₂ n_y := hT_ge
  · push Not at hy2
    have hP₂y_emp : P₂_y = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun q hq ↦ by
      have hq2 : (2 : ℝ) ≤ q := by exact_mod_cast (hP₂y_p q hq).two_le
      linarith [(Finset.mem_filter.mp hq).2]
    calc min (c₁ / 4) (Real.log (Real.log 3) / 4) * (p : ℝ) / Real.log (Real.log p)
      _ ≤ (Real.log (Real.log 3) / 4) * (p : ℝ) / Real.log (Real.log p) := by gcongr; exact min_le_right _ _
      _ ≤ (Real.log (Real.log 3) / 4) * (p : ℝ) / Real.log (Real.log 3) :=
          div_le_div_of_nonneg_left (mul_nonneg (div_nonneg log_log_three_pos.le (by norm_num)) (Nat.cast_nonneg p)) log_log_three_pos hllp_ge
      _ = (p : ℝ) / 4 := by field_simp [log_log_three_pos.ne']
      _ ≤ mainTermT p P₁ P₂ n_y := by simpa [hP₂y_emp] using hT_ge

/-- Monotonic divisor version of **Lemma 6.5**: `c p / log log p ≤ T(m)` for any `0 < m ∣ n_y`. -/
lemma lemma_6_5_dvd :
    ∃ c : ℝ, 0 < c ∧
      ∀ (E : EllipticModelℤ) {p : ℕ} [Fact p.Prime], 3 ≤ p → ∀ (hpE : E.HasGoodReductionAt p),
        ∀ {d₀ : ZMod p} (hd₀ : d₀ ≠ 0),
          haveI : (E.toWeierstrassCurve (ZMod p)).IsElliptic := E.isElliptic_zmod hpE
          haveI : (E.twistCurve d₀).IsElliptic := isElliptic_twist_of_isElliptic E hd₀
          let G := (E.twistCurve d₀).toAffine.Point
          haveI : Finite G := finite_point_of_finite _
          ∀ m : ℕ, 0 < m → m ∣ truncSpanNat (primeSetP1 G) (primeSetP2 G) (yCutoff p) →
            c * (p : ℝ) / Real.log (Real.log p) ≤ mainTermT p (primeSetP1 G) (primeSetP2 G) m := by
  obtain ⟨c, hc, h65⟩ := lemma_6_5
  refine ⟨c, hc, ?_⟩
  intro E p _ hp3 hpE d₀ hd₀ G m _ hm_dvd
  have : (E.toWeierstrassCurve (ZMod p)).IsElliptic := E.isElliptic_zmod hpE
  have : (E.twistCurve d₀).IsElliptic := isElliptic_twist_of_isElliptic E hd₀
  have : Finite G := finite_point_of_finite _
  have hP₁ : ∀ r ∈ primeSetP1 G, r.Prime := fun r hr ↦ (mem_primeSetP1_iff.mp hr).1
  have hP₂ : ∀ q ∈ primeSetP2 G, q.Prime := fun q hq ↦ (mem_primeSetP2_iff.mp hq).1
  exact (h65 E hp3 hpE hd₀).trans (mainTermT_le_of_dvd hP₁ hP₂ (truncSpanNat_pos hP₁ hP₂) hm_dvd)

private lemma threshold_rpow_2_3_le_div_log_log {C A : ℝ} (hC : 0 < C) (hA : 0 < A) :
    ∃ P₀ : ℕ, 3 ≤ P₀ ∧ ∀ p : ℕ, P₀ ≤ p →
      C * (p : ℝ) ^ ((2 : ℝ) / 3) ≤ A * (p : ℝ) / Real.log (Real.log p) := by
  let K : ℝ := 6 * C / A
  let P₀ : ℕ := max 3 (Nat.ceil (max 1 (K ^ 6)))
  refine ⟨P₀, le_max_left _ _, fun p hp ↦ ?_⟩
  have hp3 : 3 ≤ p := (le_max_left _ _).trans hp
  have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast (by omega : 1 ≤ p)
  have hp_pos : (0 : ℝ) < p := by positivity
  have hp_rpow : K ≤ (p : ℝ) ^ ((1 : ℝ) / 6) := by
    have hpK6 : K ^ 6 ≤ (p : ℝ) :=
      (le_max_right (1 : ℝ) _).trans ((Nat.le_ceil _).trans (by exact_mod_cast (le_max_right 3 _).trans hp))
    simpa using le_rpow_inv_of_pow_le (by positivity) (by norm_num : (6 : ℕ) ≠ 0) hpK6
  have hlogp_pos : 0 < Real.log p := Real.log_pos (by exact_mod_cast (by omega : 1 < p))
  have hllp_le_logp : Real.log (Real.log p) ≤ Real.log p := by simpa using Real.log_le_rpow_div hlogp_pos.le (by norm_num : (0 : ℝ) < 1)
  have hlogp_le : Real.log p ≤ 6 * (p : ℝ) ^ ((1 : ℝ) / 6) := by linarith [Real.log_le_rpow_div hp_pos.le (by norm_num : (0 : ℝ) < 1 / 6)]
  have hllp_le : Real.log (Real.log p) ≤ (A / C) * (p : ℝ) ^ ((1 : ℝ) / 3) := calc
    Real.log (Real.log p) ≤ 6 * (p : ℝ) ^ ((1 : ℝ) / 6) := hllp_le_logp.trans hlogp_le
    _ = (A / C) * (K * (p : ℝ) ^ ((1 : ℝ) / 6)) := by dsimp [K]; field_simp [hA.ne', hC.ne']
    _ ≤ (A / C) * ((p : ℝ) ^ ((1 : ℝ) / 6) * (p : ℝ) ^ ((1 : ℝ) / 6)) := by gcongr
    _ = (A / C) * (p : ℝ) ^ ((1 : ℝ) / 3) := by rw [← Real.rpow_add hp_pos]; congr 2; norm_num
  rw [le_div_iff₀ (log_log_ge_of_three_le hp3).2]
  calc C * (p : ℝ) ^ ((2 : ℝ) / 3) * Real.log (Real.log p)
    _ ≤ C * (p : ℝ) ^ ((2 : ℝ) / 3) * ((A / C) * (p : ℝ) ^ ((1 : ℝ) / 3)) := by gcongr
    _ = A * ((p : ℝ) ^ ((2 : ℝ) / 3) * (p : ℝ) ^ ((1 : ℝ) / 3)) := by field_simp [hC.ne']
    _ = A * (p : ℝ) := by rw [← Real.rpow_add hp_pos]; norm_num

section Prop66

variable (H : HypothesesH0ToH2)

/-- **Proposition 6.6 (general `(H0)-(H2)` + subgroup `U`, half-`T(m)` form, NO external classes)**:
for any `0 < m ∣ n_y` coprime to `#U` (and `#(G/U)` coprime to `p * H.c_ker`), `#A_m ≥ (1/2) T(m)`
for `p ≥ P₀(H.C.genus, H.P₀)`. -/
theorem prop_6_6_of_subgroup_half_mainTerm :
    ∃ P₀ : ℕ, H.P₀ ≤ P₀ ∧ 3 ≤ P₀ ∧
      ∀ {p : ℕ} [Fact p.Prime] (_hp : P₀ ≤ p) (hp₀ : H.P₀ ≤ p) {d₀ : ZMod p} (hd₀ : d₀ ≠ 0)
        (U : AddSubgroup (H.E.twistCurve d₀).toAffine.Point)
        (m : ℕ), 0 < m →
        (let G := (H.E.twistCurve d₀).toAffine.Point
         haveI : Finite G := finite_point_of_finite _
         m ∣ truncSpanNat (primeSetP1 G) (primeSetP2 G) (yCutoff p)) →
        Nat.Coprime m (Nat.card U) →
        Nat.Coprime (Nat.card ((H.E.twistCurve d₀).toAffine.Point ⧸ U)) (p * H.c_ker) →
        let hp₁ := H.good₁ p hp₀ Fact.out
        let hp₂ := H.good₂ p hp₀ Fact.out
        let G := (H.E.twistCurve d₀).toAffine.Point
        haveI : Finite G := finite_point_of_finite _
        (1 / 2 : ℝ) * mainTermT p (primeSetP1 G) (primeSetP2 G) m ≤
          ((spanSquarefreeSet H.ϕ₁ H.ϕ₂ hp₁ hp₂ hd₀ m).card : ℝ) := by
  obtain ⟨C₄, hC₄, h64_dvd⟩ := lemma_6_4_dvd; obtain ⟨c₅, hc₅, h65_dvd⟩ := lemma_6_5_dvd
  let C₅₃ : ℝ := 10 * (H.C.genus : ℝ) + 7; have hC₅₃ : 0 < C₅₃ := by positivity
  obtain ⟨P₀', _, hthresh⟩ := threshold_rpow_2_3_le_div_log_log (mul_pos hC₅₃ hC₄) (half_pos hc₅)
  refine ⟨max H.P₀ (max 3 P₀'), le_max_left _ _, (le_max_left 3 _).trans (le_max_right _ _), ?_⟩
  intro p _ hp hp₀ d₀ hd₀ U m hm_pos hm_dvd hUm hcop hp₁ hp₂ G
  have : Finite G := finite_point_of_finite _
  have hp3 : 3 ≤ p := ((le_max_left 3 _).trans (le_max_right _ _)).trans hp
  have hpP₀' : P₀' ≤ p := ((le_max_right 3 _).trans (le_max_right _ _)).trans hp
  obtain ⟨_, hdisj, hunion⟩ := remark_3_6_partition H.E hp3 hp₁.elliptic_good hd₀
  have hP₁ : ∀ r ∈ primeSetP1 G, r.Prime := fun r hr ↦ (mem_primeSetP1_iff.mp hr).1
  have hP₂ : ∀ q ∈ primeSetP2 G, q.Prime := fun q hq ↦ (mem_primeSetP2_iff.mp hq).1
  have hm_sq := (truncSpanNat_squarefree hP₁ hP₂ hdisj).squarefree_of_dvd hm_dvd
  have hm_G := hm_dvd.trans (truncSpanNat_dvd_card hP₁ hP₂ hdisj hunion (yCutoff p))
  have herr := (abs_sub_le_iff.mp (prop_5_3_empty_explicit H hp₀ hd₀ U m hm_pos hm_sq hm_G hUm hcop)).2
  have hB := h64_dvd H.E hp3 hp₁.elliptic_good hd₀ m hm_pos hm_dvd
  have hT := h65_dvd H.E hp3 hp₁.elliptic_good hd₀ m hm_pos hm_dvd
  have herr' : C₅₃ * errorTermB p (primeSetP1 G) (primeSetP2 G) m ≤ (1 / 2 : ℝ) * mainTermT p (primeSetP1 G) (primeSetP2 G) m :=
    calc C₅₃ * errorTermB p (primeSetP1 G) (primeSetP2 G) m
      _ ≤ (C₅₃ * C₄) * (p : ℝ) ^ ((2 : ℝ) / 3) := by nlinarith [mul_le_mul_of_nonneg_left hB hC₅₃.le]
      _ ≤ (c₅ / 2) * (p : ℝ) / Real.log (Real.log p) := hthresh p hpP₀'
      _ = (1 / 2 : ℝ) * (c₅ * (p : ℝ) / Real.log (Real.log p)) := by ring
      _ ≤ (1 / 2 : ℝ) * mainTermT p (primeSetP1 G) (primeSetP2 G) m := by gcongr
  dsimp only [C₅₃] at herr'; linarith

/-- **Proposition 6.6 (general `(H0)-(H2)` + subgroup `U` form, NO external classes)**. -/
theorem prop_6_6_of_subgroup :
    ∃ c : ℝ, 0 < c ∧ ∃ P₀ : ℕ, H.P₀ ≤ P₀ ∧ 3 ≤ P₀ ∧
      ∀ {p : ℕ} [Fact p.Prime] (_hp : P₀ ≤ p) (hp₀ : H.P₀ ≤ p) {d₀ : ZMod p} (hd₀ : d₀ ≠ 0)
        (U : AddSubgroup (H.E.twistCurve d₀).toAffine.Point)
        (m : ℕ), 0 < m →
        (let G := (H.E.twistCurve d₀).toAffine.Point
         haveI : Finite G := finite_point_of_finite _
         m ∣ truncSpanNat (primeSetP1 G) (primeSetP2 G) (yCutoff p)) →
        Nat.Coprime m (Nat.card U) →
        Nat.Coprime (Nat.card ((H.E.twistCurve d₀).toAffine.Point ⧸ U)) (p * H.c_ker) →
        let hp₁ := H.good₁ p hp₀ Fact.out
        let hp₂ := H.good₂ p hp₀ Fact.out
        let G := (H.E.twistCurve d₀).toAffine.Point
        haveI : Finite G := finite_point_of_finite _
        c * (p : ℝ) / Real.log (Real.log p) ≤
          ((spanSquarefreeSet H.ϕ₁ H.ϕ₂ hp₁ hp₂ hd₀ m).card : ℝ) := by
  obtain ⟨c₅, hc₅, h65_dvd⟩ := lemma_6_5_dvd
  obtain ⟨P₀, hP₀, hP₀3, h66⟩ := prop_6_6_of_subgroup_half_mainTerm H
  refine ⟨c₅ / 2, half_pos hc₅, P₀, hP₀, hP₀3, ?_⟩
  intro p _ hp hp₀ d₀ hd₀ U m hm_pos hm_dvd hUm hcop hp₁ hp₂ G
  have : Finite G := finite_point_of_finite _
  have h1 := h66 hp hp₀ hd₀ U m hm_pos hm_dvd hUm hcop
  have h2 := h65_dvd H.E (hP₀3.trans hp) hp₁.elliptic_good hd₀ m hm_pos hm_dvd
  dsimp only at h1 h2 ⊢
  rw [show c₅ / 2 * (p : ℝ) / Real.log (Real.log p) =
    (1 / 2 : ℝ) * (c₅ * (p : ℝ) / Real.log (Real.log p)) by ring]
  exact (mul_le_mul_of_nonneg_left h2 (by norm_num)).trans h1

/-- **Proposition 6.6 (under `(H3)`)**: `#A_{n_y} ≫ p / log log p` (NO external classes). -/
theorem prop_6_6 (h3 : HypothesisH3 H) :
    ∃ c : ℝ, 0 < c ∧ ∃ P₀ : ℕ, H.P₀ ≤ P₀ ∧ 3 ≤ P₀ ∧
      ∀ {p : ℕ} [Fact p.Prime] (_hp : P₀ ≤ p) (hp₀ : H.P₀ ≤ p) {d₀ : ZMod p} (hd₀ : d₀ ≠ 0),
        ¬ p ∣ Nat.card (H.E.twistCurve d₀).toAffine.Point →
        let hp₁ := H.good₁ p hp₀ Fact.out
        let hp₂ := H.good₂ p hp₀ Fact.out
        let G := (H.E.twistCurve d₀).toAffine.Point
        haveI : Finite G := finite_point_of_finite _
        c * (p : ℝ) / Real.log (Real.log p) ≤
          ((spanSquarefreeSet H.ϕ₁ H.ϕ₂ hp₁ hp₂ hd₀
            (truncSpanNat (primeSetP1 G) (primeSetP2 G) (yCutoff p))).card : ℝ) := by
  obtain ⟨c, hc, P₀, hP₀, hP₀3, h66⟩ := prop_6_6_of_subgroup H
  refine ⟨c, hc, P₀, hP₀, hP₀3, ?_⟩
  intro p _ hp hp₀ d₀ hd₀ hp_ndvd hp₁ hp₂ G
  have : Finite G := finite_point_of_finite _
  have hm_pos := truncSpanNat_pos (P₁ := primeSetP1 G) (P₂ := primeSetP2 G) (X := yCutoff p)
    (fun r hr ↦ (mem_primeSetP1_iff.mp hr).1) (fun q hq ↦ (mem_primeSetP2_iff.mp hq).1)
  exact h66 hp hp₀ hd₀ ⊥ _ hm_pos dvd_rfl (by simp) (coprime_quot_bot_of_h3 h3 hp_ndvd)

end Prop66

/-- **Lemma 6.7**: bounds on `∏_{q ∈ P₂} q`, `#{q ∈ P₂ : q ≥ X}`, and `∑_{q ∈ P₂, q ≥ X} 1/q`
(NO external classes). -/
theorem lemma_6_7 (E : EllipticModelℤ) {p : ℕ} [Fact p.Prime]
    (hp3 : 3 ≤ p) (hpE : E.HasGoodReductionAt p) {d₀ : ZMod p} (hd₀ : d₀ ≠ 0) :
    haveI : (E.toWeierstrassCurve (ZMod p)).IsElliptic := E.isElliptic_zmod hpE
    haveI : (E.twistCurve d₀).IsElliptic := isElliptic_twist_of_isElliptic E hd₀
    let G := (E.twistCurve d₀).toAffine.Point
    haveI : Finite G := finite_point_of_finite _
    (∏ q ∈ primeSetP2 G, (q : ℝ) ≤ Real.sqrt p + 1) ∧
    (∀ X : ℝ, 3 ≤ X →
      (((primeSetP2 G).filter (fun q : ℕ ↦ X ≤ (q : ℝ))).card : ℝ) ≤
        Real.log (Real.sqrt p + 1) / Real.log X) ∧
    (∀ X : ℝ, 3 ≤ X →
      ∑ q ∈ (primeSetP2 G).filter (fun q : ℕ ↦ X ≤ (q : ℝ)), (q : ℝ)⁻¹ ≤
        Real.log (Real.sqrt p + 1) / (X * Real.log X)) := by
  intro G
  have : (E.toWeierstrassCurve (ZMod p)).IsElliptic := E.isElliptic_zmod hpE
  have : (E.twistCurve d₀).IsElliptic := isElliptic_twist_of_isElliptic E hd₀
  have : Finite G := finite_point_of_finite _
  have hprod := prod_primeSetP2_le_sqrt_add_one hp3 (E.twistCurve d₀)
  have hP₂ : ∀ q ∈ primeSetP2 G, q.Prime := fun q hq ↦ (mem_primeSetP2_iff.mp hq).1
  exact ⟨hprod, fun X hX ↦ (lemma_6_7_bounds hP₂ hprod hX).1,
    fun X hX ↦ (lemma_6_7_bounds hP₂ hprod hX).2⟩

section Prop68Thresholds

variable {C A : ℝ} (hC : 0 < C) (hA : 0 < A)
include hC hA

private lemma threshold_sieve_k_inv :
    ∃ P₀ : ℕ, 4 ≤ P₀ ∧ ∀ p : ℕ, P₀ ≤ p →
      3 ≤ yCutoff p ∧ 1 ≤ Real.log (yCutoff p) ∧
      C * (Real.log (Real.sqrt p + 1) / (yCutoff p * Real.log (yCutoff p))) ≤ A := by
  let threshold : ℝ := max (Real.exp (16 * Real.exp (max 1 (16 * C / A)))) (Real.exp 48)
  refine ⟨max 4 (Nat.ceil threshold), le_max_left _ _, fun p hp ↦ ?_⟩
  have hp4 : 4 ≤ p := (le_max_left _ _).trans hp
  have hpR : threshold ≤ (p : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast (le_max_right 4 _).trans hp)
  have hp_pos : (0 : ℝ) < p := by positivity
  have h48_le : (48 : ℝ) ≤ Real.log p := (Real.le_log_iff_exp_le hp_pos).mpr ((le_max_right _ _).trans hpR)
  have hy3 : 3 ≤ yCutoff p := by dsimp [yCutoff]; linarith
  have hlogy_ge : max 1 (16 * C / A) ≤ Real.log (yCutoff p) := (Real.le_log_iff_exp_le (by linarith)).mpr (by
    have := (Real.le_log_iff_exp_le hp_pos).mpr ((le_max_left _ _).trans hpR); dsimp [yCutoff]; linarith)
  have hlogy1 : 1 ≤ Real.log (yCutoff p) := (le_max_left _ _).trans hlogy_ge
  have hlogy_ca : 16 * C / A ≤ Real.log (yCutoff p) := (le_max_right _ _).trans hlogy_ge
  have hlogp_pos : 0 < Real.log p := by linarith
  have hlogy_pos : 0 < Real.log (yCutoff p) := by linarith
  refine ⟨hy3, hlogy1, ?_⟩
  calc C * (Real.log (Real.sqrt p + 1) / (yCutoff p * Real.log (yCutoff p)))
    _ ≤ C * (Real.log p / (yCutoff p * Real.log (yCutoff p))) :=
        mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (log_sqrt_add_one_le hp4) (by positivity)) hC.le
    _ = (16 * C) / Real.log (yCutoff p) := by dsimp [yCutoff]; field_simp [hlogp_pos.ne', hlogy_pos.ne']
    _ ≤ (16 * C) / (16 * C / A) := div_le_div_of_nonneg_left (by positivity) (by positivity) hlogy_ca
    _ = A := by field_simp [hA.ne', hC.ne']

private lemma threshold_sieve_k_sum :
    ∃ P₀ : ℕ, 4 ≤ P₀ ∧ ∀ p : ℕ, P₀ ≤ p →
      1 ≤ Real.log (yCutoff p) →
      C * ((p : ℝ) ^ ((2 : ℝ) / 3) * (Real.sqrt (Real.sqrt p + 1) *
        (Real.log (Real.sqrt p + 1) / Real.log (yCutoff p)))) ≤
        A * (p : ℝ) / Real.log (Real.log p) := by
  let C' : ℝ := C * Real.sqrt 2 * 2304
  refine ⟨max 4 (Nat.ceil ((C' / A) ^ 24)), le_max_left _ _, fun p hp hlogy1 ↦ ?_⟩
  have hp4 : 4 ≤ p := (le_max_left _ _).trans hp
  have hp_ge4 : (4 : ℝ) ≤ p := by exact_mod_cast hp4
  have hp_pos : (0 : ℝ) < p := by positivity
  have hC'_pos : 0 < C' := by positivity
  have hp_rpow24 : C' / A ≤ (p : ℝ) ^ ((1 : ℝ) / 24) := by
    have hp24 : (C' / A) ^ 24 ≤ (p : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast (le_max_right 4 _).trans hp)
    simpa using le_rpow_inv_of_pow_le (by positivity) (by norm_num : (24 : ℕ) ≠ 0) hp24
  have hsqrt_le : Real.sqrt (Real.sqrt p + 1) ≤ Real.sqrt 2 * (p : ℝ) ^ ((1 : ℝ) / 4) := by
    have hp1 : (1 : ℝ) ≤ Real.sqrt p := by simpa [Real.sqrt_one] using Real.sqrt_le_sqrt (by linarith : (1 : ℝ) ≤ p)
    calc Real.sqrt (Real.sqrt p + 1) ≤ Real.sqrt (2 * Real.sqrt p) := Real.sqrt_le_sqrt (by linarith)
      _ = Real.sqrt 2 * Real.sqrt (Real.sqrt p) := Real.sqrt_mul (by norm_num) _
      _ = Real.sqrt 2 * (p : ℝ) ^ ((1 : ℝ) / 4) := by
          congr 1; rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_mul hp_pos.le]; norm_num
  have hlogp_pos : 0 < Real.log p := Real.log_pos (by linarith)
  have hllp_pos : 0 < Real.log (Real.log p) := (log_log_ge_of_three_le (by omega)).2
  have hllp_le_logp : Real.log (Real.log p) ≤ Real.log p := by simpa using Real.log_le_rpow_div hlogp_pos.le (by norm_num : (0 : ℝ) < 1)
  have hlogp_le : Real.log p ≤ 48 * (p : ℝ) ^ ((1 : ℝ) / 48) := by linarith [Real.log_le_rpow_div hp_pos.le (by norm_num : (0 : ℝ) < 1 / 48)]
  have hlog_sq_le : Real.log p * Real.log (Real.log p) ≤ 2304 * (p : ℝ) ^ ((1 : ℝ) / 24) := calc
    Real.log p * Real.log (Real.log p) ≤ (48 * (p : ℝ) ^ ((1 : ℝ) / 48)) ^ 2 := by
        have := mul_le_mul hlogp_le (hllp_le_logp.trans hlogp_le) hllp_pos.le (by positivity); linarith
    _ = 2304 * ((p : ℝ) ^ ((1 : ℝ) / 48) * (p : ℝ) ^ ((1 : ℝ) / 48)) := by ring
    _ = 2304 * (p : ℝ) ^ ((1 : ℝ) / 24) := by rw [← Real.rpow_add hp_pos]; congr 2; norm_num
  have hdiv_le : Real.log (Real.sqrt p + 1) / Real.log (yCutoff p) ≤ Real.log p := by
    simpa using div_le_div₀ hlogp_pos.le (log_sqrt_add_one_le hp4) (by positivity) hlogy1
  have hC'_le : C' ≤ A * (p : ℝ) ^ ((1 : ℝ) / 24) :=
    (mul_le_mul_of_nonneg_left hp_rpow24 hA.le).trans_eq' (by field_simp [hA.ne'])
  rw [le_div_iff₀ hllp_pos]
  calc C * ((p : ℝ) ^ ((2 : ℝ) / 3) * (Real.sqrt (Real.sqrt p + 1) * (Real.log (Real.sqrt p + 1) / Real.log (yCutoff p)))) * Real.log (Real.log p)
    _ ≤ C * ((p : ℝ) ^ ((2 : ℝ) / 3) * (Real.sqrt 2 * (p : ℝ) ^ ((1 : ℝ) / 4) * Real.log p)) * Real.log (Real.log p) := by
        gcongr; exact div_nonneg (Real.log_nonneg (by linarith [Real.sqrt_nonneg (p : ℝ)])) (by linarith)
    _ = C * Real.sqrt 2 * (p : ℝ) ^ ((2 : ℝ) / 3) * (p : ℝ) ^ ((1 : ℝ) / 4) * (Real.log p * Real.log (Real.log p)) := by ring
    _ ≤ C' * (p : ℝ) ^ ((2 : ℝ) / 3) * (p : ℝ) ^ ((1 : ℝ) / 4) * (p : ℝ) ^ ((1 : ℝ) / 24) := by
        have := mul_le_mul_of_nonneg_left hlog_sq_le (by positivity : 0 ≤ C * Real.sqrt 2 * (p : ℝ) ^ ((2 : ℝ) / 3) * (p : ℝ) ^ ((1 : ℝ) / 4))
        dsimp [C']; linarith
    _ ≤ (A * (p : ℝ) ^ ((1 : ℝ) / 24)) * (p : ℝ) ^ ((2 : ℝ) / 3) * (p : ℝ) ^ ((1 : ℝ) / 4) * (p : ℝ) ^ ((1 : ℝ) / 24) := by gcongr
    _ = A * ((p : ℝ) ^ ((2 : ℝ) / 3) * (p : ℝ) ^ ((1 : ℝ) / 4) * (p : ℝ) ^ ((1 : ℝ) / 24) * (p : ℝ) ^ ((1 : ℝ) / 24)) := by ring
    _ = A * (p : ℝ) := by rw [← Real.rpow_add hp_pos, ← Real.rpow_add hp_pos, ← Real.rpow_add hp_pos]; norm_num

end Prop68Thresholds

section SpanSquarefreeSetProps

variable {E : EllipticModelℤ} {Crv : HyperellipticCurveData}
  (ϕ₁ ϕ₂ : OddMorphismData E Crv.g) {p : ℕ} [Fact p.Prime]
  (hp₁ : ϕ₁.HasGoodReductionAt p) (hp₂ : ϕ₂.HasGoodReductionAt p)
  {d₀ : ZMod p} (hd₀ : d₀ ≠ 0)

lemma spanSquarefreeSet_eq_of_primeFactors_eq {a b : ℕ} (hpf : a.primeFactors = b.primeFactors) :
    spanSquarefreeSet ϕ₁ ϕ₂ hp₁ hp₂ hd₀ a = spanSquarefreeSet ϕ₁ ϕ₂ hp₁ hp₂ hd₀ b := by
  ext t; simp [spanSquarefreeSet, hpf]

lemma spanSquarefreeSet_mul {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) :
    spanSquarefreeSet ϕ₁ ϕ₂ hp₁ hp₂ hd₀ (a * b) =
      spanSquarefreeSet ϕ₁ ϕ₂ hp₁ hp₂ hd₀ a ∩ spanSquarefreeSet ϕ₁ ϕ₂ hp₁ hp₂ hd₀ b := by
  ext t
  simp only [spanSquarefreeSet, Finset.mem_inter, Finset.mem_filter,
    Nat.primeFactors_mul ha hb, Finset.mem_union]
  exact ⟨fun ⟨ht, h⟩ ↦ ⟨⟨ht, fun ℓ hℓ ↦ h ℓ (Or.inl hℓ)⟩, ⟨ht, fun ℓ hℓ ↦ h ℓ (Or.inr hℓ)⟩⟩,
    fun ⟨⟨ht, h1⟩, ⟨_, h2⟩⟩ ↦ ⟨ht, fun ℓ hℓ ↦ hℓ.elim (h1 ℓ) (h2 ℓ)⟩⟩

end SpanSquarefreeSetProps

section Prop68K

variable (H : HypothesesH0ToH2)

private lemma sieve_k_loss_le {ε : ℝ} (hε : 0 < ε) :
    ∃ P₀ : ℕ, H.P₀ ≤ P₀ ∧ 4 ≤ P₀ ∧
      ∀ {p : ℕ} [Fact p.Prime] (_hp : P₀ ≤ p) (hp₀ : H.P₀ ≤ p) {d₀ : ZMod p} (hd₀ : d₀ ≠ 0)
        (U : AddSubgroup (H.E.twistCurve d₀).toAffine.Point)
        (m k : ℕ), 0 < m →
        (let G := (H.E.twistCurve d₀).toAffine.Point
         haveI : Finite G := finite_point_of_finite _
         m ∣ truncSpanNat (primeSetP1 G) (primeSetP2 G) (yCutoff p)) →
        0 < k → Squarefree k →
        (let G := (H.E.twistCurve d₀).toAffine.Point
         haveI : Finite G := finite_point_of_finite _
         k.primeFactors ⊆ primeSetP2 G) →
        (let G := (H.E.twistCurve d₀).toAffine.Point
         haveI : Finite G := finite_point_of_finite _
         ∀ q ∈ k.primeFactors, yCutoff p ≤ (q : ℝ) ∧ q < maxLargeP2 (primeSetP2 G) (yCutoff p)) →
        Nat.Coprime (m * k) (Nat.card U) →
        Nat.Coprime (Nat.card ((H.E.twistCurve d₀).toAffine.Point ⧸ U)) (p * H.c_ker) →
        let hp₁ := H.good₁ p hp₀ Fact.out
        let hp₂ := H.good₂ p hp₀ Fact.out
        let G := (H.E.twistCurve d₀).toAffine.Point
        haveI : Finite G := finite_point_of_finite _
        ((spanSquarefreeSet H.ϕ₁ H.ϕ₂ hp₁ hp₂ hd₀ m \
            spanSquarefreeSet H.ϕ₁ H.ϕ₂ hp₁ hp₂ hd₀ (m * k)).card : ℝ) ≤
          ε * mainTermT p (primeSetP1 G) (primeSetP2 G) m := by
  obtain ⟨C₅₄, _, h54⟩ := lemma_5_4 H
  let C₅₄' := max C₅₄ 1; have hC₅₄'_pos : 0 < C₅₄' := by positivity
  obtain ⟨C₄, _, h64_dvd⟩ := lemma_6_4_dvd; obtain ⟨c₅, _, h65_dvd⟩ := lemma_6_5_dvd
  obtain ⟨P₁, _, hthresh_inv⟩ := threshold_sieve_k_inv hC₅₄'_pos (half_pos hε)
  obtain ⟨P₂, _, hthresh_sum⟩ := threshold_sieve_k_sum (mul_pos hC₅₄'_pos ‹0 < C₄›) (mul_pos ‹0 < c₅› (half_pos hε))
  refine ⟨max H.P₀ (max 4 (max P₁ P₂)), le_max_left _ _, (le_max_left 4 _).trans (le_max_right _ _), ?_⟩
  intro p _ hp hp₀ d₀ hd₀ U m k hm_pos hm_dvd hk_pos hk_sq hk_P2 hk_rng hUmk hcop hp₁ hp₂ G
  have : Finite G := finite_point_of_finite _
  have hp₁' : P₁ ≤ p := ((le_max_left _ _).trans (le_max_right _ _) |>.trans (le_max_right _ _)).trans hp
  have hp₂' : P₂ ≤ p := ((le_max_right _ _).trans (le_max_right _ _) |>.trans (le_max_right _ _)).trans hp
  have hp3 : 3 ≤ p := by have : 4 ≤ p := ((le_max_left 4 _).trans (le_max_right _ _)).trans hp; omega
  obtain ⟨_, hdisj, hunion⟩ := remark_3_6_partition H.E hp3 hp₁.elliptic_good hd₀
  have hP₁ : ∀ r ∈ primeSetP1 G, r.Prime := fun r hr ↦ (mem_primeSetP1_iff.mp hr).1
  have hP₂ : ∀ q ∈ primeSetP2 G, q.Prime := fun q hq ↦ (mem_primeSetP2_iff.mp hq).1
  have hm_sq := (truncSpanNat_squarefree hP₁ hP₂ hdisj).squarefree_of_dvd hm_dvd
  have hm_G := hm_dvd.trans (truncSpanNat_dvd_card hP₁ hP₂ hdisj hunion (yCutoff p))
  have hmk_cop : Nat.Coprime m k := Nat.coprime_of_dvd fun q hq hqm hqk ↦ by
    have hq_pf := Nat.mem_primeFactors.mpr ⟨hq, hqk, hk_pos.ne'⟩
    have hq_ny := Nat.mem_primeFactors.mpr ⟨hq, hqm.trans hm_dvd, (truncSpanNat_pos hP₁ hP₂).ne'⟩
    rw [truncSpanNat_eq_without_empty, truncSpanNatWithout_primeFactors hP₁ hP₂ hdisj] at hq_ny
    simp only [Finset.sdiff_empty, Finset.mem_union, Finset.mem_filter] at hq_ny
    rcases hq_ny with hq₁ | ⟨_, hq_lt⟩
    · exact Finset.disjoint_left.mp hdisj hq₁ (hk_P2 hq_pf)
    · linarith [(hk_rng q hq_pf).1]
  have h54_bd := h54 hp₀ hd₀ U m k hm_pos hm_sq hm_G hk_pos hk_sq hk_P2 hmk_cop hUmk hcop
  obtain ⟨hy3, hlogy1, hinv_small⟩ := hthresh_inv p hp₁'
  have hsum_small := hthresh_sum p hp₂' hlogy1
  obtain ⟨hprod_P₂, h67_cnt, h67_inv⟩ := lemma_6_7 H.E hp3 hp₁.elliptic_good hd₀
  let S_ge := (primeSetP2 G).filter (fun q : ℕ ↦ yCutoff p ≤ (q : ℝ))
  have hk_sub_Sge : k.primeFactors ⊆ S_ge := fun q hq ↦ Finset.mem_filter.mpr ⟨hk_P2 hq, (hk_rng q hq).1⟩
  have hsum_inv_le : C₅₄ * (∑ q ∈ k.primeFactors, (q : ℝ)⁻¹) ≤ ε / 2 :=
    calc C₅₄ * ∑ q ∈ k.primeFactors, (q : ℝ)⁻¹
      _ ≤ C₅₄' * (Real.log (Real.sqrt p + 1) / (yCutoff p * Real.log (yCutoff p))) :=
          mul_le_mul (le_max_left _ _) ((Finset.sum_le_sum_of_subset_of_nonneg hk_sub_Sge fun _ _ _ ↦ by positivity).trans (h67_inv (yCutoff p) hy3))
            (Finset.sum_nonneg fun _ _ ↦ by positivity) hC₅₄'_pos.le
      _ ≤ ε / 2 := hinv_small
  have hq_le_sqrt : ∀ q ∈ k.primeFactors, (q : ℝ) ≤ Real.sqrt (Real.sqrt p + 1) := fun q hq ↦ by
    have hSge_ne : S_ge.Nonempty := ⟨q, hk_sub_Sge hq⟩
    have hqstar_eq : maxLargeP2 (primeSetP2 G) (yCutoff p) = S_ge.max' hSge_ne := by
      dsimp [maxLargeP2, S_ge]; split_ifs with h
      · rfl
      · exact absurd hSge_ne h
    have hq_ne : q ≠ S_ge.max' hSge_ne := (hqstar_eq ▸ (hk_rng q hq).2).ne
    have hpair_sub : {q, S_ge.max' hSge_ne} ⊆ primeSetP2 G := Finset.insert_subset_iff.mpr
      ⟨hk_P2 hq, Finset.singleton_subset_iff.mpr (Finset.filter_subset _ _ (Finset.max'_mem S_ge hSge_ne))⟩
    have hprod_pair : (q : ℝ) * (S_ge.max' hSge_ne : ℝ) ≤ Real.sqrt p + 1 := by
      rw [← Finset.prod_pair hq_ne]
      exact (Finset.prod_le_prod_of_subset_of_one_le₀ hpair_sub (fun _ _ ↦ by positivity)
        fun r hr _ ↦ by exact_mod_cast (hP₂ r hr).one_le).trans hprod_P₂
    have hq_le_star : (q : ℝ) ≤ S_ge.max' hSge_ne := by exact_mod_cast (hqstar_eq ▸ (hk_rng q hq).2).le
    exact Real.le_sqrt_of_sq_le (by nlinarith)
  have hB := h64_dvd H.E hp3 hp₁.elliptic_good hd₀ m hm_pos hm_dvd
  have hT := h65_dvd H.E hp3 hp₁.elliptic_good hd₀ m hm_pos hm_dvd
  have hsum_q_le : C₅₄ * errorTermB p (primeSetP1 G) (primeSetP2 G) m * (∑ q ∈ k.primeFactors, (q : ℝ)) ≤
      (ε / 2) * mainTermT p (primeSetP1 G) (primeSetP2 G) m := by
    have hsum_le : ∑ q ∈ k.primeFactors, (q : ℝ) ≤ Real.sqrt (Real.sqrt p + 1) * (Real.log (Real.sqrt p + 1) / Real.log (yCutoff p)) := calc
      ∑ q ∈ k.primeFactors, (q : ℝ) ≤ (k.primeFactors.card : ℝ) * Real.sqrt (Real.sqrt p + 1) := by simpa using Finset.sum_le_sum hq_le_sqrt
      _ ≤ (Real.log (Real.sqrt p + 1) / Real.log (yCutoff p)) * Real.sqrt (Real.sqrt p + 1) := by
          gcongr; exact (Nat.cast_le (α := ℝ).mpr (Finset.card_le_card hk_sub_Sge)).trans (h67_cnt (yCutoff p) hy3)
      _ = Real.sqrt (Real.sqrt p + 1) * (Real.log (Real.sqrt p + 1) / Real.log (yCutoff p)) := by ring
    have hB_nn := errorTermB_nonneg p (primeSetP1 G) (primeSetP2 G) m
    calc C₅₄ * errorTermB p (primeSetP1 G) (primeSetP2 G) m * (∑ q ∈ k.primeFactors, (q : ℝ))
      _ ≤ C₅₄' * C₄ * ((p : ℝ) ^ ((2 : ℝ) / 3) * (Real.sqrt (Real.sqrt p + 1) * (Real.log (Real.sqrt p + 1) / Real.log (yCutoff p)))) := by
          have := mul_le_mul (mul_le_mul (le_max_left _ _) hB hB_nn hC₅₄'_pos.le) hsum_le (Finset.sum_nonneg fun _ _ ↦ by positivity) (by positivity)
          linarith
      _ ≤ c₅ * (ε / 2) * (p : ℝ) / Real.log (Real.log p) := hsum_small
      _ = (ε / 2) * (c₅ * (p : ℝ) / Real.log (Real.log p)) := by ring
      _ ≤ (ε / 2) * mainTermT p (primeSetP1 G) (primeSetP2 G) m := by gcongr
  have hT_nn := mainTermT_nonneg p (fun r hr ↦ (hP₁ r hr).one_le) (fun q hq ↦ (hP₂ q hq).one_le) m
  have hsdiff_eq : spanSquarefreeSet H.ϕ₁ H.ϕ₂ hp₁ hp₂ hd₀ m \ spanSquarefreeSet H.ϕ₁ H.ϕ₂ hp₁ hp₂ hd₀ (m * k) =
      spanSquarefreeSet H.ϕ₁ H.ϕ₂ hp₁ hp₂ hd₀ m \ spanSquarefreeSet H.ϕ₁ H.ϕ₂ hp₁ hp₂ hd₀ k := by
    rw [spanSquarefreeSet_mul H.ϕ₁ H.ϕ₂ hp₁ hp₂ hd₀ hm_pos.ne' hk_pos.ne']; ext t; simp only [Finset.mem_sdiff, Finset.mem_inter]; tauto
  rw [hsdiff_eq]
  have h54_bd' : ((spanSquarefreeSet H.ϕ₁ H.ϕ₂ hp₁ hp₂ hd₀ m \ spanSquarefreeSet H.ϕ₁ H.ϕ₂ hp₁ hp₂ hd₀ k).card : ℝ) ≤
      mainTermT p (primeSetP1 G) (primeSetP2 G) m * (C₅₄ * ∑ q ∈ k.primeFactors, (q : ℝ)⁻¹) +
        C₅₄ * errorTermB p (primeSetP1 G) (primeSetP2 G) m * ∑ q ∈ k.primeFactors, (q : ℝ) := by
    linarith [h54_bd, show C₅₄ * (mainTermT p (primeSetP1 G) (primeSetP2 G) m * ∑ q ∈ k.primeFactors, (q : ℝ)⁻¹ +
        errorTermB p (primeSetP1 G) (primeSetP2 G) m * ∑ q ∈ k.primeFactors, (q : ℝ)) =
      mainTermT p (primeSetP1 G) (primeSetP2 G) m * (C₅₄ * ∑ q ∈ k.primeFactors, (q : ℝ)⁻¹) +
        C₅₄ * errorTermB p (primeSetP1 G) (primeSetP2 G) m * ∑ q ∈ k.primeFactors, (q : ℝ) by ring]
  linarith [mul_le_mul_of_nonneg_left hsum_inv_le hT_nn]

/-- **Proposition 6.8 (general `(H0)-(H2)` + subgroup `U`, quarter-`T(m)` form, NO external classes)**. -/
theorem prop_6_8_of_subgroup_quarter_mainTerm :
    ∃ P₀ : ℕ, H.P₀ ≤ P₀ ∧ 4 ≤ P₀ ∧
      ∀ {p : ℕ} [Fact p.Prime] (_hp : P₀ ≤ p) (hp₀ : H.P₀ ≤ p) {d₀ : ZMod p} (hd₀ : d₀ ≠ 0)
        (U : AddSubgroup (H.E.twistCurve d₀).toAffine.Point)
        (m k : ℕ), 0 < m →
        (let G := (H.E.twistCurve d₀).toAffine.Point
         haveI : Finite G := finite_point_of_finite _
         m ∣ truncSpanNat (primeSetP1 G) (primeSetP2 G) (yCutoff p)) →
        0 < k → Squarefree k →
        (let G := (H.E.twistCurve d₀).toAffine.Point
         haveI : Finite G := finite_point_of_finite _
         k.primeFactors ⊆ primeSetP2 G) →
        (let G := (H.E.twistCurve d₀).toAffine.Point
         haveI : Finite G := finite_point_of_finite _
         ∀ q ∈ k.primeFactors, yCutoff p ≤ (q : ℝ) ∧ q < maxLargeP2 (primeSetP2 G) (yCutoff p)) →
        Nat.Coprime (m * k) (Nat.card U) →
        Nat.Coprime (Nat.card ((H.E.twistCurve d₀).toAffine.Point ⧸ U)) (p * H.c_ker) →
        let hp₁ := H.good₁ p hp₀ Fact.out
        let hp₂ := H.good₂ p hp₀ Fact.out
        let G := (H.E.twistCurve d₀).toAffine.Point
        haveI : Finite G := finite_point_of_finite _
        (1 / 4 : ℝ) * mainTermT p (primeSetP1 G) (primeSetP2 G) m ≤
          ((spanSquarefreeSet H.ϕ₁ H.ϕ₂ hp₁ hp₂ hd₀ (m * k)).card : ℝ) := by
  obtain ⟨P₆₆, hP₆₆, _, h66⟩ := prop_6_6_of_subgroup_half_mainTerm H
  obtain ⟨Pₖ, _, hPₖ4, hloss⟩ := sieve_k_loss_le H (by norm_num : (0 : ℝ) < 1 / 4)
  refine ⟨max P₆₆ Pₖ, hP₆₆.trans (le_max_left _ _), hPₖ4.trans (le_max_right _ _), ?_⟩
  intro p _ hp hp₀ d₀ hd₀ U m k hm_pos hm_dvd hk_pos hk_sq hk_P2 hk_rng hUmk hcop hp₁ hp₂ G
  have : Finite G := finite_point_of_finite _
  have hUm := hUmk.coprime_dvd_left (dvd_mul_right m k)
  have hA_m := h66 ((le_max_left _ _).trans hp) hp₀ hd₀ U m hm_pos hm_dvd hUm hcop
  have hloss_bd := hloss ((le_max_right _ _).trans hp) hp₀ hd₀ U m k hm_pos hm_dvd hk_pos hk_sq
    hk_P2 hk_rng hUmk hcop
  have hcard_diff :
      ((spanSquarefreeSet H.ϕ₁ H.ϕ₂ hp₁ hp₂ hd₀ m).card : ℝ) ≤
        ((spanSquarefreeSet H.ϕ₁ H.ϕ₂ hp₁ hp₂ hd₀ m \
            spanSquarefreeSet H.ϕ₁ H.ϕ₂ hp₁ hp₂ hd₀ (m * k)).card : ℝ) +
          ((spanSquarefreeSet H.ϕ₁ H.ϕ₂ hp₁ hp₂ hd₀ (m * k)).card : ℝ) := by
    exact_mod_cast Finset.card_le_card_sdiff_add_card
  dsimp only at hA_m hloss_bd
  linarith

/-- **Proposition 6.8 (general `(H0)-(H2)` + subgroup `U` form, NO external classes)**. -/
theorem prop_6_8_of_subgroup :
    ∃ c : ℝ, 0 < c ∧ ∃ P₀ : ℕ, H.P₀ ≤ P₀ ∧ 4 ≤ P₀ ∧
      ∀ {p : ℕ} [Fact p.Prime] (_hp : P₀ ≤ p) (hp₀ : H.P₀ ≤ p) {d₀ : ZMod p} (hd₀ : d₀ ≠ 0)
        (U : AddSubgroup (H.E.twistCurve d₀).toAffine.Point)
        (m k : ℕ), 0 < m →
        (let G := (H.E.twistCurve d₀).toAffine.Point
         haveI : Finite G := finite_point_of_finite _
         m ∣ truncSpanNat (primeSetP1 G) (primeSetP2 G) (yCutoff p)) →
        0 < k → Squarefree k →
        (let G := (H.E.twistCurve d₀).toAffine.Point
         haveI : Finite G := finite_point_of_finite _
         k.primeFactors ⊆ primeSetP2 G) →
        (let G := (H.E.twistCurve d₀).toAffine.Point
         haveI : Finite G := finite_point_of_finite _
         ∀ q ∈ k.primeFactors, yCutoff p ≤ (q : ℝ) ∧ q < maxLargeP2 (primeSetP2 G) (yCutoff p)) →
        Nat.Coprime (m * k) (Nat.card U) →
        Nat.Coprime (Nat.card ((H.E.twistCurve d₀).toAffine.Point ⧸ U)) (p * H.c_ker) →
        let hp₁ := H.good₁ p hp₀ Fact.out
        let hp₂ := H.good₂ p hp₀ Fact.out
        let G := (H.E.twistCurve d₀).toAffine.Point
        haveI : Finite G := finite_point_of_finite _
        c * (p : ℝ) / Real.log (Real.log p) ≤
          ((spanSquarefreeSet H.ϕ₁ H.ϕ₂ hp₁ hp₂ hd₀ (m * k)).card : ℝ) := by
  obtain ⟨c₅, hc₅, h65_dvd⟩ := lemma_6_5_dvd
  obtain ⟨P₀, hP₀, hP₀4, h68⟩ := prop_6_8_of_subgroup_quarter_mainTerm H
  refine ⟨c₅ / 4, by positivity, P₀, hP₀, hP₀4, ?_⟩
  intro p _ hp hp₀ d₀ hd₀ U m k hm_pos hm_dvd hk_pos hk_sq hk_P2 hk_rng hUmk hcop hp₁ hp₂ G
  have : Finite G := finite_point_of_finite _
  have h1 := h68 hp hp₀ hd₀ U m k hm_pos hm_dvd hk_pos hk_sq hk_P2 hk_rng hUmk hcop
  have h2 := h65_dvd H.E (by omega : 3 ≤ p) hp₁.elliptic_good hd₀ m hm_pos hm_dvd
  dsimp only at h1 h2 ⊢
  rw [show c₅ / 4 * (p : ℝ) / Real.log (Real.log p) =
    (1 / 4 : ℝ) * (c₅ * (p : ℝ) / Real.log (Real.log p)) by ring]
  exact (mul_le_mul_of_nonneg_left h2 (by norm_num)).trans h1

/-- **Proposition 6.8 (under `(H3)`)**: `#A_{n_y k} ≫ p / log log p` (NO external classes). -/
theorem prop_6_8 (h3 : HypothesisH3 H) :
    ∃ c : ℝ, 0 < c ∧ ∃ P₀ : ℕ, H.P₀ ≤ P₀ ∧ 4 ≤ P₀ ∧
      ∀ {p : ℕ} [Fact p.Prime] (_hp : P₀ ≤ p) (hp₀ : H.P₀ ≤ p) {d₀ : ZMod p} (hd₀ : d₀ ≠ 0),
        ¬ p ∣ Nat.card (H.E.twistCurve d₀).toAffine.Point →
        let hp₁ := H.good₁ p hp₀ Fact.out
        let hp₂ := H.good₂ p hp₀ Fact.out
        let G := (H.E.twistCurve d₀).toAffine.Point
        haveI : Finite G := finite_point_of_finite _
        let m := truncSpanNat (primeSetP1 G) (primeSetP2 G) (yCutoff p)
        let k := midP2Part (primeSetP2 G) (yCutoff p)
        c * (p : ℝ) / Real.log (Real.log p) ≤
          ((spanSquarefreeSet H.ϕ₁ H.ϕ₂ hp₁ hp₂ hd₀ (m * k)).card : ℝ) := by
  obtain ⟨c, hc, P₀, hP₀, hP₀4, h68⟩ := prop_6_8_of_subgroup H
  refine ⟨c, hc, P₀, hP₀, hP₀4, ?_⟩
  intro p _ hp hp₀ d₀ hd₀ hp_ndvd hp₁ hp₂ G m k
  have : Finite G := finite_point_of_finite _
  have hP₁ : ∀ r ∈ primeSetP1 G, r.Prime := fun r hr ↦ (mem_primeSetP1_iff.mp hr).1
  have hP₂ : ∀ q ∈ primeSetP2 G, q.Prime := fun q hq ↦ (mem_primeSetP2_iff.mp hq).1
  have hk_rng : ∀ q ∈ k.primeFactors,
      yCutoff p ≤ (q : ℝ) ∧ q < maxLargeP2 (primeSetP2 G) (yCutoff p) := fun q hq ↦ by
    rw [midP2Part_primeFactors hP₂ (yCutoff p)] at hq
    split_ifs at hq with hne
    · have hqstar_eq : maxLargeP2 (primeSetP2 G) (yCutoff p) =
          ((primeSetP2 G).filter (fun q : ℕ ↦ yCutoff p ≤ (q : ℝ))).max' hne := by
        dsimp [maxLargeP2]; split_ifs; rfl
      exact ⟨(Finset.mem_filter.mp (Finset.erase_subset _ _ hq)).2,
        hqstar_eq ▸ lt_of_le_of_ne (Finset.le_max' _ _ (Finset.erase_subset _ _ hq))
          (Finset.ne_of_mem_erase hq)⟩
    · simp at hq
  exact h68 hp hp₀ hd₀ ⊥ m k (truncSpanNat_pos hP₁ hP₂) dvd_rfl (midP2Part_pos hP₂ _)
    (midP2Part_squarefree hP₂ _) (midP2Part_primeFactors_subset hP₂ _) hk_rng (by simp)
    (coprime_quot_bot_of_h3 h3 hp_ndvd)

end Prop68K

section SpanSetAndMaxP2Helpers

section MaxLargeP2Props

variable {P₂ : Finset ℕ} (hP₂ : ∀ q ∈ P₂, q.Prime) (X : ℝ)
include hP₂

lemma maxLargeP2_pos : 0 < maxLargeP2 P₂ X := by
  dsimp only [maxLargeP2]
  split_ifs with h
  · exact (hP₂ _ (Finset.filter_subset _ _ (Finset.max'_mem _ h))).pos
  · exact Nat.one_pos

lemma maxLargeP2_primeFactors :
    (maxLargeP2 P₂ X).primeFactors =
      if h : (P₂.filter (fun q : ℕ ↦ X ≤ (q : ℝ))).Nonempty
      then {(P₂.filter (fun q : ℕ ↦ X ≤ (q : ℝ))).max' h}
      else ∅ := by
  dsimp only [maxLargeP2]
  split_ifs with h
  · exact (hP₂ _ (Finset.filter_subset _ _ (Finset.max'_mem _ h))).primeFactors
  · exact Nat.primeFactors_one

lemma maxLargeP2_spec :
    maxLargeP2 P₂ X = 1 ∨
      ((maxLargeP2 P₂ X).Prime ∧ maxLargeP2 P₂ X ∈ P₂ ∧ X ≤ (maxLargeP2 P₂ X : ℝ)) := by
  dsimp only [maxLargeP2]
  split_ifs with h
  · have hf := Finset.mem_filter.mp (Finset.max'_mem _ h)
    exact Or.inr ⟨hP₂ _ hf.1, hf.1, hf.2⟩
  · exact Or.inl rfl

end MaxLargeP2Props

lemma truncSpanNatWithout_mul_mid_mul_max_primeFactors {P₁ P₂ Λ : Finset ℕ}
    (hP₁ : ∀ r ∈ P₁, r.Prime) (hP₂ : ∀ q ∈ P₂, q.Prime) (hdisj : Disjoint P₁ P₂) (X : ℝ) :
    (truncSpanNatWithout P₁ P₂ Λ X * midP2Part (P₂ \ Λ) X * maxLargeP2 (P₂ \ Λ) X).primeFactors =
      (P₁ ∪ P₂) \ Λ := by
  have hP₂' : ∀ q ∈ P₂ \ Λ, q.Prime := fun q hq ↦ hP₂ q (Finset.sdiff_subset hq)
  rw [Nat.primeFactors_mul (mul_ne_zero (truncSpanNatWithout_pos hP₁ hP₂).ne'
      (midP2Part_pos hP₂' X).ne') (maxLargeP2_pos hP₂' X).ne',
    Nat.primeFactors_mul (truncSpanNatWithout_pos hP₁ hP₂).ne' (midP2Part_pos hP₂' X).ne',
    truncSpanNatWithout_primeFactors hP₁ hP₂ hdisj,
    midP2Part_primeFactors hP₂' X, maxLargeP2_primeFactors hP₂' X]
  ext ℓ
  by_cases hne : ((P₂ \ Λ).filter (fun q : ℕ ↦ X ≤ (q : ℝ))).Nonempty
  · have hm := Finset.mem_sdiff.mp (Finset.mem_filter.mp (Finset.max'_mem _ hne)).1
    simp only [hne, ↓reduceDIte, Finset.mem_union, Finset.mem_erase, Finset.mem_filter,
      Finset.mem_sdiff, Finset.mem_singleton]
    have hcmp := lt_or_ge (ℓ : ℝ) X
    rcases eq_or_ne ℓ (((P₂ \ Λ).filter (fun q : ℕ ↦ X ≤ (q : ℝ))).max' hne) with rfl | hne_max <;> tauto
  · simp only [hne, ↓reduceDIte, Finset.mem_union, Finset.mem_sdiff, Finset.mem_filter,
      Finset.notMem_empty, or_false]
    have hnot : ¬ (ℓ ∈ P₂ ∧ ℓ ∉ Λ ∧ X ≤ (ℓ : ℝ)) := fun h ↦
      hne ⟨ℓ, Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨h.1, h.2.1⟩, h.2.2⟩⟩
    have hcmp := lt_or_ge (ℓ : ℝ) X
    tauto

lemma midP2Part_sdiff_rng {P₂ Λ : Finset ℕ} (hP₂ : ∀ q ∈ P₂, q.Prime) (X : ℝ) :
    ∀ q ∈ (midP2Part (P₂ \ Λ) X).primeFactors,
      X ≤ (q : ℝ) ∧ q < maxLargeP2 P₂ X := by
  have hP₂' : ∀ q ∈ P₂ \ Λ, q.Prime := fun q hq ↦ hP₂ q (Finset.sdiff_subset hq)
  intro q hq
  rw [midP2Part_primeFactors hP₂' X] at hq
  split_ifs at hq with hneΛ
  · have hq_erase := Finset.erase_subset _ _ hq
    have hq_mem := Finset.mem_filter.mp hq_erase
    have hq_lt_Λ : q < ((P₂ \ Λ).filter (fun q : ℕ ↦ X ≤ (q : ℝ))).max' hneΛ :=
      lt_of_le_of_ne (Finset.le_max' _ _ hq_erase) (Finset.ne_of_mem_erase hq)
    have hne : (P₂.filter (fun q : ℕ ↦ X ≤ (q : ℝ))).Nonempty :=
      ⟨q, Finset.mem_filter.mpr ⟨Finset.sdiff_subset hq_mem.1, hq_mem.2⟩⟩
    have hf := Finset.mem_filter.mp (Finset.max'_mem _ hneΛ)
    have hle_max : ((P₂ \ Λ).filter (fun q : ℕ ↦ X ≤ (q : ℝ))).max' hneΛ ≤
        (P₂.filter (fun q : ℕ ↦ X ≤ (q : ℝ))).max' hne :=
      Finset.le_max' _ _ (Finset.mem_filter.mpr ⟨Finset.sdiff_subset hf.1, hf.2⟩)
    have hqstar_eq : maxLargeP2 P₂ X = (P₂.filter (fun q : ℕ ↦ X ≤ (q : ℝ))).max' hne := by
      dsimp [maxLargeP2]; split_ifs; rfl
    exact ⟨hq_mem.2, hqstar_eq ▸ hq_lt_Λ.trans_le hle_max⟩
  · simp at hq

lemma card_cnRSet_sdiff_le {E : EllipticModelℤ} {Crv : HyperellipticCurveData}
    (ϕ₁ ϕ₂ : OddMorphismData E Crv.g) {p : ℕ} [Fact p.Prime]
    (hp₁ : ϕ₁.HasGoodReductionAt p) (hp₂ : ϕ₂.HasGoodReductionAt p)
    {d₀ : ZMod p} (hd₀ : d₀ ≠ 0) (Λ : Finset ℕ)
    (R : lambdaPartQuot (E.twistCurve d₀).toAffine.Point Λ ×
        lambdaPartQuot (E.twistCurve d₀).toAffine.Point Λ)
    (m n : ℕ) :
    (cnRSet ϕ₁ ϕ₂ hp₁ hp₂ hd₀ Λ R m \ cnRSet ϕ₁ ϕ₂ hp₁ hp₂ hd₀ Λ R n).card ≤
      2 * (spanSquarefreeSet ϕ₁ ϕ₂ hp₁ hp₂ hd₀ m \
        spanSquarefreeSet ϕ₁ ϕ₂ hp₁ hp₂ hd₀ n).card := by
  let gK := Crv.g.map (Int.castRingHom (ZMod p))
  let D := cnRSet ϕ₁ ϕ₂ hp₁ hp₂ hd₀ Λ R m \ cnRSet ϕ₁ ϕ₂ hp₁ hp₂ hd₀ Λ R n
  let S := spanSquarefreeSet ϕ₁ ϕ₂ hp₁ hp₂ hd₀ m \ spanSquarefreeSet ϕ₁ ϕ₂ hp₁ hp₂ hd₀ n
  let f : HyperellipticAffinePoint gK d₀ → ZMod p × Bool := fun c ↦
    if h : c.t ∈ goodTSet gK d₀ then (c.t, decide (c.w = chosenW gK d₀ h)) else (c.t, true)
  have hmaps : ∀ c ∈ D, f c ∈ S ×ˢ (Finset.univ : Finset Bool) := fun c hc ↦ by
    obtain ⟨hcm, hcn⟩ := Finset.mem_sdiff.mp hc
    rw [mem_cnRSet_iff] at hcm hcn
    have hf1 : (f c).1 = c.t := by dsimp [f]; split_ifs <;> rfl
    rw [Finset.mem_product, hf1]
    exact ⟨Finset.mem_sdiff.mpr ⟨hcm.1, fun h ↦ hcn ⟨h, hcm.2⟩⟩, Finset.mem_univ _⟩
  have hinj : Set.InjOn f D := fun c₁ hc₁ c₂ hc₂ hfeq ↦ by
    have hc₁m := (mem_cnRSet_iff ..).mp (Finset.mem_sdiff.mp hc₁).1
    have hc₂m := (mem_cnRSet_iff ..).mp (Finset.mem_sdiff.mp hc₂).1
    have ht₁ : c₁.t ∈ goodTSet gK d₀ := (Finset.mem_filter.mp hc₁m.1).1
    have ht₂ : c₂.t ∈ goodTSet gK d₀ := (Finset.mem_filter.mp hc₂m.1).1
    dsimp [f] at hfeq
    split_ifs at hfeq
    rcases Prod.mk.inj hfeq with ⟨ht_eq, hb_eq⟩
    have hcw : chosenW gK d₀ ht₁ = chosenW gK d₀ ht₂ := by
      have : ∀ {t₁ t₂ : ZMod p} (h₁ : t₁ ∈ goodTSet gK d₀) (h₂ : t₂ ∈ goodTSet gK d₀),
          t₁ = t₂ → chosenW gK d₀ h₁ = chosenW gK d₀ h₂ := by rintro _ _ _ _ rfl; rfl
      exact this ht₁ ht₂ ht_eq
    have hb_eq' : decide (c₁.w = chosenW gK d₀ ht₁) = decide (c₂.w = chosenW gK d₀ ht₁) := by
      rwa [← hcw] at hb_eq
    have hw_sq₁ : c₁.w ^ 2 = (chosenW gK d₀ ht₁) ^ 2 :=
      mul_left_cancel₀ hd₀ (c₁.eq.trans (chosenW_eq gK d₀ ht₁).symm)
    have hw_sq₂ : c₂.w ^ 2 = (chosenW gK d₀ ht₁) ^ 2 :=
      mul_left_cancel₀ hd₀ (c₂.eq.trans (by rw [← ht_eq, ← chosenW_eq gK d₀ ht₁]))
    have hw_eq : c₁.w = c₂.w := by
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp hw_sq₁ with h1 | h1 <;>
        rcases sq_eq_sq_iff_eq_or_eq_neg.mp hw_sq₂ with h2 | h2
      · exact h1.trans h2.symm
      · exact h1.trans
          (of_decide_eq_true (by simpa [h1] using hb_eq'.symm) : c₂.w = chosenW gK d₀ ht₁).symm
      · exact (of_decide_eq_true (by simpa [h2] using hb_eq') : c₁.w = chosenW gK d₀ ht₁).trans
          h2.symm
      · exact h1.trans h2.symm
    exact HyperellipticAffinePoint.ext ht_eq hw_eq
  simpa [Finset.card_product, mul_comm] using Finset.card_le_card_of_injOn f hmaps hinj

end SpanSetAndMaxP2Helpers

section SieveQStar

private lemma threshold_sieve_qstar_inv {C A : ℝ} (hC : 0 < C) (hA : 0 < A) :
    ∃ P₀ : ℕ, 16 ≤ P₀ ∧ ∀ p : ℕ, P₀ ≤ p →
      3 ≤ yCutoff p ∧ C * ((p : ℝ) / yCutoff p) ≤ A * (p : ℝ) / Real.log (Real.log p) := by
  let threshold : ℝ := max (Real.exp 48) (Real.exp ((32 * C / A) ^ 2))
  refine ⟨max 16 (Nat.ceil threshold), le_max_left _ _, fun p hp ↦ ?_⟩
  have hp16 : 16 ≤ p := (le_max_left _ _).trans hp
  have hpR : threshold ≤ (p : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast (le_max_right 16 _).trans hp)
  have hp_pos : (0 : ℝ) < p := by positivity
  have h48 : (48 : ℝ) ≤ Real.log p := (Real.le_log_iff_exp_le hp_pos).mpr ((le_max_left _ _).trans hpR)
  have hy3 : 3 ≤ yCutoff p := by dsimp [yCutoff]; linarith
  have hlogp_pos : 0 < Real.log p := by linarith
  have hllp_pos : 0 < Real.log (Real.log p) := (log_log_ge_of_three_le (by omega)).2
  have h32_le : 32 * C / A ≤ Real.sqrt (Real.log p) := by
    rw [← Real.sqrt_sq (by positivity : 0 ≤ 32 * C / A)]
    exact Real.sqrt_le_sqrt ((Real.le_log_iff_exp_le hp_pos).mpr ((le_max_right _ _).trans hpR))
  have hlog_u : Real.log (Real.log p) ≤ 2 * Real.sqrt (Real.log p) := by
    have := Real.log_le_rpow_div hlogp_pos.le (by norm_num : (0 : ℝ) < 1 / 2)
    rw [← Real.sqrt_eq_rpow] at this; linarith
  have h16 : 16 * C * Real.log (Real.log p) ≤ A * Real.log p := calc
    16 * C * Real.log (Real.log p) ≤ (32 * C) * Real.sqrt (Real.log p) := by
        linarith [mul_le_mul_of_nonneg_left hlog_u (by positivity : 0 ≤ 16 * C)]
    _ = A * (32 * C / A) * Real.sqrt (Real.log p) := by field_simp [hA.ne']
    _ ≤ A * Real.sqrt (Real.log p) * Real.sqrt (Real.log p) := by gcongr
    _ = A * Real.log p := by rw [mul_assoc, Real.mul_self_sqrt hlogp_pos.le]
  refine ⟨hy3, (le_div_iff₀ hllp_pos).mpr ?_⟩
  calc C * ((p : ℝ) / yCutoff p) * Real.log (Real.log p)
    _ = (p : ℝ) * (16 * C * Real.log (Real.log p)) / Real.log p := by dsimp [yCutoff]; field_simp [hlogp_pos.ne']
    _ ≤ (p : ℝ) * (A * Real.log p) / Real.log p := by gcongr
    _ = A * (p : ℝ) := by field_simp [hlogp_pos.ne']

lemma threshold_log_log_cube_div_log {C c₀ : ℝ} (hC : 0 < C) (hc₀ : 0 < c₀) :
    ∃ P₀ : ℕ, 16 ≤ P₀ ∧ ∀ p : ℕ, P₀ ≤ p →
      C * (Real.log (Real.log p)) ^ 3 / Real.log p ≤ c₀ := by
  let threshold : ℝ := max (Real.exp 16) (Real.exp ((216 * C / c₀) ^ 2))
  refine ⟨max 16 (Nat.ceil threshold), le_max_left _ _, fun p hp ↦ ?_⟩
  have hp16 : 16 ≤ p := (le_max_left _ _).trans hp
  have hpR : threshold ≤ (p : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast (le_max_right 16 _).trans hp)
  have hp_pos : (0 : ℝ) < p := by positivity
  have h16_le : (16 : ℝ) ≤ Real.log p := (Real.le_log_iff_exp_le hp_pos).mpr ((le_max_left _ _).trans hpR)
  have hu_pos : 0 < Real.log p := by linarith
  have hsqrt_le : 216 * C / c₀ ≤ Real.sqrt (Real.log p) := by
    rw [← Real.sqrt_sq (by positivity : 0 ≤ 216 * C / c₀)]
    exact Real.sqrt_le_sqrt ((Real.le_log_iff_exp_le hp_pos).mpr ((le_max_right _ _).trans hpR))
  have hcube : (Real.log (Real.log p)) ^ 3 ≤ 216 * Real.sqrt (Real.log p) := by
    have hlog_u : Real.log (Real.log p) ≤ 6 * (Real.log p) ^ ((1 : ℝ) / 6) := by
      linarith [Real.log_le_rpow_div hu_pos.le (by norm_num : (0 : ℝ) < 1 / 6)]
    have h1 := pow_le_pow_left₀ (Real.log_nonneg (by linarith)) hlog_u 3
    have h2 : (6 * (Real.log p) ^ ((1 : ℝ) / 6)) ^ 3 = 216 * Real.sqrt (Real.log p) := by
      rw [mul_pow, show (6 : ℝ) ^ 3 = 216 by norm_num, Real.sqrt_eq_rpow,
        ← Real.rpow_natCast ((Real.log p) ^ ((1 : ℝ) / 6)) 3, ← Real.rpow_mul hu_pos.le]
      congr 2; norm_num
    linarith
  rw [div_le_iff₀ hu_pos]
  calc C * (Real.log (Real.log p)) ^ 3 ≤ (216 * C) * Real.sqrt (Real.log p) := by linarith [mul_le_mul_of_nonneg_left hcube hC.le]
    _ = c₀ * (216 * C / c₀) * Real.sqrt (Real.log p) := by field_simp [hc₀.ne']
    _ ≤ c₀ * Real.sqrt (Real.log p) * Real.sqrt (Real.log p) := by gcongr
    _ = c₀ * Real.log p := by rw [mul_assoc, Real.mul_self_sqrt hu_pos.le]

private lemma qstar_le_of_log_log_cube_bound {C_q c_q : ℝ} {p qstar : ℕ} (hp3 : 3 ≤ p)
    (hth : C_q * (Real.log (Real.log p)) ^ 3 / Real.log p ≤ c_q)
    (hle : (qstar : ℝ) ≤ C_q * Real.sqrt p * (Real.log (Real.log p)) ^ 2 / Real.log p) :
    (qstar : ℝ) ≤ c_q * Real.sqrt p / Real.log (Real.log p) := by
  have hlogp_pos : 0 < Real.log p := Real.log_pos (by exact_mod_cast (by omega : 1 < p))
  have hllp_pos : 0 < Real.log (Real.log p) := (log_log_ge_of_three_le hp3).2
  calc
    (qstar : ℝ) ≤ C_q * Real.sqrt p * (Real.log (Real.log p)) ^ 2 / Real.log p := hle
    _ = (C_q * (Real.log (Real.log p)) ^ 3 / Real.log p) *
          (Real.sqrt p / Real.log (Real.log p)) := by
        field_simp [hlogp_pos.ne', hllp_pos.ne']
    _ ≤ c_q * (Real.sqrt p / Real.log (Real.log p)) :=
        mul_le_mul_of_nonneg_right hth (by positivity)
    _ = c_q * Real.sqrt p / Real.log (Real.log p) := by ring

section SieveQStarH

variable (H : HypothesesH0ToH2)

private lemma sieve_qstar_loss_le {ε : ℝ} (hε : 0 < ε) :
    ∃ c_q : ℝ, 0 < c_q ∧ ∃ P₀ : ℕ, H.P₀ ≤ P₀ ∧ 16 ≤ P₀ ∧
      ∀ {p : ℕ} [Fact p.Prime] (_hp : P₀ ≤ p) (hp₀ : H.P₀ ≤ p) {d₀ : ZMod p} (hd₀ : d₀ ≠ 0)
        (U : AddSubgroup (H.E.twistCurve d₀).toAffine.Point)
        (m qstar : ℕ), 0 < m →
        (let G := (H.E.twistCurve d₀).toAffine.Point
         haveI : Finite G := finite_point_of_finite _
         m ∣ truncSpanNat (primeSetP1 G) (primeSetP2 G) (yCutoff p)) →
        (qstar = 1 ∨
          (let G := (H.E.twistCurve d₀).toAffine.Point
           haveI : Finite G := finite_point_of_finite _
           qstar.Prime ∧ qstar ∈ primeSetP2 G ∧ yCutoff p ≤ (qstar : ℝ) ∧
             (qstar : ℝ) ≤ c_q * Real.sqrt p / Real.log (Real.log p))) →
        Nat.Coprime qstar (Nat.card U) →
        Nat.Coprime (Nat.card ((H.E.twistCurve d₀).toAffine.Point ⧸ U)) (p * H.c_ker) →
        let hp₁ := H.good₁ p hp₀ Fact.out
        let hp₂ := H.good₂ p hp₀ Fact.out
        let G := (H.E.twistCurve d₀).toAffine.Point
        haveI : Finite G := finite_point_of_finite _
        let gK := H.C.g.map (Int.castRingHom (ZMod p))
        ((goodTSet gK d₀ \ spanSquarefreeSet H.ϕ₁ H.ϕ₂ hp₁ hp₂ hd₀ qstar).card : ℝ) ≤
          ε * mainTermT p (primeSetP1 G) (primeSetP2 G) m := by
  obtain ⟨C₅₄, _, h54_one⟩ := lemma_5_4_one H
  let C₅₄' := max C₅₄ 1; have hC₅₄'_pos : 0 < C₅₄' := by positivity
  obtain ⟨c₅, hc₅, h65_dvd⟩ := lemma_6_5_dvd
  let c_q : ℝ := (ε / 2) * c₅ / C₅₄'; have hc_q : 0 < c_q := by positivity
  obtain ⟨P_inv, hP_inv16, hthresh_inv⟩ := threshold_sieve_qstar_inv hC₅₄'_pos (mul_pos (half_pos hε) hc₅)
  refine ⟨c_q, hc_q, max H.P₀ P_inv, le_max_left _ _, hP_inv16.trans (le_max_right _ _), ?_⟩
  intro p _ hp hp₀ d₀ hd₀ U m qstar hm_pos hm_dvd hqstar hUq hcop hp₁ hp₂ G gK
  have : Finite G := finite_point_of_finite _
  have hp_inv : P_inv ≤ p := (le_max_right _ _).trans hp
  have hp3 : 3 ≤ p := by have := hP_inv16.trans hp_inv; omega
  have hP₁ : ∀ r ∈ primeSetP1 G, r.Prime := fun r hr ↦ (mem_primeSetP1_iff.mp hr).1
  have hP₂ : ∀ q ∈ primeSetP2 G, q.Prime := fun q hq ↦ (mem_primeSetP2_iff.mp hq).1
  have hT_nn := mainTermT_nonneg p (fun r hr ↦ (hP₁ r hr).one_le) (fun q hq ↦ (hP₂ q hq).one_le) m
  rcases hqstar with rfl | ⟨hq_p, hq_P₂, hq_ge, hq_le⟩
  · rw [spanSquarefreeSet_one, Finset.sdiff_self, Finset.card_empty]; simpa using mul_nonneg hε.le hT_nn
  · have hq_pf : qstar.primeFactors = {qstar} := hq_p.primeFactors
    have h54 := h54_one hp₀ hd₀ U qstar hq_p.pos hq_p.squarefree
      (by rw [hq_pf]; exact Finset.singleton_subset_iff.mpr hq_P₂) hUq hcop
    dsimp only at h54; rw [hq_pf, Finset.sum_singleton, Finset.sum_singleton] at h54
    obtain ⟨hy3, hinv_bd⟩ := hthresh_inv p hp_inv
    have hT := h65_dvd H.E hp3 hp₁.elliptic_good hd₀ m hm_pos hm_dvd
    have h1 : C₅₄' * ((p : ℝ) * (qstar : ℝ)⁻¹) ≤ (ε / 2) * mainTermT p (primeSetP1 G) (primeSetP2 G) m :=
      calc C₅₄' * ((p : ℝ) * (qstar : ℝ)⁻¹)
        _ ≤ C₅₄' * ((p : ℝ) / yCutoff p) := by rw [div_eq_mul_inv]; gcongr
        _ ≤ ((ε / 2) * c₅) * (p : ℝ) / Real.log (Real.log p) := hinv_bd
        _ = (ε / 2) * (c₅ * (p : ℝ) / Real.log (Real.log p)) := by ring
        _ ≤ (ε / 2) * mainTermT p (primeSetP1 G) (primeSetP2 G) m := mul_le_mul_of_nonneg_left hT (half_pos hε).le
    have h2 : C₅₄' * (Real.sqrt p * (qstar : ℝ)) ≤ (ε / 2) * mainTermT p (primeSetP1 G) (primeSetP2 G) m :=
      calc C₅₄' * (Real.sqrt p * (qstar : ℝ))
        _ ≤ C₅₄' * (Real.sqrt p * (c_q * Real.sqrt p / Real.log (Real.log p))) := by gcongr
        _ = ((ε / 2) * c₅) * (Real.sqrt p * Real.sqrt p) / Real.log (Real.log p) := by dsimp [c_q]; field_simp [hC₅₄'_pos.ne']
        _ = (ε / 2) * (c₅ * (p : ℝ) / Real.log (Real.log p)) := by rw [Real.mul_self_sqrt (by positivity)]; ring
        _ ≤ (ε / 2) * mainTermT p (primeSetP1 G) (primeSetP2 G) m := by gcongr
    have h54' := h54.trans (mul_le_mul_of_nonneg_right (le_max_left C₅₄ 1) (by positivity))
    linarith [show C₅₄' * ((p : ℝ) * (qstar : ℝ)⁻¹ + Real.sqrt p * (qstar : ℝ)) =
      C₅₄' * ((p : ℝ) * (qstar : ℝ)⁻¹) + C₅₄' * (Real.sqrt p * (qstar : ℝ)) by ring]

/-- **Zero-external-class sieve through `q*`**: once `q* = 1 ∨ q* ≤ c_q * √p / log log p`,
`#A_{m * k * q*} ≥ (1/8) * T(m) ≫ p / log log p` (NO external classes). -/
theorem prop_6_8_sieve_qstar_of_subgroup :
    ∃ c_q : ℝ, 0 < c_q ∧ ∃ c : ℝ, 0 < c ∧ ∃ P₀ : ℕ, H.P₀ ≤ P₀ ∧ 16 ≤ P₀ ∧
      ∀ {p : ℕ} [Fact p.Prime] (_hp : P₀ ≤ p) (hp₀ : H.P₀ ≤ p) {d₀ : ZMod p} (hd₀ : d₀ ≠ 0)
        (U : AddSubgroup (H.E.twistCurve d₀).toAffine.Point)
        (m k qstar : ℕ), 0 < m →
        (let G := (H.E.twistCurve d₀).toAffine.Point
         haveI : Finite G := finite_point_of_finite _
         m ∣ truncSpanNat (primeSetP1 G) (primeSetP2 G) (yCutoff p)) →
        0 < k → Squarefree k →
        (let G := (H.E.twistCurve d₀).toAffine.Point
         haveI : Finite G := finite_point_of_finite _
         k.primeFactors ⊆ primeSetP2 G) →
        (let G := (H.E.twistCurve d₀).toAffine.Point
         haveI : Finite G := finite_point_of_finite _
         ∀ q ∈ k.primeFactors, yCutoff p ≤ (q : ℝ) ∧ q < maxLargeP2 (primeSetP2 G) (yCutoff p)) →
        (qstar = 1 ∨
          (let G := (H.E.twistCurve d₀).toAffine.Point
           haveI : Finite G := finite_point_of_finite _
           qstar.Prime ∧ qstar ∈ primeSetP2 G ∧ yCutoff p ≤ (qstar : ℝ) ∧
             (qstar : ℝ) ≤ c_q * Real.sqrt p / Real.log (Real.log p))) →
        Nat.Coprime (m * k * qstar) (Nat.card U) →
        Nat.Coprime (Nat.card ((H.E.twistCurve d₀).toAffine.Point ⧸ U)) (p * H.c_ker) →
        let hp₁ := H.good₁ p hp₀ Fact.out
        let hp₂ := H.good₂ p hp₀ Fact.out
        let G := (H.E.twistCurve d₀).toAffine.Point
        haveI : Finite G := finite_point_of_finite _
        ((1 / 8 : ℝ) * mainTermT p (primeSetP1 G) (primeSetP2 G) m ≤
          ((spanSquarefreeSet H.ϕ₁ H.ϕ₂ hp₁ hp₂ hd₀ (m * k * qstar)).card : ℝ)) ∧
        (c * (p : ℝ) / Real.log (Real.log p) ≤
          ((spanSquarefreeSet H.ϕ₁ H.ϕ₂ hp₁ hp₂ hd₀ (m * k * qstar)).card : ℝ)) := by
  obtain ⟨c₅, hc₅, h65_dvd⟩ := lemma_6_5_dvd
  obtain ⟨P₆₈, hP₆₈, _, h68⟩ := prop_6_8_of_subgroup_quarter_mainTerm H
  obtain ⟨c_q, hc_q, P_q, _, hPq16, hq_loss⟩ := sieve_qstar_loss_le H (by norm_num : (0 : ℝ) < 1 / 8)
  refine ⟨c_q, hc_q, c₅ / 8, by positivity, max P₆₈ P_q, hP₆₈.trans (le_max_left _ _), hPq16.trans (le_max_right _ _), ?_⟩
  intro p _ hp hp₀ d₀ hd₀ U m k qstar hm_pos hm_dvd hk_pos hk_sq hk_P₂ hk_rng hqstar hUmkq hcop hp₁ hp₂ G
  have : Finite G := finite_point_of_finite _
  have hp_q : P_q ≤ p := (le_max_right _ _).trans hp
  have hp3 : 3 ≤ p := by have := hPq16.trans hp_q; omega
  have hA_mk := h68 ((le_max_left _ _).trans hp) hp₀ hd₀ U m k hm_pos hm_dvd hk_pos hk_sq hk_P₂ hk_rng
    (hUmkq.coprime_dvd_left (dvd_mul_right (m * k) qstar)) hcop
  have hloss := hq_loss hp_q hp₀ hd₀ U m qstar hm_pos hm_dvd hqstar (hUmkq.coprime_dvd_left (dvd_mul_left qstar (m * k))) hcop
  dsimp only at hA_mk hloss
  have hq_pos : 0 < qstar := hqstar.elim (fun h ↦ h ▸ Nat.one_pos) (fun h ↦ h.1.pos)
  have hsdiff_sub : spanSquarefreeSet H.ϕ₁ H.ϕ₂ hp₁ hp₂ hd₀ (m * k) \ spanSquarefreeSet H.ϕ₁ H.ϕ₂ hp₁ hp₂ hd₀ (m * k * qstar) ⊆
      goodTSet (H.C.g.map (Int.castRingHom (ZMod p))) d₀ \ spanSquarefreeSet H.ϕ₁ H.ϕ₂ hp₁ hp₂ hd₀ qstar := fun t ht ↦ by
    rw [Finset.mem_sdiff, spanSquarefreeSet_mul H.ϕ₁ H.ϕ₂ hp₁ hp₂ hd₀ (mul_pos hm_pos hk_pos).ne' hq_pos.ne', Finset.mem_inter] at ht
    exact Finset.mem_sdiff.mpr ⟨(Finset.mem_filter.mp ht.1).1, fun htq ↦ ht.2 ⟨ht.1, htq⟩⟩
  have hsdiff_card : ((spanSquarefreeSet H.ϕ₁ H.ϕ₂ hp₁ hp₂ hd₀ (m * k) \
      spanSquarefreeSet H.ϕ₁ H.ϕ₂ hp₁ hp₂ hd₀ (m * k * qstar)).card : ℝ) ≤ (1 / 8 : ℝ) * mainTermT p (primeSetP1 G) (primeSetP2 G) m :=
    (show ((_ : ℕ) : ℝ) ≤ _ from by exact_mod_cast Finset.card_le_card hsdiff_sub).trans hloss
  have hreal : ((spanSquarefreeSet H.ϕ₁ H.ϕ₂ hp₁ hp₂ hd₀ (m * k)).card : ℝ) ≤
      ((spanSquarefreeSet H.ϕ₁ H.ϕ₂ hp₁ hp₂ hd₀ (m * k) \ spanSquarefreeSet H.ϕ₁ H.ϕ₂ hp₁ hp₂ hd₀ (m * k * qstar)).card : ℝ) +
        ((spanSquarefreeSet H.ϕ₁ H.ϕ₂ hp₁ hp₂ hd₀ (m * k * qstar)).card : ℝ) := by exact_mod_cast Finset.card_le_card_sdiff_add_card
  have h18 : (1 / 8 : ℝ) * mainTermT p (primeSetP1 G) (primeSetP2 G) m ≤ ((spanSquarefreeSet H.ϕ₁ H.ϕ₂ hp₁ hp₂ hd₀ (m * k * qstar)).card : ℝ) := by linarith
  have hT := h65_dvd H.E hp3 hp₁.elliptic_good hd₀ m hm_pos hm_dvd
  refine ⟨h18, ?_⟩
  rw [show c₅ / 8 * (p : ℝ) / Real.log (Real.log p) = (1 / 8 : ℝ) * (c₅ * (p : ℝ) / Real.log (Real.log p)) by ring]
  exact (mul_le_mul_of_nonneg_left hT (by norm_num)).trans h18

/-- General `(H0)-(H2)` + subgroup `U` sieve through ALL primes `ℓ | #G` (NO external classes)
given an upper bound `q* ≤ C_q * √p (log log p)² / log p` whenever `q* ≠ 1`. -/
theorem prop_6_8_of_subgroup_and_maxP2_bound
    {C_q : ℝ} (hC_q : 0 < C_q) :
    ∃ c : ℝ, 0 < c ∧ ∃ P₀ : ℕ, H.P₀ ≤ P₀ ∧ 16 ≤ P₀ ∧
      ∀ {p : ℕ} [Fact p.Prime] (_hp : P₀ ≤ p) (hp₀ : H.P₀ ≤ p) {d₀ : ZMod p} (hd₀ : d₀ ≠ 0)
        (U : AddSubgroup (H.E.twistCurve d₀).toAffine.Point),
        (let G := (H.E.twistCurve d₀).toAffine.Point
         haveI : Finite G := finite_point_of_finite _
         Nat.Coprime (Nat.card G) (Nat.card U) ∧
         Nat.Coprime (Nat.card (G ⧸ U)) (p * H.c_ker) ∧
         (maxLargeP2 (primeSetP2 G) (yCutoff p) = 1 ∨
           (maxLargeP2 (primeSetP2 G) (yCutoff p) : ℝ) ≤
             C_q * Real.sqrt p * (Real.log (Real.log p)) ^ 2 / Real.log p)) →
        let hp₁ := H.good₁ p hp₀ Fact.out
        let hp₂ := H.good₂ p hp₀ Fact.out
        let G := (H.E.twistCurve d₀).toAffine.Point
        haveI : Finite G := finite_point_of_finite _
        c * (p : ℝ) / Real.log (Real.log p) ≤
          ((spanSquarefreeSet H.ϕ₁ H.ϕ₂ hp₁ hp₂ hd₀ (Nat.card G)).card : ℝ) := by
  obtain ⟨c_q, hc_q, c, hc, P₆₈, hP₆₈, hP₆₈16, h68q⟩ := prop_6_8_sieve_qstar_of_subgroup H
  obtain ⟨P_t, hPt16, ht⟩ := threshold_log_log_cube_div_log hC_q hc_q
  refine ⟨c, hc, max P₆₈ P_t, hP₆₈.trans (le_max_left _ _), hP₆₈16.trans (le_max_left _ _), ?_⟩
  intro p _ hp hp₀ d₀ hd₀ U hcond hp₁ hp₂ G
  have : Finite G := finite_point_of_finite _
  have hp_t : P_t ≤ p := (le_max_right _ _).trans hp
  have hp3 : 3 ≤ p := by have := hPt16.trans hp_t; omega
  rcases hcond with ⟨hGU, hcop, hq_bd⟩
  obtain ⟨_, hdisj, hunion⟩ := remark_3_6_partition H.E hp3 hp₁.elliptic_good hd₀
  have hP₁ : ∀ r ∈ primeSetP1 G, r.Prime := fun r hr ↦ (mem_primeSetP1_iff.mp hr).1
  have hP₂ : ∀ q ∈ primeSetP2 G, q.Prime := fun q hq ↦ (mem_primeSetP2_iff.mp hq).1
  let m := truncSpanNat (primeSetP1 G) (primeSetP2 G) (yCutoff p)
  let k := midP2Part (primeSetP2 G) (yCutoff p); let qstar := maxLargeP2 (primeSetP2 G) (yCutoff p)
  have hm_pos := truncSpanNat_pos (X := yCutoff p) hP₁ hP₂; have hk_pos := midP2Part_pos hP₂ (yCutoff p)
  have hqstar_cond : qstar = 1 ∨
      (qstar.Prime ∧ qstar ∈ primeSetP2 G ∧ yCutoff p ≤ (qstar : ℝ) ∧ (qstar : ℝ) ≤ c_q * Real.sqrt p / Real.log (Real.log p)) := by
    rcases maxLargeP2_spec hP₂ (yCutoff p) with h1 | ⟨hq_p, hq_P₂, hq_ge⟩
    · exact Or.inl h1
    · rcases hq_bd with h1 | hle; · exact Or.inl h1
      · exact Or.inr ⟨hq_p, hq_P₂, hq_ge, qstar_le_of_log_log_cube_bound hp3 (ht p hp_t) hle⟩
  have hpf_eq : (m * k * qstar).primeFactors = (Nat.card G).primeFactors := by
    have h1 := truncSpanNatWithout_mul_mid_mul_max_primeFactors (Λ := ∅) hP₁ hP₂ hdisj (yCutoff p)
    rw [Finset.sdiff_empty, hunion] at h1; simpa [m, k, qstar, truncSpanNat_eq_without_empty] using h1
  have hUmkq := coprime_of_primeFactors_subset (mul_ne_zero (mul_ne_zero hm_pos.ne' hk_pos.ne') (maxLargeP2_pos hP₂ (yCutoff p)).ne') hpf_eq.subset hGU
  have hres := (h68q ((le_max_left _ _).trans hp) hp₀ hd₀ U m k qstar hm_pos dvd_rfl hk_pos
    (midP2Part_squarefree hP₂ _) (midP2Part_primeFactors_subset hP₂ _)
    (by simpa [k] using midP2Part_sdiff_rng (Λ := ∅) hP₂ (yCutoff p)) hqstar_cond hUmkq hcop).2
  simpa [spanSquarefreeSet_eq_of_primeFactors_eq H.ϕ₁ H.ϕ₂ hp₁ hp₂ hd₀ hpf_eq.symm] using hres

end SieveQStarH
end SieveQStar
end SmallAndLargePrimes

/-! ## Section 6.4: Schoof's Bound (`lemma_6_9`), `theorem_6_1`, and `prop_6_11` -/

section NonCMGeneration

private lemma threshold_div_log_log_gt (B : ℝ) {c : ℝ} (hc : 0 < c) :
    ∃ P₀ : ℕ, 16 ≤ P₀ ∧ ∀ p : ℕ, P₀ ≤ p → B < c * (p : ℝ) / Real.log (Real.log p) := by
  let M : ℝ := max B 0 + 1; have hM_pos : 0 < M := by positivity
  have hB_lt : B < M := by dsimp [M]; linarith [le_max_left B 0]
  refine ⟨max 16 (Nat.ceil ((2 * M / c) ^ 2)), le_max_left _ _, fun p hp ↦ ?_⟩
  have hp16 : 16 ≤ p := (le_max_left _ _).trans hp; have hp_pos : (0 : ℝ) < p := by positivity
  have hsqrt_ge : 2 * M / c ≤ Real.sqrt p := by
    have hceil : (2 * M / c) ^ 2 ≤ (p : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast (le_max_right 16 _).trans hp)
    have h1 := Real.sqrt_le_sqrt hceil
    rwa [Real.sqrt_sq (by positivity)] at h1
  have hsqrt_pos : 0 < Real.sqrt p := Real.sqrt_pos.mpr hp_pos
  have hlogp_pos : 0 < Real.log p := Real.log_pos (by exact_mod_cast (by omega : 1 < p))
  have hlogp_lt : Real.log p < 2 * Real.sqrt p := by
    have hsq : Real.log p = Real.log (Real.sqrt p * Real.sqrt p) := by rw [Real.mul_self_sqrt hp_pos.le]
    rw [Real.log_mul hsqrt_pos.ne' hsqrt_pos.ne'] at hsq; linarith [Real.log_le_sub_one_of_pos hsqrt_pos]
  have hllp_lt : Real.log (Real.log p) < 2 * Real.sqrt p := by linarith [Real.log_le_sub_one_of_pos hlogp_pos]
  have hllp_pos : 0 < Real.log (Real.log p) := (log_log_ge_of_three_le (by omega)).2
  have hdiv_gt : c * (p : ℝ) / (2 * Real.sqrt p) < c * (p : ℝ) / Real.log (Real.log p) :=
    div_lt_div_of_pos_left (mul_pos hc hp_pos) hllp_pos hllp_lt
  have hdiv_eq : c * (p : ℝ) / (2 * Real.sqrt p) = (c / 2) * Real.sqrt p := by
    calc c * (p : ℝ) / (2 * Real.sqrt p)
      _ = c * (Real.sqrt p * Real.sqrt p) / (2 * Real.sqrt p) := by rw [Real.mul_self_sqrt hp_pos.le]
      _ = (c / 2) * Real.sqrt p := by field_simp [hsqrt_pos.ne']
  have hM_le : M ≤ (c / 2) * Real.sqrt p :=
    (mul_le_mul_of_nonneg_left hsqrt_ge (by positivity)).trans_eq' (by field_simp [hc.ne'])
  linarith

section Lemma69

variable (E : EllipticModelℤ) (hnoncm : E.IsNonCM)
include hnoncm

/-- Product form of **Lemma 6.9**:
`∏ q ∈ P₂, q ≪_E √p (log log p)² / log p` uniformly over non-zero twists `d₀ ∈ 𝔽_p^×`. -/
lemma lemma_6_9_prod :
    ∃ C : ℝ, 0 < C ∧ ∃ P₀ : ℕ, 16 ≤ P₀ ∧
      ∀ {p : ℕ} [Fact p.Prime], P₀ ≤ p → (hp_good : E.HasGoodReductionAt p) →
        ∀ {d₀ : ZMod p} (hd₀ : d₀ ≠ 0),
          haveI : (E.toWeierstrassCurve (ZMod p)).IsElliptic := E.isElliptic_zmod hp_good
          haveI : (E.twistCurve d₀).IsElliptic := isElliptic_twist_of_isElliptic E hd₀
          let G := (E.twistCurve d₀).toAffine.Point
          haveI : Finite G := finite_point_of_finite _
          ∏ q ∈ primeSetP2 G, (q : ℝ) ≤
            C * Real.sqrt p * (Real.log (Real.log p)) ^ 2 / Real.log p := by
  obtain ⟨C_S, hC_S, P_S, hSchoof⟩ := Kummer.schoof_exponent_lower_bound E hnoncm
  refine ⟨4 / C_S, by positivity, max 16 P_S, le_max_left _ _, ?_⟩
  intro p _ hp hp_good d₀ hd₀ G
  have : (E.toWeierstrassCurve (ZMod p)).IsElliptic := E.isElliptic_zmod hp_good
  have : (E.twistCurve d₀).IsElliptic := isElliptic_twist_of_isElliptic E hd₀
  have : Finite G := finite_point_of_finite _
  have hp16 : 16 ≤ p := (le_max_left _ _).trans hp; have hp3 : 3 ≤ p := by omega
  have hp_pos : (0 : ℝ) < p := by positivity
  have hsqrt_pos : 0 < Real.sqrt p := Real.sqrt_pos.mpr hp_pos
  have hlogp_pos : 0 < Real.log p := Real.log_pos (by exact_mod_cast (by omega : 1 < p))
  have hllp_pos : 0 < Real.log (Real.log p) := (log_log_ge_of_three_le hp3).2
  have hSch := hSchoof p ((le_max_right _ _).trans hp) hp_good (Units.mk0 d₀ hd₀)
  change C_S * Real.sqrt p * Real.log p / (Real.log (Real.log p)) ^ 2 ≤ (AddMonoid.exponent G : ℝ) at hSch
  obtain ⟨n₁, n₂, hn₁, hdvd₁₂, ⟨e⟩⟩ := elliptic_zmod_structure hp3 (E.twistCurve d₀)
  obtain ⟨hcard, hexp, _, hprod_dvd, _, _⟩ := elliptic_zmod_n1_n2_props hp3 (E.twistCurve d₀) hn₁ hdvd₁₂ e
  have hn₂_ge : C_S * Real.sqrt p * Real.log p / (Real.log (Real.log p)) ^ 2 ≤ (n₂ : ℝ) := hexp ▸ hSch
  let Q : ℝ := ∏ q ∈ primeSetP2 G, (q : ℝ)
  have hQ_le_n₁ : Q ≤ (n₁ : ℝ) := by simpa only [Q, Nat.cast_prod] using (Nat.cast_le (α := ℝ).mpr (Nat.le_of_dvd hn₁ hprod_dvd))
  have hQ_mul_n₂ : Q * (n₂ : ℝ) ≤ 4 * (p : ℝ) := calc
    Q * (n₂ : ℝ) ≤ (n₁ : ℝ) * (n₂ : ℝ) := mul_le_mul_of_nonneg_right hQ_le_n₁ (by positivity)
    _ = (Nat.card G : ℝ) := by exact_mod_cast hcard.symm
    _ ≤ 4 * (p : ℝ) := elliptic_zmod_card_le_four_mul p (E.twistCurve d₀)
  have hQ_mul_den := (mul_le_mul_of_nonneg_left hn₂_ge (by positivity)).trans hQ_mul_n₂
  calc Q ≤ (4 * (p : ℝ)) / (C_S * Real.sqrt p * Real.log p / (Real.log (Real.log p)) ^ 2) := (le_div_iff₀ (by positivity)).mpr hQ_mul_den
    _ = (4 * (Real.sqrt p * Real.sqrt p)) / (C_S * Real.sqrt p * Real.log p / (Real.log (Real.log p)) ^ 2) := by rw [Real.mul_self_sqrt hp_pos.le]
    _ = (4 / C_S) * Real.sqrt p * (Real.log (Real.log p)) ^ 2 / Real.log p := by field_simp [hC_S.ne', hsqrt_pos.ne', hlogp_pos.ne', hllp_pos.ne']

/-- **Lemma 6.9**: for non-CM `E/ℚ`, every prime `q ∈ P₂` satisfies
`q ≪_E √p (log log p)² / log p` uniformly over non-zero twists `d₀ ∈ 𝔽_p^×`. -/
lemma lemma_6_9 :
    ∃ C : ℝ, 0 < C ∧ ∃ P₀ : ℕ, 16 ≤ P₀ ∧
      ∀ {p : ℕ} [Fact p.Prime], P₀ ≤ p → (hp_good : E.HasGoodReductionAt p) →
        ∀ {d₀ : ZMod p} (hd₀ : d₀ ≠ 0),
          haveI : (E.toWeierstrassCurve (ZMod p)).IsElliptic := E.isElliptic_zmod hp_good
          haveI : (E.twistCurve d₀).IsElliptic := isElliptic_twist_of_isElliptic E hd₀
          let G := (E.twistCurve d₀).toAffine.Point
          haveI : Finite G := finite_point_of_finite _
          ∀ q ∈ primeSetP2 G,
            (q : ℝ) ≤ C * Real.sqrt p * (Real.log (Real.log p)) ^ 2 / Real.log p := by
  obtain ⟨C, hC, P₀, hP₀16, hprod⟩ := lemma_6_9_prod E hnoncm
  refine ⟨C, hC, P₀, hP₀16, ?_⟩
  intro p _ hp hp_good d₀ hd₀ G q hq
  have : (E.toWeierstrassCurve (ZMod p)).IsElliptic := E.isElliptic_zmod hp_good
  have : (E.twistCurve d₀).IsElliptic := isElliptic_twist_of_isElliptic E hd₀
  have : Finite G := finite_point_of_finite _
  have hP₂ : ∀ r ∈ primeSetP2 G, r.Prime := fun r hr ↦ (mem_primeSetP2_iff.mp hr).1
  have hq_le_prod : (q : ℝ) ≤ ∏ r ∈ primeSetP2 G, (r : ℝ) := by
    simpa only [Nat.cast_prod] using (Nat.cast_le (α := ℝ).mpr
      (Nat.le_of_dvd (prod_primes_pos hP₂) (Finset.dvd_prod_of_mem _ hq)))
  exact hq_le_prod.trans (hprod hp hp_good hd₀)

end Lemma69

section Thm61AndProp611

variable (H : HypothesesH0ToH2)

/-- General `(H0)-(H2)` + subgroup `U` counting conclusion of **Theorem 6.1**
(`#A_n ≥ c p / log log p` for `n = #G`). -/
theorem theorem_6_1_count_of_subgroup (hnoncm : H.E.IsNonCM) :
    ∃ c : ℝ, 0 < c ∧ ∃ P₀ : ℕ, H.P₀ ≤ P₀ ∧ 16 ≤ P₀ ∧
      ∀ {p : ℕ} [Fact p.Prime] (_hp : P₀ ≤ p) (hp₀ : H.P₀ ≤ p) {d₀ : ZMod p} (hd₀ : d₀ ≠ 0)
        (U : AddSubgroup (H.E.twistCurve d₀).toAffine.Point),
        (let G := (H.E.twistCurve d₀).toAffine.Point
         haveI : Finite G := finite_point_of_finite _
         Nat.Coprime (Nat.card G) (Nat.card U) ∧
         Nat.Coprime (Nat.card (G ⧸ U)) (p * H.c_ker)) →
        let hp₁ := H.good₁ p hp₀ Fact.out
        let hp₂ := H.good₂ p hp₀ Fact.out
        let G := (H.E.twistCurve d₀).toAffine.Point
        haveI : Finite G := finite_point_of_finite _
        c * (p : ℝ) / Real.log (Real.log p) ≤
          ((spanSquarefreeSet H.ϕ₁ H.ϕ₂ hp₁ hp₂ hd₀ (Nat.card G)).card : ℝ) := by
  obtain ⟨C_q, hC_q, P₆₉, _, h69⟩ := lemma_6_9 H.E hnoncm
  obtain ⟨c, hc, P₆₈, hP₆₈, hP₆₈16, h68⟩ := prop_6_8_of_subgroup_and_maxP2_bound H hC_q
  refine ⟨c, hc, max P₆₈ P₆₉, hP₆₈.trans (le_max_left _ _),
    hP₆₈16.trans (le_max_left _ _), ?_⟩
  intro p _ hp hp₀ d₀ hd₀ U ⟨hGU, hcop⟩ hp₁ hp₂ G
  have : Finite G := finite_point_of_finite _
  have hP₂ : ∀ q ∈ primeSetP2 G, q.Prime := fun q hq ↦ (mem_primeSetP2_iff.mp hq).1
  have hq_bd : maxLargeP2 (primeSetP2 G) (yCutoff p) = 1 ∨
      (maxLargeP2 (primeSetP2 G) (yCutoff p) : ℝ) ≤
        C_q * Real.sqrt p * (Real.log (Real.log p)) ^ 2 / Real.log p :=
    (maxLargeP2_spec hP₂ (yCutoff p)).imp_right fun ⟨_, hq_P₂, _⟩ ↦
      h69 ((le_max_right _ _).trans hp) hp₁.elliptic_good hd₀ _ hq_P₂
  exact h68 ((le_max_left _ _).trans hp) hp₀ hd₀ U ⟨hGU, hcop, hq_bd⟩

section Thm61H3

variable (h3 : HypothesisH3 H) (hnoncm : H.E.IsNonCM)
include h3 hnoncm

/-- Counting conclusion of **Theorem 6.1** under `(H0)-(H3)`. -/
theorem theorem_6_1_count :
    ∃ c : ℝ, 0 < c ∧ ∃ P₀ : ℕ, H.P₀ ≤ P₀ ∧ 16 ≤ P₀ ∧
      ∀ {p : ℕ} [Fact p.Prime] (_hp : P₀ ≤ p) (hp₀ : H.P₀ ≤ p) {d₀ : ZMod p} (hd₀ : d₀ ≠ 0),
        ¬ p ∣ Nat.card (H.E.twistCurve d₀).toAffine.Point →
        let hp₁ := H.good₁ p hp₀ Fact.out
        let hp₂ := H.good₂ p hp₀ Fact.out
        let G := (H.E.twistCurve d₀).toAffine.Point
        haveI : Finite G := finite_point_of_finite _
        c * (p : ℝ) / Real.log (Real.log p) ≤
          ((spanSquarefreeSet H.ϕ₁ H.ϕ₂ hp₁ hp₂ hd₀ (Nat.card G)).card : ℝ) := by
  obtain ⟨c, hc, P₀, hP₀, hP₀16, hcnt⟩ := theorem_6_1_count_of_subgroup H hnoncm
  refine ⟨c, hc, P₀, hP₀, hP₀16, ?_⟩
  intro p _ hp hp₀ d₀ hd₀ hp_ndvd hp₁ hp₂ G
  have : Finite G := finite_point_of_finite _
  exact hcnt hp hp₀ hd₀ ⊥ ⟨by simp, coprime_quot_bot_of_h3 h3 hp_ndvd⟩

/-- **Theorem 6.1**: for non-CM `E/ℚ` under `(H0)-(H3)`, there exist
`c > 0` and `P₀ ≥ 7` such that for all primes `p ≥ P₀` and `d₀ ∈ 𝔽_p^×` with `p ∤ #E_{d₀}(𝔽_p)`:
1. `#A_{#G} ≥ c p / log log p`;
2. there exists `t₀ ∈ A_{#G}` where `ϕ₁` is unramified at `c_{t₀}` and `ϕ₁(c_{t₀}), ϕ₂(c_{t₀})`
   generate `E_{d₀}(𝔽_p)`. -/
theorem theorem_6_1 :
    ∃ c : ℝ, 0 < c ∧ ∃ P₀ : ℕ, 7 ≤ P₀ ∧
      ∀ {p : ℕ} [Fact p.Prime], P₀ ≤ p →
        ∀ {d₀ : ZMod p} (hd₀ : d₀ ≠ 0),
          ¬ p ∣ Nat.card (H.E.twistCurve d₀).toAffine.Point →
          ∃ (hp₁ : H.ϕ₁.HasGoodReductionAt p) (hp₂ : H.ϕ₂.HasGoodReductionAt p),
            haveI : (H.E.toWeierstrassCurve (ZMod p)).IsElliptic :=
              H.E.isElliptic_zmod hp₁.elliptic_good
            haveI : (H.E.twistCurve d₀).IsElliptic := isElliptic_twist_of_isElliptic H.E hd₀
            c * (p : ℝ) / Real.log (Real.log p) ≤
              ((spanSquarefreeSet H.ϕ₁ H.ϕ₂ hp₁ hp₂ hd₀
                (Nat.card (H.E.twistCurve d₀).toAffine.Point)).card : ℝ) ∧
            ∃ (t₀ : ZMod p)
              (ht₀ : t₀ ∈ spanSquarefreeSet H.ϕ₁ H.ϕ₂ hp₁ hp₂ hd₀
                (Nat.card (H.E.twistCurve d₀).toAffine.Point)),
              let ct := chosenPoint (H.C.g.map (Int.castRingHom (ZMod p))) d₀
                (Finset.mem_filter.mp ht₀).1
              H.ϕ₁.IsUnramifiedAt hp₁ hd₀ ct ∧
              (AddSubgroup.zmultiples (evalPointZMod H.ϕ₁ hp₁ hd₀ ct) ⊔
                  AddSubgroup.zmultiples (evalPointZMod H.ϕ₂ hp₂ hd₀ ct) = ⊤) ∧
              (AddSubgroup.closure
                ({evalPointZMod H.ϕ₁ hp₁ hd₀ ct, evalPointZMod H.ϕ₂ hp₂ hd₀ ct} :
                  Set (H.E.twistCurve d₀).toAffine.Point) = ⊤) := by
  obtain ⟨c, hc, P_cnt, hP_cntH, hP_cnt16, hcnt⟩ := theorem_6_1_count H h3 hnoncm
  obtain ⟨P_ram, _, hram⟩ := threshold_div_log_log_gt (ramificationBadBound H.ϕ₁ : ℝ) hc
  let P₀ : ℕ := max (max P_cnt P_ram) (oddMorphismDeg H.ϕ₁ + 1)
  refine ⟨c, hc, P₀, by omega, ?_⟩
  intro p _ hp d₀ hd₀ hp_ndvd
  obtain ⟨⟨hp_cnt, hp_ram⟩, hdeg1⟩ := by simpa only [P₀, max_le_iff] using hp
  have hp₀ : H.P₀ ≤ p := hP_cntH.trans hp_cnt
  have hp₁ := H.good₁ p hp₀ Fact.out; have hp₂ := H.good₂ p hp₀ Fact.out
  have : (H.E.toWeierstrassCurve (ZMod p)).IsElliptic := H.E.isElliptic_zmod hp₁.elliptic_good
  have : (H.E.twistCurve d₀).IsElliptic := isElliptic_twist_of_isElliptic H.E hd₀
  let G := (H.E.twistCurve d₀).toAffine.Point; have : Finite G := finite_point_of_finite _
  have hcard_ge := hcnt hp_cnt hp₀ hd₀ hp_ndvd; dsimp only at hcard_ge
  have hcard_gt : ramificationBadBound H.ϕ₁ < (spanSquarefreeSet H.ϕ₁ H.ϕ₂ hp₁ hp₂ hd₀ (Nat.card G)).card := by
    exact_mod_cast (hram p hp_ram).trans_le hcard_ge
  obtain ⟨t₀, ht₀, _, hunr⟩ := exists_unramified_mem_of_card_gt H.ϕ₁ hp₁ (by omega) hd₀ _
    (fun t ht ↦ (Finset.mem_filter.mp ht).1) hcard_gt
  obtain ⟨hsup, hcl⟩ := span_eq_top_of_mem_spanSquarefreeSet H.ϕ₁ H.ϕ₂ hp₁ hp₂ hd₀ ht₀
  exact ⟨hp₁, hp₂, hcard_ge, t₀, ht₀, hunr, hsup, hcl⟩

/-- Convenient `p`-adic lifting corollary of **Theorem 6.1**:
under `(H0)-(H3)` for non-CM `E/ℚ`, for sufficiently large primes `p` and `d ∈ ℤ_p^×` with
`p ∤ #E_{d₀}(𝔽_p)`, any `s ≡ s₀ (mod p²)` gives a dense quadratic twist `D = g(s)` in the same
`ℚ_p`-square class as `d`. -/
theorem theorem_6_1_padic_dense :
    ∃ P₀ : ℕ, 7 ≤ P₀ ∧
      ∀ {p : ℕ} [Fact p.Prime], P₀ ≤ p →
        ∀ (d : ℚ_[p]) (hd : d ≠ 0) (hdv : d.valuation = 0),
          ¬ p ∣ Nat.card (H.E.twistCurve (padicUnitMod d hd hdv)).toAffine.Point →
          ∃ s₀ : ℤ, ∀ s : ℤ, (p : ℤ) ^ 2 ∣ s - s₀ →
            let D : ℚ := ((H.C.g.eval s : ℤ) : ℚ)
            D ≠ 0 ∧ IsSquare (d / (D : ℚ_[p])) ∧ IsPadicDenseTwist H.E p D := by
  obtain ⟨_, _, P₀, hP₇, h61⟩ := theorem_6_1 H h3 hnoncm
  refine ⟨P₀, hP₇, ?_⟩
  intro p _ hp d hd hdv hp_ndvd
  obtain ⟨hp₁, hp₂, _, t₀, ht₀, hunr, _, _⟩ := h61 hp (padicUnitMod_ne_zero d hd hdv) hp_ndvd
  have : (H.E.toWeierstrassCurve (ZMod p)).IsElliptic := H.E.isElliptic_zmod hp₁.elliptic_good
  have : (H.E.twistCurve (padicUnitMod d hd hdv)).IsElliptic :=
    isElliptic_twist_of_isElliptic H.E (padicUnitMod_ne_zero d hd hdv)
  obtain ⟨s₀, _, hs⟩ := padic_dense_lift_of_mem_spanSquarefreeSet_unramified H.ϕ₁ H.ϕ₂
    (hP₇.trans hp) hp₁ hp₂ d hd hdv hp_ndvd t₀ ht₀ hunr
  exact ⟨s₀, hs⟩

end Thm61H3

/-- General `(H0)-(H2)` + subgroup `U` form of **Proposition 6.11**:
prescribing `Λ`-primary components `R ∈ G_Λ^2` whenever `#G_Λ ≤ κ` and `Λ` consists of primes
not dividing `#U`. -/
theorem prop_6_11_of_subgroup (hnoncm : H.E.IsNonCM) (κ : ℕ) (hκ : 1 ≤ κ) :
    ∃ c : ℝ, 0 < c ∧ ∃ P₀ : ℕ, H.P₀ ≤ P₀ ∧ 16 ≤ P₀ ∧
      ∀ {p : ℕ} [Fact p.Prime] (_hp : P₀ ≤ p) (hp₀ : H.P₀ ≤ p) {d₀ : ZMod p} (hd₀ : d₀ ≠ 0)
        (U : AddSubgroup (H.E.twistCurve d₀).toAffine.Point)
        (Λ : Finset ℕ)
        (R : lambdaPartQuot (H.E.twistCurve d₀).toAffine.Point Λ ×
            lambdaPartQuot (H.E.twistCurve d₀).toAffine.Point Λ),
        (∀ ℓ ∈ Λ, ℓ.Prime) →
        (let G := (H.E.twistCurve d₀).toAffine.Point
         haveI : Finite G := finite_point_of_finite _
         Nat.Coprime (Nat.card G) (Nat.card U) ∧
         (∀ ℓ ∈ Λ, ¬ (ℓ ∣ Nat.card U)) ∧
         Nat.Coprime (Nat.card (G ⧸ U)) (p * H.c_ker) ∧
         Nat.card (lambdaPartQuot G Λ) ≤ κ) →
        let hp₁ := H.good₁ p hp₀ Fact.out
        let hp₂ := H.good₂ p hp₀ Fact.out
        let G := (H.E.twistCurve d₀).toAffine.Point
        haveI : Finite G := finite_point_of_finite _
        let n := ∏ ℓ ∈ (Nat.card G).primeFactors \ Λ, ℓ
        c * (p : ℝ) / Real.log (Real.log p) ≤
          ((cnRSet H.ϕ₁ H.ϕ₂ hp₁ hp₂ hd₀ Λ R n).card : ℝ) := by
  have hκ_pos : (0 : ℝ) < (κ : ℝ) := by exact_mod_cast hκ
  let ε₁ : ℝ := 1 / (8 * (κ : ℝ) ^ 2); have hε₁_pos : 0 < ε₁ := by positivity
  obtain ⟨C₅₃, _, h53⟩ := prop_5_3 H
  let C₅₃' : ℝ := max C₅₃ 1; have hC₅₃'_pos : 0 < C₅₃' := by positivity
  obtain ⟨C₄, _, h64_dvd⟩ := lemma_6_4_dvd; obtain ⟨c₅, _, h65_dvd⟩ := lemma_6_5_dvd
  obtain ⟨P_m, _, hthresh_m⟩ := threshold_rpow_2_3_le_div_log_log
    (mul_pos hC₅₃'_pos ‹0 < C₄›) (mul_pos (by positivity : (0 : ℝ) < 1 / (κ : ℝ) ^ 2) ‹0 < c₅›)
  obtain ⟨P_k, _, _, hk_loss⟩ := sieve_k_loss_le H hε₁_pos
  obtain ⟨c_q, hc_q, P_q, _, _, hq_loss⟩ := sieve_qstar_loss_le H hε₁_pos
  obtain ⟨C_q, hC_q, P₆₉, _, h69⟩ := lemma_6_9 H.E hnoncm
  obtain ⟨P_t, hP_t16, hthresh_t⟩ := threshold_log_log_cube_div_log hC_q hc_q
  let P₀ : ℕ := max (max H.P₀ P_m) (max (max P_k P_q) (max P₆₉ P_t))
  refine ⟨c₅ / (2 * (κ : ℝ) ^ 2), by positivity, P₀, (le_max_left _ _).trans (le_max_left _ _),
    hP_t16.trans ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))), ?_⟩
  intro p _ hp hp₀ d₀ hd₀ U Λ R hΛ ⟨hGU, hUΛ, hcop, hκ_bd⟩ hp₁ hp₂ G n
  have : Finite G := finite_point_of_finite _
  obtain ⟨⟨_, hp_m⟩, ⟨⟨hp_k, hp_q⟩, ⟨hp₆₉, hp_t⟩⟩⟩ := by simpa only [P₀, max_le_iff] using hp
  have hp3 : 3 ≤ p := by have := hP_t16.trans hp_t; omega
  obtain ⟨_, hdisj, hunion⟩ := remark_3_6_partition H.E hp3 hp₁.elliptic_good hd₀
  have hP₁ : ∀ r ∈ primeSetP1 G, r.Prime := fun r hr ↦ (mem_primeSetP1_iff.mp hr).1
  have hP₂ : ∀ q ∈ primeSetP2 G, q.Prime := fun q hq ↦ (mem_primeSetP2_iff.mp hq).1
  have hP₂' : ∀ q ∈ primeSetP2 G \ Λ, q.Prime := fun q hq ↦ hP₂ q (Finset.sdiff_subset hq)
  let m := truncSpanNatWithout (primeSetP1 G) (primeSetP2 G) Λ (yCutoff p)
  let k := midP2Part (primeSetP2 G \ Λ) (yCutoff p); let qstar := maxLargeP2 (primeSetP2 G \ Λ) (yCutoff p)
  have hm_pos := truncSpanNatWithout_pos (Λ := Λ) (X := yCutoff p) hP₁ hP₂
  have hm_dvd_ny := truncSpanNatWithout_dvd_truncSpanNat (primeSetP1 G) (primeSetP2 G) Λ (yCutoff p)
  have hmΛ : ∀ ℓ ∈ Λ, ¬ (ℓ ∣ m) := fun ℓ hℓ hdvd ↦ by
    have hℓ_pf := Nat.mem_primeFactors.mpr ⟨hΛ ℓ hℓ, hdvd, hm_pos.ne'⟩
    rw [truncSpanNatWithout_primeFactors hP₁ hP₂ hdisj, Finset.mem_union] at hℓ_pf
    exact hℓ_pf.elim (fun h ↦ (Finset.mem_sdiff.mp h).2 hℓ) (fun h ↦ (Finset.mem_sdiff.mp h).2 hℓ)
  have hk_pos := midP2Part_pos hP₂' (yCutoff p); have hk_sq := midP2Part_squarefree hP₂' (yCutoff p)
  have hk_P₂ := (midP2Part_primeFactors_subset hP₂' (yCutoff p)).trans Finset.sdiff_subset
  have hk_rng := midP2Part_sdiff_rng (Λ := Λ) hP₂ (yCutoff p); have hq_pos := maxLargeP2_pos hP₂' (yCutoff p)
  have hqstar_cond : qstar = 1 ∨
      (qstar.Prime ∧ qstar ∈ primeSetP2 G ∧ yCutoff p ≤ (qstar : ℝ) ∧ (qstar : ℝ) ≤ c_q * Real.sqrt p / Real.log (Real.log p)) := by
    rcases maxLargeP2_spec hP₂' (yCutoff p) with h1 | ⟨hq_p, hq_sdiff, hq_ge⟩
    · exact Or.inl h1
    · have hq_P₂ : qstar ∈ primeSetP2 G := Finset.sdiff_subset hq_sdiff
      exact Or.inr ⟨hq_p, hq_P₂, hq_ge, qstar_le_of_log_log_cube_bound hp3 (hthresh_t p hp_t) (h69 hp₆₉ hp₁.elliptic_good hd₀ qstar hq_P₂)⟩
  have hpf_eq : (m * k * qstar).primeFactors = (Nat.card G).primeFactors \ Λ := by
    have h1 := truncSpanNatWithout_mul_mid_mul_max_primeFactors (Λ := Λ) hP₁ hP₂ hdisj (yCutoff p); rwa [hunion] at h1
  have hUmkq := coprime_of_primeFactors_subset (mul_ne_zero (mul_ne_zero hm_pos.ne' hk_pos.ne') hq_pos.ne')
    (fun _ h ↦ Finset.sdiff_subset (hpf_eq ▸ h)) hGU
  have hT := h65_dvd H.E hp3 hp₁.elliptic_good hd₀ m hm_pos hm_dvd_ny
  have hTm_nonneg : 0 ≤ mainTermT p (primeSetP1 G) (primeSetP2 G) m :=
    mainTermT_nonneg p (fun r hr ↦ (hP₁ r hr).one_le) (fun q hq ↦ (hP₂ q hq).one_le) m
  have hCm_ge : (1 / (κ : ℝ) ^ 2) * mainTermT p (primeSetP1 G) (primeSetP2 G) m ≤ ((cnRSet H.ϕ₁ H.ϕ₂ hp₁ hp₂ hd₀ Λ R m).card : ℝ) := by
    have h53_bd := h53 hp₀ hd₀ U Λ R m hm_pos (truncSpanNatWithout_squarefree hP₁ hP₂ hdisj)
      (hm_dvd_ny.trans (truncSpanNat_dvd_card hP₁ hP₂ hdisj hunion (yCutoff p)))
      (hUmkq.coprime_dvd_left (dvd_mul_of_dvd_left (dvd_mul_right m k) qstar)) hUΛ hmΛ hcop
    change |((cnRSet H.ϕ₁ H.ϕ₂ hp₁ hp₂ hd₀ Λ R m).card : ℝ) -
        2 * mainTermT p (primeSetP1 G) (primeSetP2 G) m / (Nat.card (lambdaPartQuot G Λ) : ℝ) ^ 2| ≤
      C₅₃ * errorTermB p (primeSetP1 G) (primeSetP2 G) m at h53_bd
    have hB := h64_dvd H.E hp3 hp₁.elliptic_good hd₀ m hm_pos hm_dvd_ny
    have herr_le : C₅₃ * errorTermB p (primeSetP1 G) (primeSetP2 G) m ≤ (1 / (κ : ℝ) ^ 2) * mainTermT p (primeSetP1 G) (primeSetP2 G) m :=
      calc C₅₃ * errorTermB p (primeSetP1 G) (primeSetP2 G) m
        _ ≤ (C₅₃' * C₄) * (p : ℝ) ^ ((2 : ℝ) / 3) := by
            nlinarith [mul_le_mul (le_max_left C₅₃ 1) hB (errorTermB_nonneg _ _ _ _) hC₅₃'_pos.le]
        _ ≤ ((1 / (κ : ℝ) ^ 2) * c₅) * (p : ℝ) / Real.log (Real.log p) := hthresh_m p hp_m
        _ = (1 / (κ : ℝ) ^ 2) * (c₅ * (p : ℝ) / Real.log (Real.log p)) := by ring
        _ ≤ (1 / (κ : ℝ) ^ 2) * mainTermT p (primeSetP1 G) (primeSetP2 G) m := mul_le_mul_of_nonneg_left hT (by positivity)
    have hlam_pos : (0 : ℝ) < (Nat.card (lambdaPartQuot G Λ) : ℝ) ^ 2 := by
      have : 0 < Nat.card (lambdaPartQuot G Λ) := natCard_lambdaPartQuot G Λ ▸ lambdaPartNat_pos G Λ; positivity
    have hlam_sq_le : (Nat.card (lambdaPartQuot G Λ) : ℝ) ^ 2 ≤ (κ : ℝ) ^ 2 := by
      have : (Nat.card (lambdaPartQuot G Λ) : ℝ) ≤ κ := by exact_mod_cast hκ_bd
      nlinarith
    have hmain_ge : (2 / (κ : ℝ) ^ 2) * mainTermT p (primeSetP1 G) (primeSetP2 G) m ≤
        2 * mainTermT p (primeSetP1 G) (primeSetP2 G) m / (Nat.card (lambdaPartQuot G Λ) : ℝ) ^ 2 := by
      rw [show (2 / (κ : ℝ) ^ 2) * mainTermT p (primeSetP1 G) (primeSetP2 G) m =
          (2 * mainTermT p (primeSetP1 G) (primeSetP2 G) m) / (κ : ℝ) ^ 2 by ring]
      exact div_le_div_of_nonneg_left (by positivity) hlam_pos hlam_sq_le
    have h21 : (2 / (κ : ℝ) ^ 2) * mainTermT p (primeSetP1 G) (primeSetP2 G) m -
        (1 / (κ : ℝ) ^ 2) * mainTermT p (primeSetP1 G) (primeSetP2 G) m =
        (1 / (κ : ℝ) ^ 2) * mainTermT p (primeSetP1 G) (primeSetP2 G) m := by ring
    linarith [(abs_sub_le_iff.mp h53_bd).2]
  have hloss_k := hk_loss hp_k hp₀ hd₀ U m k hm_pos hm_dvd_ny hk_pos hk_sq hk_P₂ hk_rng
    (hUmkq.coprime_dvd_left (dvd_mul_right (m * k) qstar)) hcop
  have hloss_q := hq_loss hp_q hp₀ hd₀ U m qstar hm_pos hm_dvd_ny hqstar_cond
    (hUmkq.coprime_dvd_left (dvd_mul_left qstar (m * k))) hcop
  dsimp only at hloss_k hloss_q
  have hn_pf : n.primeFactors = (m * k * qstar).primeFactors := by
    dsimp only [n]
    rw [primeFactors_prod_primes (fun ℓ hℓ ↦ Nat.prime_of_mem_primeFactors (Finset.sdiff_subset hℓ)), hpf_eq]
  have hsdiff_sub : spanSquarefreeSet H.ϕ₁ H.ϕ₂ hp₁ hp₂ hd₀ m \ spanSquarefreeSet H.ϕ₁ H.ϕ₂ hp₁ hp₂ hd₀ n ⊆
      (spanSquarefreeSet H.ϕ₁ H.ϕ₂ hp₁ hp₂ hd₀ m \ spanSquarefreeSet H.ϕ₁ H.ϕ₂ hp₁ hp₂ hd₀ (m * k)) ∪
        (goodTSet (H.C.g.map (Int.castRingHom (ZMod p))) d₀ \ spanSquarefreeSet H.ϕ₁ H.ϕ₂ hp₁ hp₂ hd₀ qstar) := by
    rw [spanSquarefreeSet_eq_of_primeFactors_eq H.ϕ₁ H.ϕ₂ hp₁ hp₂ hd₀ hn_pf]
    intro t ht
    rw [Finset.mem_sdiff, spanSquarefreeSet_mul H.ϕ₁ H.ϕ₂ hp₁ hp₂ hd₀ (mul_pos hm_pos hk_pos).ne' hq_pos.ne', Finset.mem_inter] at ht
    rw [Finset.mem_union, Finset.mem_sdiff, Finset.mem_sdiff]
    by_cases hmk : t ∈ spanSquarefreeSet H.ϕ₁ H.ϕ₂ hp₁ hp₂ hd₀ (m * k)
    · exact Or.inr ⟨(Finset.mem_filter.mp ht.1).1, fun hq ↦ ht.2 ⟨hmk, hq⟩⟩
    · exact Or.inl ⟨ht.1, hmk⟩
  have hspan_loss : ((spanSquarefreeSet H.ϕ₁ H.ϕ₂ hp₁ hp₂ hd₀ m \ spanSquarefreeSet H.ϕ₁ H.ϕ₂ hp₁ hp₂ hd₀ n).card : ℝ) ≤
      ((spanSquarefreeSet H.ϕ₁ H.ϕ₂ hp₁ hp₂ hd₀ m \ spanSquarefreeSet H.ϕ₁ H.ϕ₂ hp₁ hp₂ hd₀ (m * k)).card : ℝ) +
        ((goodTSet (H.C.g.map (Int.castRingHom (ZMod p))) d₀ \ spanSquarefreeSet H.ϕ₁ H.ϕ₂ hp₁ hp₂ hd₀ qstar).card : ℝ) := by
    exact_mod_cast (Finset.card_le_card hsdiff_sub).trans (Finset.card_union_le _ _)
  have hcn_sdiff : ((cnRSet H.ϕ₁ H.ϕ₂ hp₁ hp₂ hd₀ Λ R m \ cnRSet H.ϕ₁ H.ϕ₂ hp₁ hp₂ hd₀ Λ R n).card : ℝ) ≤
      (1 / (2 * (κ : ℝ) ^ 2)) * mainTermT p (primeSetP1 G) (primeSetP2 G) m := by
    have h1 : ((cnRSet H.ϕ₁ H.ϕ₂ hp₁ hp₂ hd₀ Λ R m \ cnRSet H.ϕ₁ H.ϕ₂ hp₁ hp₂ hd₀ Λ R n).card : ℝ) ≤
        2 * ((spanSquarefreeSet H.ϕ₁ H.ϕ₂ hp₁ hp₂ hd₀ m \ spanSquarefreeSet H.ϕ₁ H.ϕ₂ hp₁ hp₂ hd₀ n).card : ℝ) := by
      exact_mod_cast card_cnRSet_sdiff_le H.ϕ₁ H.ϕ₂ hp₁ hp₂ hd₀ Λ R m n
    have h2 : 2 * (ε₁ * mainTermT p (primeSetP1 G) (primeSetP2 G) m + ε₁ * mainTermT p (primeSetP1 G) (primeSetP2 G) m) =
        (1 / (2 * (κ : ℝ) ^ 2)) * mainTermT p (primeSetP1 G) (primeSetP2 G) m := by dsimp [ε₁]; ring
    linarith
  have hCm_le : ((cnRSet H.ϕ₁ H.ϕ₂ hp₁ hp₂ hd₀ Λ R m).card : ℝ) ≤
      ((cnRSet H.ϕ₁ H.ϕ₂ hp₁ hp₂ hd₀ Λ R m \ cnRSet H.ϕ₁ H.ϕ₂ hp₁ hp₂ hd₀ Λ R n).card : ℝ) +
        ((cnRSet H.ϕ₁ H.ϕ₂ hp₁ hp₂ hd₀ Λ R n).card : ℝ) := by exact_mod_cast Finset.card_le_card_sdiff_add_card
  have hsub_t : (1 / (κ : ℝ) ^ 2) * mainTermT p (primeSetP1 G) (primeSetP2 G) m -
      (1 / (2 * (κ : ℝ) ^ 2)) * mainTermT p (primeSetP1 G) (primeSetP2 G) m =
      (1 / (2 * (κ : ℝ) ^ 2)) * mainTermT p (primeSetP1 G) (primeSetP2 G) m := by ring
  rw [show c₅ / (2 * (κ : ℝ) ^ 2) * (p : ℝ) / Real.log (Real.log p) = (1 / (2 * (κ : ℝ) ^ 2)) * (c₅ * (p : ℝ) / Real.log (Real.log p)) by ring]
  linarith [mul_le_mul_of_nonneg_left hT (by positivity : 0 ≤ 1 / (2 * (κ : ℝ) ^ 2))]

section Prop611H3

variable (h3 : HypothesisH3 H) (hnoncm : H.E.IsNonCM) (κ : ℕ) (hκ : 1 ≤ κ)
include h3 hnoncm hκ

/-- **Proposition 6.11**: for non-CM `E/ℚ` under `(H0)-(H3)`,
given a bound `κ ≥ 1` on `#G_Λ`, `#C_n^R ≫_{E,C,κ} p / log log p` uniformly over non-zero
twists `d₀ ∈ 𝔽_p^×` with `p ∤ #G` and `#G_Λ ≤ κ`, finite prime sets `Λ`, and `R ∈ G_Λ^2`. -/
theorem prop_6_11 :
    ∃ c : ℝ, 0 < c ∧ ∃ P₀ : ℕ, H.P₀ ≤ P₀ ∧ 16 ≤ P₀ ∧
      ∀ {p : ℕ} [Fact p.Prime] (_hp : P₀ ≤ p) (hp₀ : H.P₀ ≤ p) {d₀ : ZMod p} (hd₀ : d₀ ≠ 0)
        (Λ : Finset ℕ)
        (R : lambdaPartQuot (H.E.twistCurve d₀).toAffine.Point Λ ×
            lambdaPartQuot (H.E.twistCurve d₀).toAffine.Point Λ),
        (∀ ℓ ∈ Λ, ℓ.Prime) →
        (let G := (H.E.twistCurve d₀).toAffine.Point
         haveI : Finite G := finite_point_of_finite _
         ¬ p ∣ Nat.card G ∧ Nat.card (lambdaPartQuot G Λ) ≤ κ) →
        let hp₁ := H.good₁ p hp₀ Fact.out
        let hp₂ := H.good₂ p hp₀ Fact.out
        let G := (H.E.twistCurve d₀).toAffine.Point
        haveI : Finite G := finite_point_of_finite _
        let n := ∏ ℓ ∈ (Nat.card G).primeFactors \ Λ, ℓ
        c * (p : ℝ) / Real.log (Real.log p) ≤
          ((cnRSet H.ϕ₁ H.ϕ₂ hp₁ hp₂ hd₀ Λ R n).card : ℝ) := by
  obtain ⟨c, hc, P₀, hP₀, hP₀16, h611⟩ := prop_6_11_of_subgroup H hnoncm κ hκ
  refine ⟨c, hc, P₀, hP₀, hP₀16, ?_⟩
  intro p _ hp hp₀ d₀ hd₀ Λ R hΛ ⟨hp_ndvd, hκ_bd⟩ hp₁ hp₂ G n
  have : Finite G := finite_point_of_finite _
  have hUΛ : ∀ ℓ ∈ Λ, ¬ (ℓ ∣ Nat.card (⊥ : AddSubgroup G)) := fun ℓ hℓ hℓ1 ↦
    (hΛ ℓ hℓ).not_dvd_one (by simpa using hℓ1)
  exact h611 hp hp₀ hd₀ ⊥ Λ R hΛ ⟨by simp, hUΛ, coprime_quot_bot_of_h3 h3 hp_ndvd, hκ_bd⟩

/-- Unramified point extraction from **Proposition 6.11**:
produces `c ∈ cnRSet ... Λ R n` with `c.w ≠ 0` and `ϕ₁` unramified at `c`. -/
theorem prop_6_11_exists_unramified :
    ∃ P₀ : ℕ, 16 ≤ P₀ ∧
      ∀ {p : ℕ} [Fact p.Prime], P₀ ≤ p →
        ∀ {d₀ : ZMod p} (hd₀ : d₀ ≠ 0) (Λ : Finset ℕ)
          (R : lambdaPartQuot (H.E.twistCurve d₀).toAffine.Point Λ ×
              lambdaPartQuot (H.E.twistCurve d₀).toAffine.Point Λ),
          (∀ ℓ ∈ Λ, ℓ.Prime) →
          ¬ p ∣ Nat.card (H.E.twistCurve d₀).toAffine.Point →
          Nat.card (lambdaPartQuot (H.E.twistCurve d₀).toAffine.Point Λ) ≤ κ →
          ∃ (hp₁ : H.ϕ₁.HasGoodReductionAt p) (hp₂ : H.ϕ₂.HasGoodReductionAt p),
            haveI : (H.E.toWeierstrassCurve (ZMod p)).IsElliptic :=
              H.E.isElliptic_zmod hp₁.elliptic_good
            haveI : (H.E.twistCurve d₀).IsElliptic := isElliptic_twist_of_isElliptic H.E hd₀
            let G := (H.E.twistCurve d₀).toAffine.Point
            haveI : Finite G := finite_point_of_finite _
            let n := ∏ ℓ ∈ (Nat.card G).primeFactors \ Λ, ℓ
            ∃ c ∈ cnRSet H.ϕ₁ H.ϕ₂ hp₁ hp₂ hd₀ Λ R n,
              c.w ≠ 0 ∧ H.ϕ₁.IsUnramifiedAt hp₁ hd₀ c := by
  obtain ⟨c, hc, P₆₁₁, hP₆₁₁H, hP₆₁₁16, h611⟩ := prop_6_11 H h3 hnoncm κ hκ
  obtain ⟨P_ram, hP_ram16, hram⟩ := threshold_div_log_log_gt (2 * ramificationBadBound H.ϕ₁ : ℝ) hc
  let P₀ : ℕ := max (max P₆₁₁ P_ram) (oddMorphismDeg H.ϕ₁ + 1)
  refine ⟨P₀, hP_ram16.trans ((le_max_right _ _).trans (le_max_left _ _)), ?_⟩
  intro p _ hp d₀ hd₀ Λ R hΛ hp_ndvd hκ_bd
  obtain ⟨⟨hp₆₁₁, hp_ram⟩, hdeg1⟩ := by simpa only [P₀, max_le_iff] using hp
  have hp₀ : H.P₀ ≤ p := hP₆₁₁H.trans hp₆₁₁
  have hp₁ := H.good₁ p hp₀ Fact.out; have hp₂ := H.good₂ p hp₀ Fact.out
  have : (H.E.toWeierstrassCurve (ZMod p)).IsElliptic := H.E.isElliptic_zmod hp₁.elliptic_good
  have : (H.E.twistCurve d₀).IsElliptic := isElliptic_twist_of_isElliptic H.E hd₀
  let G := (H.E.twistCurve d₀).toAffine.Point; have : Finite G := finite_point_of_finite _
  let n := ∏ ℓ ∈ (Nat.card G).primeFactors \ Λ, ℓ
  have hcard_ge := h611 hp₆₁₁ hp₀ hd₀ Λ R hΛ ⟨hp_ndvd, hκ_bd⟩; dsimp only at hcard_ge
  have hcard_gt : 2 * ramificationBadBound H.ϕ₁ < (cnRSet H.ϕ₁ H.ϕ₂ hp₁ hp₂ hd₀ Λ R n).card := by
    exact_mod_cast (hram p hp_ram).trans_le hcard_ge
  have hw : ∀ c ∈ cnRSet H.ϕ₁ H.ϕ₂ hp₁ hp₂ hd₀ Λ R n, c.w ≠ 0 := fun pt hpt hw0 ↦ by
    have hct := (Finset.mem_filter.mp ((mem_cnRSet_iff ..).mp hpt).1).1
    have heq : d₀ * (chosenW (H.C.g.map (Int.castRingHom (ZMod p))) d₀ hct) ^ 2 = 0 := by rw [chosenW_eq _ d₀ hct, ← pt.eq, hw0]; ring
    exact chosenW_ne_zero _ d₀ hct (eq_zero_of_pow_eq_zero ((mul_eq_zero.mp heq).resolve_left hd₀))
  obtain ⟨pt, hpt_mem, hpt_unr⟩ := exists_unramified_pt_of_card_gt H.ϕ₁ hp₁ (by omega) hd₀ _ hw hcard_gt
  exact ⟨hp₁, hp₂, pt, hpt_mem, hw pt hpt_mem, hpt_unr⟩

end Prop611H3

end Thm61AndProp611

end NonCMGeneration

end Kummer
