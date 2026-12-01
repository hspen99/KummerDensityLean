/-
Copyright (c) 2026 Kummer Formalisation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Kummer.Section4
public import Kummer.Section3

/-!
# Section 5: Simultaneous spanning conditions

Formalizes §5 of `p_adic_Kummer_density_v2-2.pdf`:

1. **Notation 5.1 (`lambdaPartNat`, `lambdaPartQuot`, `prLambda`, `cnRSet`)**:
   Canonical projection `prLambda G Λ : G →+ G_Λ` onto the `Λ`-primary quotient `G / m_Λ G`,
   the simultaneous-spanning coset `Finset` `cnRSet`, and `(cnRSet ... ∅ 0 n).card = 2 * #A_n`.
2. **Notation 5.2 (`mainTermT`, `errorTermB`)**:
   Euler-product main term `T(n)` and error term `B(n)`, with base and multiplicative-prime
   identities (`mainTermT_one`, `errorTermB_one`, `mainTermT_mul_prime`, `errorTermB_mul_prime`).
3. **Proposition 5.3 (`prop_5_3`, `prop_5_3_empty`, `prop_5_3_h3`, `prop_5_3_empty_h3`)**:
   Equidistribution of `Φ(c)` with simultaneous spanning at primes dividing `n`, proving
   `#C_n^R = 2 T(n) / (#G_Λ)² + O(B(n))` with implied constant depending only on `g_C`.
4. **Lemma 5.4 (`lemma_5_4`, `lemma_5_4_one`, `lemma_5_4_h3`, `lemma_5_4_one_h3`)**:
   Upper bound for `#(A_n \ A_k)` when `k` is squarefree with prime factors in `P₂` coprime to `n`
   and `#U`, and the specialization `n = 1` for `#(A \ A_k)`.
-/

@[expose] public section

open scoped Classical

namespace Kummer

/-! ## Section 5.1: Primary Projection `prLambda`, `cnRSet`, and `Λ = ∅` (Notation 5.1) -/

section Notation51

section FiniteAbelianCRT

private lemma zmod_bezout_nat {m n M : ℕ} (hM : 0 < M) (hcop : Nat.Coprime m n) :
    ∃ a b : ℕ, ((a * m + b * n : ℕ) : ℤ) ≡ 1 [ZMOD (M : ℤ)] := by
  have hbez : (m.gcdA n : ℤ) * m + (m.gcdB n : ℤ) * n = 1 := by
    have h := Nat.gcd_eq_gcd_ab m n
    rw [hcop.gcd_eq_one] at h; push_cast at h ⊢; linarith
  refine ⟨((m.gcdA n) % M).toNat, ((m.gcdB n) % M).toNat, ?_⟩
  have hM0 : (M : ℤ) ≠ 0 := (Int.natCast_pos.mpr hM).ne'
  have hcomb : (((((m.gcdA n) % M).toNat : ℕ) : ℤ) * m +
      ((((m.gcdB n) % M).toNat : ℕ) : ℤ) * n) ≡
      (m.gcdA n : ℤ) * m + (m.gcdB n : ℤ) * n [ZMOD (M : ℤ)] := by
    rw [Int.toNat_of_nonneg (Int.emod_nonneg _ hM0), Int.toNat_of_nonneg (Int.emod_nonneg _ hM0)]
    exact ((Int.mod_modEq _ _).mul_right _).add ((Int.mod_modEq _ _).mul_right _)
  rw [hbez] at hcomb
  simpa using hcomb

section EllMulCRT
variable {G : Type*} [AddCommGroup G]

private lemma nsmul_eq_of_modEq_card {k₁ k₂ : ℕ}
    (hmod : ((k₁ : ℤ) ≡ (k₂ : ℤ) [ZMOD (Nat.card G : ℤ)])) (g : G) :
    k₁ • g = k₂ • g := by
  rcases hmod.symm.dvd with ⟨q, hq⟩
  have hdiff : ((k₁ : ℤ) - (k₂ : ℤ)) • g = 0 := by
    rw [hq, mul_comm, mul_zsmul, natCast_zsmul, _root_.card_nsmul_eq_zero', zsmul_zero]
  rw [sub_zsmul, natCast_zsmul, natCast_zsmul, ← sub_eq_add_neg] at hdiff
  exact sub_eq_zero.mp hdiff

private lemma ellMulQuot_nsmul_mod' {ℓ : ℕ} (k : ℕ) (x : ellMulQuot G ℓ) :
    (k % ℓ) • x = k • x := by
  by_cases h0 : ℓ = 0
  · subst h0; simp
  · induction x using ellMulQuot.induction_on with
    | h g =>
      conv_rhs => rw [← Nat.div_add_mod k ℓ, add_nsmul]
      rw [mul_comm ℓ, mul_nsmul, ellMulQuot_nsmul_eq_zero, zero_add]

private lemma ellMulQuotMk_multi_surjective {ι : Type*} [Fintype ι]
    (m : ι → ℕ) (hm_pos : ∀ i, 0 < m i) (hcop : ∀ i j, i ≠ j → Nat.Coprime (m i) (m j)) :
    Function.Surjective (AddMonoidHom.pi fun i ↦ ellMulQuotMk G (m i)) := by
  intro y
  choose g hg using fun i ↦ ellMulQuotMk_surjective G (m i) (y i)
  let M : ι → ℕ := fun i ↦ ∏ j ∈ Finset.univ.erase i, m j
  have hcoef : ∀ i, ∃ a : ℕ, (a * M i) % (m i) = 1 % (m i) := by
    intro i
    have hMi : Nat.Coprime (m i) (M i) :=
      Nat.Coprime.prod_right fun j hj ↦ hcop i j (Finset.ne_of_mem_erase hj).symm
    obtain ⟨u, v, huv⟩ := zmod_bezout_nat (hm_pos i) hMi.symm
    refine ⟨u, Int.natCast_modEq_iff.mp ?_⟩
    have h1 : ((u * M i + v * m i : ℕ) : ℤ) ≡ (u * M i : ℕ) [ZMOD (m i : ℤ)] := by
      rw [Int.ModEq, Int.emod_eq_emod_iff_emod_sub_eq_zero]
      push_cast
      rw [show (u : ℤ) * M i + v * m i - u * M i = v * m i by ring]
      exact Int.emod_eq_zero_of_dvd (dvd_mul_left _ _)
    simpa using h1.symm.trans huv
  choose a ha using hcoef
  refine ⟨∑ i : ι, (a i * M i) • g i, ?_⟩
  ext j
  simp only [AddMonoidHom.pi_apply, map_sum]
  have hterm : ∀ i : ι, ellMulQuotMk G (m j) ((a i * M i) • g i) =
      if i = j then y j else 0 := by
    intro i
    by_cases hij : i = j
    · subst hij
      simp only [↓reduceIte, map_nsmul, hg]
      have hmod1 : ((a i * M i) % m i) • y i = (1 % m i) • y i := by rw [ha i]
      rwa [ellMulQuot_nsmul_mod', ellMulQuot_nsmul_mod', one_nsmul] at hmod1
    · simp only [hij, ↓reduceIte]
      rcases dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem m
        (Finset.mem_erase.mpr ⟨Ne.symm hij, Finset.mem_univ _⟩)) (a i) with ⟨k, hk⟩
      rw [hk, mul_comm (m j), mul_nsmul, map_nsmul, ellMulQuot_nsmul_eq_zero]
  simp [hterm]

section FiniteG
variable [Finite G]

/-- If `Nat.Coprime m (Nat.card U)`, then `U ≤ ellMulSubgroup G m`. -/
lemma subgroup_le_ellMulSubgroup_of_coprime (U : AddSubgroup G) {m : ℕ}
    (hcop : Nat.Coprime m (Nat.card U)) : U ≤ ellMulSubgroup G m := by
  intro u hu
  obtain ⟨a, b, hab⟩ := zmod_bezout_nat (Nat.card_pos (α := U)) hcop
  have h1 := nsmul_eq_of_modEq_card hab (⟨u, hu⟩ : U)
  have hU0 : (Nat.card U) • (b • (⟨u, hu⟩ : U)) = 0 := by
    rw [← mul_nsmul, mul_comm, mul_nsmul, _root_.card_nsmul_eq_zero', smul_zero]
  rw [add_nsmul, mul_nsmul, mul_nsmul, hU0, add_zero, one_nsmul] at h1
  exact ⟨a • u, by simpa only [AddSubgroup.coe_nsmul] using congrArg Subtype.val h1⟩

private lemma ellMulSubgroup_inf_of_coprime {a b : ℕ} (hcop : Nat.Coprime a b)
    (hab_dvd : a * b = Nat.card G) : ellMulSubgroup G a ⊓ ellMulSubgroup G b = ⊥ := by
  rw [eq_bot_iff]
  rintro y ⟨⟨x₁, rfl⟩, ⟨x₂, hx₂⟩⟩
  have ha0 : a • (a • x₁) = 0 := by
    rw [← hx₂, ← mul_nsmul, mul_comm b a, hab_dvd, _root_.card_nsmul_eq_zero']
  have hb0 : b • (a • x₁) = 0 := by
    rw [← mul_nsmul, hab_dvd, _root_.card_nsmul_eq_zero']
  obtain ⟨u, v, huv⟩ := zmod_bezout_nat (Nat.card_pos (α := G)) hcop
  have h1 := nsmul_eq_of_modEq_card huv (a • x₁)
  have ha' : a • (u • (a • x₁)) = 0 := by rw [← mul_nsmul, mul_comm, mul_nsmul, ha0, smul_zero]
  have hb' : b • (v • (a • x₁)) = 0 := by rw [← mul_nsmul, mul_comm, mul_nsmul, hb0, smul_zero]
  rw [add_nsmul, one_nsmul, mul_nsmul, mul_nsmul, ha', hb', add_zero] at h1
  exact AddSubgroup.mem_bot.mpr h1.symm

private lemma ellMulSubgroup_sup_of_coprime {a b : ℕ} (hcop : Nat.Coprime a b) :
    ellMulSubgroup G a ⊔ ellMulSubgroup G b = ⊤ := by
  rw [eq_top_iff]
  intro g _
  obtain ⟨u, v, huv⟩ := zmod_bezout_nat (Nat.card_pos (α := G)) hcop
  have h1 := nsmul_eq_of_modEq_card huv g
  rw [one_nsmul, add_nsmul, mul_nsmul, mul_nsmul] at h1
  exact h1 ▸ AddSubgroup.add_mem _
    (AddSubgroup.mem_sup_left ⟨u • g, rfl⟩) (AddSubgroup.mem_sup_right ⟨v • g, rfl⟩)

end FiniteG
end EllMulCRT
end FiniteAbelianCRT

section LambdaPart

section LambdaPartBase
variable (G : Type*)

/-- The `Λ`-primary part of `Nat.card G`: `∏_{ℓ ∈ Λ ∩ primeFactors(#G)} ℓ^{v_ℓ(#G)}`. -/
noncomputable def lambdaPartNat (Λ : Finset ℕ) : ℕ :=
  ∏ ℓ ∈ (Nat.card G).primeFactors ∩ Λ, ℓ ^ ((Nat.card G).factorization ℓ)

lemma lambdaPartNat_pos (Λ : Finset ℕ) : 0 < lambdaPartNat G Λ :=
  Finset.prod_pos fun _ hℓ ↦
    pow_pos (Nat.prime_of_mem_primeFactors (Finset.mem_inter.mp hℓ).1).pos _

lemma coprime_lambdaPartNat_of_not_dvd (Λ : Finset ℕ) {m : ℕ} (hm : ∀ ℓ ∈ Λ, ¬ (ℓ ∣ m)) :
    Nat.Coprime (lambdaPartNat G Λ) m := by
  refine Nat.Coprime.prod_left fun ℓ hℓ ↦ ?_
  have ⟨hℓ_pf, hℓ_Λ⟩ := Finset.mem_inter.mp hℓ
  exact ((Nat.prime_of_mem_primeFactors hℓ_pf).coprime_iff_not_dvd.mpr (hm ℓ hℓ_Λ)).pow_left _

@[simp]
lemma lambdaPartNat_empty : lambdaPartNat G ∅ = 1 := by
  simp [lambdaPartNat]

end LambdaPartBase

section LambdaPartAddCommGroup
variable (G : Type*) [AddCommGroup G]

/-- The `Λ`-primary quotient `G_Λ := G / m_Λ G` (**Notation 5.1**). -/
abbrev lambdaPartQuot (Λ : Finset ℕ) : Type _ :=
  ellMulQuot G (lambdaPartNat G Λ)

/-- Canonical projection `pr_Λ : G →+ G_Λ` onto the `Λ`-primary part of `G` (**Notation 5.1**). -/
noncomputable def prLambda (Λ : Finset ℕ) : G →+ lambdaPartQuot G Λ :=
  ellMulQuotMk G (lambdaPartNat G Λ)

lemma ker_prLambda (Λ : Finset ℕ) :
    (prLambda G Λ).ker = ellMulSubgroup G (lambdaPartNat G Λ) :=
  QuotientAddGroup.ker_mk' _

end LambdaPartAddCommGroup

lemma lambdaPartNat_dvd_card (G : Type*) [AddCommGroup G] [Finite G] (Λ : Finset ℕ) :
    lambdaPartNat G Λ ∣ Nat.card G := by
  have hfac : ∏ ℓ ∈ (Nat.card G).primeFactors, ℓ ^ ((Nat.card G).factorization ℓ) = Nat.card G := by
    simpa [Finsupp.prod, Nat.support_factorization] using
      Nat.prod_factorization_pow_eq_self Nat.card_pos.ne'
  rw [← hfac]
  exact Finset.prod_dvd_prod_of_subset _ _ _ Finset.inter_subset_left

section LambdaPartFinite
variable (G : Type*) [AddCommGroup G] [Finite G]

theorem natCard_lambdaPartQuot (Λ : Finset ℕ) :
    Nat.card (lambdaPartQuot G Λ) = lambdaPartNat G Λ := by
  let mΛ := lambdaPartNat G Λ
  let m' := ∏ ℓ ∈ (Nat.card G).primeFactors \ Λ, ℓ ^ ((Nat.card G).factorization ℓ)
  have hm_prod : mΛ * m' = Nat.card G := by
    have hpart := Finset.prod_inter_mul_prod_sdiff (Nat.card G).primeFactors Λ
      (fun ℓ ↦ ℓ ^ ((Nat.card G).factorization ℓ))
    have hfac : ∏ ℓ ∈ (Nat.card G).primeFactors, ℓ ^ ((Nat.card G).factorization ℓ) = Nat.card G := by
      simpa [Finsupp.prod, Nat.support_factorization] using
        Nat.prod_factorization_pow_eq_self Nat.card_pos.ne'
    exact hpart.trans hfac
  have hcop : Nat.Coprime mΛ m' := by
    refine Nat.Coprime.prod_left fun ℓ₁ hℓ₁ ↦ Nat.Coprime.prod_right fun ℓ₂ hℓ₂ ↦ ?_
    have hp₁ := Nat.prime_of_mem_primeFactors (Finset.mem_inter.mp hℓ₁).1
    have hp₂ := Nat.prime_of_mem_primeFactors (Finset.mem_sdiff.mp hℓ₂).1
    have hne : ℓ₁ ≠ ℓ₂ := fun h ↦
      (Finset.mem_sdiff.mp hℓ₂).2 (h ▸ (Finset.mem_inter.mp hℓ₁).2)
    exact ((hp₁.coprime_iff_not_dvd.mpr fun hd ↦
      hne ((hp₂.dvd_iff_eq hp₁.ne_one).mp hd).symm).pow_left _).pow_right _
  let K₁ := ellMulSubgroup G mΛ
  let K₂ := ellMulSubgroup G m'
  have hinf : K₁ ⊓ K₂ = ⊥ := ellMulSubgroup_inf_of_coprime hcop hm_prod
  have hsup : K₁ ⊔ K₂ = ⊤ := ellMulSubgroup_sup_of_coprime hcop
  have hinj : Function.Injective (fun x : K₂ ↦ ellMulQuotMk G mΛ x.1) := by
    intro x y hxy
    dsimp only at hxy
    have hmem₁ : x.1 - y.1 ∈ K₁ :=
      (ellMulQuotMk_eq_zero_iff (x.1 - y.1)).mp (by rw [map_sub, hxy, sub_self])
    exact Subtype.ext (sub_eq_zero.mp (AddSubgroup.mem_bot.mp (hinf ▸ ⟨hmem₁, K₂.sub_mem x.2 y.2⟩)))
  have hsurj : Function.Surjective (fun x : K₂ ↦ ellMulQuotMk G mΛ x.1) := by
    intro q
    induction q using ellMulQuot.induction_on with
    | h g =>
      have hg : g ∈ K₁ ⊔ K₂ := hsup ▸ trivial
      rcases AddSubgroup.mem_sup.mp hg with ⟨k₁, hk₁, k₂, hk₂, rfl⟩
      exact ⟨⟨k₂, hk₂⟩, by rw [map_add, (ellMulQuotMk_eq_zero_iff k₁).mpr hk₁, zero_add]⟩
  let e₂ : K₂ ≃+ lambdaPartQuot G Λ :=
    { toFun := fun x ↦ ellMulQuotMk G mΛ x.1
      invFun := Function.surjInv hsurj
      left_inv := Function.leftInverse_surjInv ⟨hinj, hsurj⟩
      right_inv := Function.rightInverse_surjInv hsurj
      map_add' := fun x y ↦ map_add (ellMulQuotMk G mΛ) x.1 y.1 }
  have hcard_K₂_eq : Nat.card K₂ = Nat.card (lambdaPartQuot G Λ) := Nat.card_congr e₂.toEquiv
  have hcard_mul : Nat.card K₁ * Nat.card K₂ = Nat.card G := by
    rw [hcard_K₂_eq]; change Nat.card K₁ * Nat.card (G ⧸ K₁) = Nat.card G
    rw [← K₁.index_eq_card, K₁.card_mul_index]
  have hcop_card : ∀ a b : ℕ, a * b = Nat.card G → Nat.Coprime a b →
      Nat.Coprime (Nat.card (ellMulSubgroup G a)) a := by
    intro a b hab hcab
    refine Nat.Coprime.symm (Nat.coprime_of_dvd fun q hq hqa hqK ↦ ?_)
    have : Fact q.Prime := ⟨hq⟩
    let _ : Fintype (ellMulSubgroup G a) := Fintype.ofFinite _
    obtain ⟨y, hy⟩ := exists_prime_addOrderOf_dvd_card q (by simpa [Nat.card_eq_fintype_card] using hqK)
    have hby : b • y = 0 := Subtype.ext <| by
      rcases y.2 with ⟨x, hx⟩
      change b • y.1 = 0
      rw [← hx, ← mul_nsmul, hab, _root_.card_nsmul_eq_zero']
    exact hq.not_dvd_one (hcab.gcd_eq_one ▸ Nat.dvd_gcd hqa (by rwa [← hy, addOrderOf_dvd_iff_nsmul_eq_zero]))
  have hdvd₁ : mΛ ∣ Nat.card K₂ :=
    (hcop_card mΛ m' hm_prod hcop).symm.dvd_of_dvd_mul_left (by rw [hcard_mul, ← hm_prod]; exact dvd_mul_right _ _)
  have hdvd₂ : Nat.card K₂ ∣ mΛ :=
    (hcop_card m' mΛ (mul_comm mΛ m' ▸ hm_prod) hcop.symm).dvd_of_dvd_mul_left
      (by rw [mul_comm m' mΛ, hm_prod, ← hcard_mul]; exact dvd_mul_left _ _)
  rw [← hcard_K₂_eq]
  exact Nat.dvd_antisymm hdvd₂ hdvd₁

lemma lambdaPartQuot_empty_subsingleton : Subsingleton (lambdaPartQuot G ∅) :=
  (Nat.card_eq_one_iff_unique.mp (by rw [natCard_lambdaPartQuot, lambdaPartNat_empty])).1

@[simp]
lemma natCard_lambdaPartQuot_empty : Nat.card (lambdaPartQuot G ∅) = 1 := by
  rw [natCard_lambdaPartQuot, lambdaPartNat_empty]

end LambdaPartFinite

end LambdaPart

private noncomputable def hyperellipticNonZeroWEquiv {p : ℕ} [Fact p.Prime]
    (gK : Polynomial (ZMod p)) (h2 : (2 : ZMod p) ≠ 0) {d₀ : ZMod p} (hd₀ : d₀ ≠ 0) :
    { pt : HyperellipticAffinePoint gK d₀ // pt.w ≠ 0 } ≃ (goodTSet gK d₀) × Bool where
  toFun pt :=
    let ht : pt.1.t ∈ goodTSet gK d₀ := mem_goodTSet_iff.mpr ⟨pt.1.w, pt.2, pt.1.eq⟩
    (⟨pt.1.t, ht⟩, decide (pt.1.w = chosenW gK d₀ ht))
  invFun tb :=
    ⟨⟨tb.1.1, if tb.2 then chosenW gK d₀ tb.1.2 else -chosenW gK d₀ tb.1.2,
      by cases tb.2 <;> simp [chosenW_eq]⟩,
      by cases tb.2 <;> simp [chosenW_ne_zero]⟩
  left_inv pt := by
    have ht : pt.1.t ∈ goodTSet gK d₀ := mem_goodTSet_iff.mpr ⟨pt.1.w, pt.2, pt.1.eq⟩
    by_cases hw : pt.1.w = chosenW gK d₀ ht
    · exact Subtype.ext (HyperellipticAffinePoint.ext rfl (by simp [hw]))
    · have hsq : pt.1.w ^ 2 = (chosenW gK d₀ ht) ^ 2 :=
        mul_left_cancel₀ hd₀ (pt.1.eq.trans (chosenW_eq gK d₀ ht).symm)
      have hfac : (pt.1.w - chosenW gK d₀ ht) * (pt.1.w + chosenW gK d₀ ht) = 0 := by
        linear_combination hsq
      have hneg : pt.1.w = -chosenW gK d₀ ht := by
        rcases mul_eq_zero.mp hfac with h1 | h2'
        · exact absurd (sub_eq_zero.mp h1) hw
        · exact add_eq_zero_iff_eq_neg.mp h2'
      exact Subtype.ext (HyperellipticAffinePoint.ext rfl (by
        dsimp only; rw [decide_eq_false hw]; simp [hneg]))
  right_inv tb := by
    rcases tb with ⟨⟨t, ht⟩, b⟩
    cases b
    · have hne : -chosenW gK d₀ ht ≠ chosenW gK d₀ ht := fun h ↦ by
        have h2w : (2 : ZMod p) * chosenW gK d₀ ht = 0 := by linear_combination -h
        rcases mul_eq_zero.mp h2w with h20 | hw0
        · exact h2 h20
        · exact chosenW_ne_zero gK d₀ ht hw0
      simp [hne]
    · simp

section CnRSetSection
variable {E : EllipticModelℤ} {Crv : HyperellipticCurveData}
  (ϕ₁ ϕ₂ : OddMorphismData E Crv.g) {p : ℕ} [Fact p.Prime]
  (hp₁ : ϕ₁.HasGoodReductionAt p) (hp₂ : ϕ₂.HasGoodReductionAt p)
  {d₀ : ZMod p} (hd₀ : d₀ ≠ 0)

/-- **Notation 5.1**: `cnRSet` is the `Finset` of affine points `c ∈ C_{d₀}^aff(𝔽_p)` such that
`c.t ∈ A_n` and `(pr_Λ(ϕ₁(c)), pr_Λ(ϕ₂(c))) = R`. -/
noncomputable def cnRSet (Λ : Finset ℕ)
    (R : lambdaPartQuot (E.twistCurve d₀).toAffine.Point Λ ×
        lambdaPartQuot (E.twistCurve d₀).toAffine.Point Λ)
    (n : ℕ) :
    Finset (HyperellipticAffinePoint (Crv.g.map (Int.castRingHom (ZMod p))) d₀) :=
  let gK := Crv.g.map (Int.castRingHom (ZMod p))
  let G := (E.twistCurve d₀).toAffine.Point
  haveI : Finite (HyperellipticAffinePoint gK d₀) :=
    Finite.of_equiv _ (HyperellipticAffinePoint.equivProd gK d₀).symm
  letI : Fintype (HyperellipticAffinePoint gK d₀) := Fintype.ofFinite _
  Finset.univ.filter fun c ↦
    c.t ∈ spanSquarefreeSet ϕ₁ ϕ₂ hp₁ hp₂ hd₀ n ∧
      (prLambda G Λ (evalPointZMod ϕ₁ hp₁ hd₀ c),
       prLambda G Λ (evalPointZMod ϕ₂ hp₂ hd₀ c)) = R

@[simp]
lemma mem_cnRSet_iff (Λ : Finset ℕ)
    (R : lambdaPartQuot (E.twistCurve d₀).toAffine.Point Λ ×
        lambdaPartQuot (E.twistCurve d₀).toAffine.Point Λ)
    (n : ℕ)
    {c : HyperellipticAffinePoint (Crv.g.map (Int.castRingHom (ZMod p))) d₀} :
    c ∈ cnRSet ϕ₁ ϕ₂ hp₁ hp₂ hd₀ Λ R n ↔
      c.t ∈ spanSquarefreeSet ϕ₁ ϕ₂ hp₁ hp₂ hd₀ n ∧
        (prLambda (E.twistCurve d₀).toAffine.Point Λ (evalPointZMod ϕ₁ hp₁ hd₀ c),
         prLambda (E.twistCurve d₀).toAffine.Point Λ (evalPointZMod ϕ₂ hp₂ hd₀ c)) = R := by
  simp [cnRSet]

theorem cnRSet_empty_card_eq
    (R : lambdaPartQuot (E.twistCurve d₀).toAffine.Point ∅ ×
        lambdaPartQuot (E.twistCurve d₀).toAffine.Point ∅)
    (n : ℕ) :
    (cnRSet ϕ₁ ϕ₂ hp₁ hp₂ hd₀ ∅ R n).card =
      2 * (spanSquarefreeSet ϕ₁ ϕ₂ hp₁ hp₂ hd₀ n).card := by
  let gK := Crv.g.map (Int.castRingHom (ZMod p))
  let G := (E.twistCurve d₀).toAffine.Point
  have : Finite G := finite_point_of_finite _
  have : Subsingleton (lambdaPartQuot G ∅) := lambdaPartQuot_empty_subsingleton G
  let S := cnRSet ϕ₁ ϕ₂ hp₁ hp₂ hd₀ ∅ R n
  let A_n := spanSquarefreeSet ϕ₁ ϕ₂ hp₁ hp₂ hd₀ n
  have hcw : ∀ c ∈ S, c.w ≠ 0 := fun c hc ↦ by
    have htA := (Finset.mem_filter.mp ((mem_cnRSet_iff ϕ₁ ϕ₂ hp₁ hp₂ hd₀ ∅ R n).mp hc).1).1
    obtain ⟨w, hw0, hweq⟩ := mem_goodTSet_iff.mp htA
    intro h0
    have h0' := c.eq.symm
    rw [h0, sq, mul_zero, mul_zero, ← hweq] at h0'
    rcases mul_eq_zero.mp h0' with h | h
    · exact hd₀ h
    · exact hw0 (mul_self_eq_zero.mp (sq w ▸ h))
  let e₁ : ↥S ≃ { pt : { pt : HyperellipticAffinePoint gK d₀ // pt.w ≠ 0 } // pt.1.t ∈ A_n } :=
    { toFun := fun ⟨c, hc⟩ ↦ ⟨⟨c, hcw c hc⟩, ((mem_cnRSet_iff ϕ₁ ϕ₂ hp₁ hp₂ hd₀ ∅ R n).mp hc).1⟩
      invFun := fun ⟨⟨c, _⟩, hct⟩ ↦ ⟨c, (mem_cnRSet_iff ϕ₁ ϕ₂ hp₁ hp₂ hd₀ ∅ R n).mpr
        ⟨hct, Subsingleton.elim _ _⟩⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  let e₂ : { tb : (goodTSet gK d₀) × Bool // tb.1.1 ∈ A_n } ≃ ↥A_n × Bool :=
    { toFun := fun ⟨⟨⟨t, _⟩, b⟩, ht⟩ ↦ (⟨t, ht⟩, b)
      invFun := fun ⟨⟨t, ht⟩, b⟩ ↦ ⟨(⟨t, (Finset.mem_filter.mp ht).1⟩, b), ht⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  let e := e₁.trans ((Equiv.subtypeEquiv (hyperellipticNonZeroWEquiv gK hp₁.curve_good.two_ne_zero hd₀)
    fun _ ↦ Iff.rfl).trans e₂)
  simpa [S, A_n, Fintype.card_coe, Fintype.card_prod, Fintype.card_bool, mul_comm] using
    Fintype.card_congr e

theorem cnRSet_empty_card (n : ℕ) :
    (cnRSet ϕ₁ ϕ₂ hp₁ hp₂ hd₀ ∅ 0 n).card =
      2 * (spanSquarefreeSet ϕ₁ ϕ₂ hp₁ hp₂ hd₀ n).card :=
  cnRSet_empty_card_eq ϕ₁ ϕ₂ hp₁ hp₂ hd₀ 0 n

end CnRSetSection

end Notation51

/-! ## Section 5.2: Main Term `mainTermT` and Error Term `errorTermB` (Notation 5.2) -/

section Notation52

/-- **Notation 5.2**: Main term
`T(n) = (p/2) * ∏_{r ∈ P₁, r ∣ n} (1 - 1/r²) * ∏_{q ∈ P₂, q ∣ n} (1 - 1/q)(1 - 1/q²)`. -/
noncomputable def mainTermT (p : ℕ) (P₁ P₂ : Finset ℕ) (n : ℕ) : ℝ :=
  (p : ℝ) / 2 *
    (∏ r ∈ P₁.filter (· ∣ n), (1 - 1 / (r : ℝ) ^ 2)) *
    (∏ q ∈ P₂.filter (· ∣ n), (1 - 1 / (q : ℝ)) * (1 - 1 / (q : ℝ) ^ 2))

/-- **Notation 5.2**: Error term
`B(n) = √p * 2^{#{r ∈ P₁ : r ∣ n}} * ∏_{q ∈ P₂, q ∣ n} (2q + 2)`. -/
noncomputable def errorTermB (p : ℕ) (P₁ P₂ : Finset ℕ) (n : ℕ) : ℝ :=
  Real.sqrt p * (2 : ℝ) ^ (P₁.filter (· ∣ n)).card *
    (∏ q ∈ P₂.filter (· ∣ n), (2 * (q : ℝ) + 2))

lemma one_notMem_primeSetP1 (G : Type*) [AddCommGroup G] [Finite G] : 1 ∉ primeSetP1 G :=
  fun h ↦ Nat.not_prime_one (mem_primeSetP1_iff.mp h).1

lemma one_notMem_primeSetP2 (G : Type*) [AddCommGroup G] [Finite G] : 1 ∉ primeSetP2 G :=
  fun h ↦ Nat.not_prime_one (mem_primeSetP2_iff.mp h).1

private lemma filter_dvd_one_eq_empty {P : Finset ℕ} (hP : 1 ∉ P) :
    P.filter (· ∣ 1) = ∅ := by
  ext ℓ; simp only [Finset.mem_filter, Nat.dvd_one, Finset.notMem_empty, iff_false, not_and]
  rintro hℓ rfl; exact hP hℓ

private lemma filter_dvd_mul_prime_eq {P : Finset ℕ} (hP : ∀ ℓ ∈ P, ℓ.Prime)
    {q : ℕ} (hq : q.Prime) (n : ℕ) :
    P.filter (· ∣ n * q) = if q ∈ P then insert q (P.filter (· ∣ n)) else P.filter (· ∣ n) := by
  ext ℓ
  split_ifs with hqP <;> simp only [Finset.mem_filter, Finset.mem_insert] <;> constructor
  · rintro ⟨hℓP, hdvd⟩
    rcases (hP ℓ hℓP).dvd_mul.mp hdvd with hn | hqd
    · exact Or.inr ⟨hℓP, hn⟩
    · exact Or.inl ((hq.dvd_iff_eq (hP ℓ hℓP).ne_one).mp hqd).symm
  · rintro (rfl | ⟨hℓP, hn⟩)
    · exact ⟨hqP, dvd_mul_left _ _⟩
    · exact ⟨hℓP, dvd_mul_of_dvd_left hn q⟩
  · rintro ⟨hℓP, hdvd⟩
    refine ⟨hℓP, ?_⟩
    rcases (hP ℓ hℓP).dvd_mul.mp hdvd with hn | hqd
    · exact hn
    · exact absurd ((hq.dvd_iff_eq (hP ℓ hℓP).ne_one).mp hqd) (by rintro rfl; exact hqP hℓP)
  · rintro ⟨hℓP, hn⟩; exact ⟨hℓP, dvd_mul_of_dvd_left hn q⟩

section Notation52Mul
variable {p : ℕ} {P₁ P₂ : Finset ℕ}

lemma mainTermT_one (hP₁ : 1 ∉ P₁) (hP₂ : 1 ∉ P₂) :
    mainTermT p P₁ P₂ 1 = (p : ℝ) / 2 := by
  dsimp only [mainTermT]
  rw [filter_dvd_one_eq_empty hP₁, filter_dvd_one_eq_empty hP₂]; simp

lemma errorTermB_one (hP₁ : 1 ∉ P₁) (hP₂ : 1 ∉ P₂) :
    errorTermB p P₁ P₂ 1 = Real.sqrt p := by
  dsimp only [errorTermB]
  rw [filter_dvd_one_eq_empty hP₁, filter_dvd_one_eq_empty hP₂]; simp

lemma mainTermT_mul_prime (hP₁ : ∀ r ∈ P₁, r.Prime) (hP₂ : ∀ q ∈ P₂, q.Prime)
    {n q : ℕ} (hqP₂ : q ∈ P₂) (hq_not_P₁ : q ∉ P₁) (hqn : ¬ q ∣ n) :
    mainTermT p P₁ P₂ (n * q) =
      mainTermT p P₁ P₂ n * ((1 - 1 / (q : ℝ)) * (1 - 1 / (q : ℝ) ^ 2)) := by
  have hq : q.Prime := hP₂ q hqP₂
  have hqn' : q ∉ P₂.filter (· ∣ n) := fun h ↦ hqn (Finset.mem_filter.mp h).2
  dsimp only [mainTermT]
  rw [filter_dvd_mul_prime_eq hP₁ hq n, filter_dvd_mul_prime_eq hP₂ hq n]
  simp only [hq_not_P₁, hqP₂, ↓reduceIte, Finset.prod_insert hqn']
  ring

lemma errorTermB_mul_prime (hP₁ : ∀ r ∈ P₁, r.Prime) (hP₂ : ∀ q ∈ P₂, q.Prime)
    {n q : ℕ} (hqP₂ : q ∈ P₂) (hq_not_P₁ : q ∉ P₁) (hqn : ¬ q ∣ n) :
    errorTermB p P₁ P₂ (n * q) = errorTermB p P₁ P₂ n * (2 * (q : ℝ) + 2) := by
  have hq : q.Prime := hP₂ q hqP₂
  have hqn' : q ∉ P₂.filter (· ∣ n) := fun h ↦ hqn (Finset.mem_filter.mp h).2
  dsimp only [errorTermB]
  rw [filter_dvd_mul_prime_eq hP₁ hq n, filter_dvd_mul_prime_eq hP₂ hq n]
  simp only [hq_not_P₁, hqP₂, ↓reduceIte, Finset.prod_insert hqn']
  ring

end Notation52Mul

private lemma mainTermT_factors_bounds {P₁ P₂ : Finset ℕ}
    (hP₁ : ∀ r ∈ P₁, 1 ≤ r) (hP₂ : ∀ q ∈ P₂, 1 ≤ q) (n : ℕ) :
    (0 ≤ ∏ r ∈ P₁.filter (· ∣ n), (1 - 1 / (r : ℝ) ^ 2) ∧
      ∏ r ∈ P₁.filter (· ∣ n), (1 - 1 / (r : ℝ) ^ 2) ≤ 1) ∧
    (0 ≤ ∏ q ∈ P₂.filter (· ∣ n), (1 - 1 / (q : ℝ)) * (1 - 1 / (q : ℝ) ^ 2) ∧
      ∏ q ∈ P₂.filter (· ∣ n), (1 - 1 / (q : ℝ)) * (1 - 1 / (q : ℝ) ^ 2) ≤ 1) := by
  have h1 : ∀ r ∈ P₁.filter (· ∣ n), 0 ≤ 1 - 1 / (r : ℝ) ^ 2 ∧ 1 - 1 / (r : ℝ) ^ 2 ≤ 1 := by
    intro r hr
    have hr1 : (1 : ℝ) ≤ r := by exact_mod_cast hP₁ r (Finset.mem_filter.mp hr).1
    have hinv : 1 / (r : ℝ) ^ 2 ≤ 1 := div_le_one_of_le₀ (by nlinarith) (by positivity)
    exact ⟨by linarith, by linarith [show 0 ≤ 1 / (r : ℝ) ^ 2 by positivity]⟩
  have h2 : ∀ q ∈ P₂.filter (· ∣ n),
      0 ≤ (1 - 1 / (q : ℝ)) * (1 - 1 / (q : ℝ) ^ 2) ∧
      (1 - 1 / (q : ℝ)) * (1 - 1 / (q : ℝ) ^ 2) ≤ 1 := by
    intro q hq
    have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast hP₂ q (Finset.mem_filter.mp hq).1
    have hinv1 : 1 / (q : ℝ) ≤ 1 := div_le_one_of_le₀ hq1 (by positivity)
    have hinv2 : 1 / (q : ℝ) ^ 2 ≤ 1 := div_le_one_of_le₀ (by nlinarith) (by positivity)
    have h01 : 0 ≤ 1 / (q : ℝ) := by positivity
    have h02 : 0 ≤ 1 / (q : ℝ) ^ 2 := by positivity
    exact ⟨mul_nonneg (by linarith) (by linarith), by nlinarith⟩
  exact ⟨⟨Finset.prod_nonneg fun r hr ↦ (h1 r hr).1,
      Finset.prod_le_one₀ (fun r hr ↦ (h1 r hr).1) (fun r hr ↦ (h1 r hr).2)⟩,
    ⟨Finset.prod_nonneg fun q hq ↦ (h2 q hq).1,
      Finset.prod_le_one₀ (fun q hq ↦ (h2 q hq).1) (fun q hq ↦ (h2 q hq).2)⟩⟩

lemma mainTermT_nonneg (p : ℕ) {P₁ P₂ : Finset ℕ}
    (hP₁ : ∀ r ∈ P₁, 1 ≤ r) (hP₂ : ∀ q ∈ P₂, 1 ≤ q) (n : ℕ) :
    0 ≤ mainTermT p P₁ P₂ n := by
  have hb := mainTermT_factors_bounds hP₁ hP₂ n
  exact mul_nonneg (mul_nonneg (by positivity) hb.1.1) hb.2.1

lemma mainTermT_le_half_p (p : ℕ) {P₁ P₂ : Finset ℕ}
    (hP₁ : ∀ r ∈ P₁, 1 ≤ r) (hP₂ : ∀ q ∈ P₂, 1 ≤ q) (n : ℕ) :
    mainTermT p P₁ P₂ n ≤ (p : ℝ) / 2 := by
  have ⟨⟨_, h1⟩, ⟨h20, h2⟩⟩ := mainTermT_factors_bounds hP₁ hP₂ n
  dsimp only [mainTermT]
  exact (mul_le_mul (mul_le_mul_of_nonneg_left h1 (by positivity)) h2 h20 (by positivity)).trans_eq
    (by ring)

lemma errorTermB_nonneg (p : ℕ) (P₁ P₂ : Finset ℕ) (n : ℕ) :
    0 ≤ errorTermB p P₁ P₂ n := by
  unfold errorTermB
  exact mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) (by positivity))
    (Finset.prod_nonneg fun q _ ↦ by positivity)

lemma sqrt_le_errorTermB (p : ℕ) (P₁ P₂ : Finset ℕ) (n : ℕ) :
    Real.sqrt p ≤ errorTermB p P₁ P₂ n := by
  have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ (P₁.filter (· ∣ n)).card := one_le_pow₀ (by norm_num)
  have h2 : (1 : ℝ) ≤ ∏ q ∈ P₂.filter (· ∣ n), (2 * (q : ℝ) + 2) :=
    Finset.one_le_prod₀ fun q _ ↦ by linarith [show (0 : ℝ) ≤ (q : ℝ) by positivity]
  dsimp only [errorTermB]
  calc Real.sqrt p = Real.sqrt p * 1 * 1 := by ring
    _ ≤ Real.sqrt p * (2 : ℝ) ^ (P₁.filter (· ∣ n)).card *
          ∏ q ∈ P₂.filter (· ∣ n), (2 * (q : ℝ) + 2) :=
        mul_le_mul (mul_le_mul_of_nonneg_left h1 (Real.sqrt_nonneg _)) h2 (by positivity)
          (by positivity)

end Notation52

/-! ## Section 5.3: Linear Algebra over `V_ℓ` and Proposition 5.3 -/

section Prop53Section

section VectorSpaceHelpers

private lemma natCard_ne_zero_sub_one (α : Type*) [Zero α] [Finite α] :
    Nat.card { x : α // x ≠ 0 } = Nat.card α - 1 := by
  classical
  let _ : Fintype α := Fintype.ofFinite α
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_subtype,
    show Finset.univ.filter (fun x : α ↦ x ≠ 0) = Finset.univ.erase 0 from by ext; simp [and_comm],
    Finset.card_erase_of_mem (Finset.mem_univ 0), Finset.card_univ]

variable {ℓ : ℕ} [Fact ℓ.Prime] {V : Type*} [AddCommGroup V] [Finite V] [Module (ZMod ℓ) V]

private lemma card_space_eq_pow_finrank :
    Nat.card V = ℓ ^ Module.finrank (ZMod ℓ) V := by
  have : Module.Finite (ZMod ℓ) V := Module.Finite.of_finite
  rw [Module.natCard_eq_pow_finrank (K := ZMod ℓ), Nat.card_zmod]

private lemma addSubgroup_index_submodule (S : Submodule (ZMod ℓ) V) :
    S.toAddSubgroup.index = ℓ ^ (Module.finrank (ZMod ℓ) V - Module.finrank (ZMod ℓ) S) := by
  have : Module.Finite (ZMod ℓ) V := Module.Finite.of_finite
  have hmul : Nat.card S.toAddSubgroup * S.toAddSubgroup.index = Nat.card V :=
    S.toAddSubgroup.card_mul_index
  have hS : Nat.card S.toAddSubgroup = ℓ ^ Module.finrank (ZMod ℓ) S :=
    card_space_eq_pow_finrank (V := ↥S)
  have hV : Nat.card V = ℓ ^ Module.finrank (ZMod ℓ) V := card_space_eq_pow_finrank (V := V)
  have hpow : ℓ ^ Module.finrank (ZMod ℓ) S * ℓ ^ (Module.finrank (ZMod ℓ) V - Module.finrank (ZMod ℓ) S) =
      ℓ ^ Module.finrank (ZMod ℓ) V := by
    rw [← pow_add, Nat.add_sub_cancel' (Submodule.finrank_le S)]
  rw [hS, hV, ← hpow] at hmul
  exact Nat.eq_of_mul_eq_mul_left (pow_pos (Fact.out : ℓ.Prime).pos _) hmul

private lemma span_pair_eq_top_iff_ne_zero_of_finrank_one
    (hdim : Module.finrank (ZMod ℓ) V = 1) (v₁ v₂ : V) :
    Submodule.span (ZMod ℓ) ({v₁, v₂} : Set V) = ⊤ ↔ ¬ (v₁ = 0 ∧ v₂ = 0) := by
  have : Module.Finite (ZMod ℓ) V := Module.Finite.of_finite
  constructor
  · rintro hspan ⟨rfl, rfl⟩
    have hfr := congrArg (fun M : Submodule (ZMod ℓ) V ↦ Module.finrank (ZMod ℓ) M)
      (by simpa using hspan : (⊥ : Submodule (ZMod ℓ) V) = ⊤)
    rw [finrank_bot, finrank_top, hdim] at hfr
    omega
  · intro hne
    have hv : ∃ v ∈ ({v₁, v₂} : Set V), v ≠ 0 :=
      if h1 : v₁ = 0 then ⟨v₂, by simp, fun h2 ↦ hne ⟨h1, h2⟩⟩ else ⟨v₁, by simp, h1⟩
    rcases hv with ⟨v, hv_mem, hv0⟩
    have htop : (ZMod ℓ) ∙ v = ⊤ :=
      Submodule.eq_top_of_finrank_eq ((finrank_span_singleton hv0).trans hdim.symm)
    exact eq_top_iff.mpr (htop ▸ Submodule.span_mono (Set.singleton_subset_iff.mpr hv_mem))

private lemma card_lines_of_finrank_two (hdim : Module.finrank (ZMod ℓ) V = 2) :
    Nat.card { L : Submodule (ZMod ℓ) V // Module.finrank (ZMod ℓ) L = 1 } = ℓ + 1 := by
  classical
  have : Module.Finite (ZMod ℓ) V := Module.Finite.of_finite
  have : Finite (Submodule (ZMod ℓ) V) :=
    Finite.of_injective (fun L : Submodule (ZMod ℓ) V ↦ (L : Set V)) SetLike.coe_injective
  let _ : Fintype { v : V // v ≠ 0 } := Fintype.ofFinite _
  let _ : Fintype { L : Submodule (ZMod ℓ) V // Module.finrank (ZMod ℓ) L = 1 } := Fintype.ofFinite _
  let toLine : { v : V // v ≠ 0 } → { L : Submodule (ZMod ℓ) V // Module.finrank (ZMod ℓ) L = 1 } :=
    fun v ↦ ⟨(ZMod ℓ) ∙ v.1, finrank_span_singleton v.2⟩
  have hfib : ∀ L : { L : Submodule (ZMod ℓ) V // Module.finrank (ZMod ℓ) L = 1 },
      (Finset.univ.filter fun v ↦ toLine v = L).card = ℓ - 1 := by
    intro L
    let e : { v : { v : V // v ≠ 0 } // toLine v = L } ≃ { x : L.1 // x ≠ 0 } :=
      { toFun := fun ⟨v, hv⟩ ↦
          ⟨⟨v.1, (congrArg Subtype.val hv ▸ Submodule.subset_span (Set.mem_singleton _))⟩,
            fun h0 ↦ v.2 (congrArg Subtype.val h0)⟩
        invFun := fun ⟨x, hx⟩ ↦
          have hx0 : (x : V) ≠ 0 := fun h0 ↦ hx (Subtype.ext h0)
          ⟨⟨x.1, hx0⟩, Subtype.ext (Submodule.eq_of_le_of_finrank_eq
            (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr x.2))
            ((finrank_span_singleton hx0).trans L.2.symm))⟩
        left_inv := fun ⟨_, _⟩ ↦ rfl
        right_inv := fun ⟨_, _⟩ ↦ rfl }
    have hcard_L : Nat.card L.1 = ℓ := by
      rw [card_space_eq_pow_finrank (ℓ := ℓ) (V := L.1), L.2, pow_one]
    have hcard_fib : (Finset.univ.filter fun v ↦ toLine v = L).card =
        Nat.card { v : { v : V // v ≠ 0 } // toLine v = L } := by
      rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    rw [hcard_fib, Nat.card_congr e, natCard_ne_zero_sub_one, hcard_L]
  have hsum := Finset.card_eq_sum_card_fiberwise (s := (Finset.univ : Finset { v : V // v ≠ 0 }))
    (t := (Finset.univ : Finset { L : Submodule (ZMod ℓ) V // Module.finrank (ZMod ℓ) L = 1 }))
    (f := toLine) (fun _ _ ↦ Finset.mem_univ _)
  rw [Finset.card_univ] at hsum
  have hsum' : Fintype.card { v : V // v ≠ 0 } =
      (ℓ - 1) * Fintype.card { L : Submodule (ZMod ℓ) V // Module.finrank (ZMod ℓ) L = 1 } := by
    rw [hsum]
    trans ∑ _L : { L : Submodule (ZMod ℓ) V // Module.finrank (ZMod ℓ) L = 1 }, (ℓ - 1)
    · exact Finset.sum_congr rfl fun L _ ↦ by simpa [Finset.filter_comm] using hfib L
    · rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_comm]
  have hcard_Vnz : Fintype.card { v : V // v ≠ 0 } = ℓ ^ 2 - 1 := by
    rw [← Nat.card_eq_fintype_card, natCard_ne_zero_sub_one,
      card_space_eq_pow_finrank (ℓ := ℓ) (V := V), hdim]
  have hℓ2 : 2 ≤ ℓ := (Fact.out : ℓ.Prime).two_le
  have hfac : ℓ ^ 2 - 1 = (ℓ - 1) * (ℓ + 1) := by
    zify [show 1 ≤ ℓ ^ 2 by nlinarith, show 1 ≤ ℓ by omega]; ring
  rw [hcard_Vnz, hfac] at hsum'
  rw [Nat.card_eq_fintype_card]
  exact (Nat.mul_left_cancel (by omega : 0 < ℓ - 1) hsum').symm

private lemma indicator_span_eq_top_of_finrank_two
    (hdim : Module.finrank (ZMod ℓ) V = 2)
    [Fintype { L : Submodule (ZMod ℓ) V // Module.finrank (ZMod ℓ) L = 1 }] (v₁ v₂ : V) :
    (if Submodule.span (ZMod ℓ) ({v₁, v₂} : Set V) = ⊤ then (1 : ℝ) else 0) =
      1 - (∑ L : { L : Submodule (ZMod ℓ) V // Module.finrank (ZMod ℓ) L = 1 },
        if v₁ ∈ L.1 ∧ v₂ ∈ L.1 then (1 : ℝ) else 0) +
        (ℓ : ℝ) * (if v₁ = 0 ∧ v₂ = 0 then (1 : ℝ) else 0) := by
  have : Module.Finite (ZMod ℓ) V := Module.Finite.of_finite
  let S := Submodule.span (ZMod ℓ) ({v₁, v₂} : Set V)
  change (if S = ⊤ then (1 : ℝ) else 0) = _
  by_cases htop : S = ⊤
  · have hne0 : ¬ (v₁ = 0 ∧ v₂ = 0) := by
      rintro ⟨rfl, rfl⟩
      have hfr := congrArg (fun M : Submodule (ZMod ℓ) V ↦ Module.finrank (ZMod ℓ) M) htop
      rw [show S = ⊥ by simp [S], finrank_bot, finrank_top, hdim] at hfr
      omega
    have hnoL : ∀ L : { L : Submodule (ZMod ℓ) V // Module.finrank (ZMod ℓ) L = 1 },
        ¬ (v₁ ∈ L.1 ∧ v₂ ∈ L.1) := fun L ⟨h1, h2⟩ ↦ by
      have hLtop : L.1 = ⊤ := eq_top_iff.mpr (htop ▸ Submodule.span_le.mpr (by rintro x (rfl | rfl) <;> assumption))
      have hfr := congrArg (fun M : Submodule (ZMod ℓ) V ↦ Module.finrank (ZMod ℓ) M) hLtop
      rw [finrank_top, hdim] at hfr
      have h12 : (1 : ℕ) = 2 := L.2.symm.trans hfr
      omega
    simp [htop, hne0, hnoL]
  · by_cases hz : v₁ = 0 ∧ v₂ = 0
    · rcases hz with ⟨rfl, rfl⟩
      have hallL : ∀ L : { L : Submodule (ZMod ℓ) V // Module.finrank (ZMod ℓ) L = 1 },
          (0 : V) ∈ L.1 ∧ (0 : V) ∈ L.1 := fun L ↦ ⟨L.1.zero_mem, L.1.zero_mem⟩
      have hcard_lines : Fintype.card { L : Submodule (ZMod ℓ) V // Module.finrank (ZMod ℓ) L = 1 } = ℓ + 1 := by
        rw [← Nat.card_eq_fintype_card]; exact card_lines_of_finrank_two hdim
      simp [htop, hallL, hcard_lines]
    · have hS_ne_bot : S ≠ ⊥ := fun hbot ↦ hz
        ⟨(Submodule.mem_bot (ZMod ℓ)).mp (hbot ▸ Submodule.subset_span (by simp)),
         (Submodule.mem_bot (ZMod ℓ)).mp (hbot ▸ Submodule.subset_span (by simp))⟩
      have hfr_pos : 0 < Module.finrank (ZMod ℓ) S := by
        obtain ⟨v, hv_mem, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hS_ne_bot
        have hmono := Submodule.finrank_mono (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hv_mem))
        rw [finrank_span_singleton hv0] at hmono
        omega
      have hfr_lt : Module.finrank (ZMod ℓ) S < 2 := hdim ▸ Submodule.finrank_lt htop
      have hfr_eq : Module.finrank (ZMod ℓ) S = 1 := by omega
      let L₀ : { L : Submodule (ZMod ℓ) V // Module.finrank (ZMod ℓ) L = 1 } := ⟨S, hfr_eq⟩
      have huniq : ∀ L : { L : Submodule (ZMod ℓ) V // Module.finrank (ZMod ℓ) L = 1 },
          (v₁ ∈ L.1 ∧ v₂ ∈ L.1) ↔ L = L₀ := fun L ↦
        ⟨fun ⟨h1, h2⟩ ↦ (Subtype.ext (Submodule.eq_of_le_of_finrank_eq
            (Submodule.span_le.mpr (by rintro x (rfl | rfl) <;> assumption))
            (hfr_eq.trans L.2.symm))).symm,
         fun h ↦ h ▸ ⟨Submodule.subset_span (by simp), Submodule.subset_span (by simp)⟩⟩
      have hsum : (∑ L : { L : Submodule (ZMod ℓ) V // Module.finrank (ZMod ℓ) L = 1 },
          if v₁ ∈ L.1 ∧ v₂ ∈ L.1 then (1 : ℝ) else 0) = 1 := by
        simp only [huniq]; simp
      simp [htop, hz, hsum]

end VectorSpaceHelpers

section Prop53Helpers

private local instance instFactPrimeMemS1 {G : Type*} [AddCommGroup G] [Finite G] {n : ℕ}
    (r : ↥((primeSetP1 G).filter (· ∣ n))) : Fact r.1.Prime :=
  ⟨(mem_primeSetP1_iff.mp (Finset.mem_filter.mp r.2).1).1⟩

private local instance instFactPrimeMemS2 {G : Type*} [AddCommGroup G] [Finite G] {n : ℕ}
    (q : ↥((primeSetP2 G).filter (· ∣ n))) : Fact q.1.Prime :=
  ⟨(mem_primeSetP2_iff.mp (Finset.mem_filter.mp q.2).1).1⟩

private abbrev LineSubmodule (G : Type*) [AddCommGroup G] (q : ℕ) [Fact q.Prime] :=
  { L : Submodule (ZMod q) (ellMulQuot G q) // Module.finrank (ZMod q) L = 1 }

private noncomputable local instance instFintypeLineSubmodule {G : Type*} [AddCommGroup G] [Finite G]
    (q : ℕ) [Fact q.Prime] : Fintype (LineSubmodule G q) :=
  haveI : Finite (Submodule (ZMod q) (ellMulQuot G q)) :=
    Finite.of_injective (fun L : Submodule (ZMod q) (ellMulQuot G q) ↦ (L : Set (ellMulQuot G q)))
      SetLike.coe_injective
  Fintype.ofFinite _

private abbrev ChoiceP2 (G : Type*) [AddCommGroup G] (q : ℕ) [Fact q.Prime] :=
  Option (Option (LineSubmodule G q))

private def choiceP1Subgroup (G : Type*) [AddCommGroup G] (r : ℕ) (b : Bool) :
    AddSubgroup (ellMulQuot G r) :=
  if b then ⊤ else ⊥

private def choiceP1Weight (b : Bool) : ℝ :=
  if b then 1 else -1

private def choiceP2Subgroup {G : Type*} [AddCommGroup G] (q : ℕ) [Fact q.Prime]
    (b : ChoiceP2 G q) : AddSubgroup (ellMulQuot G q) :=
  match b with
  | none => ⊤
  | some (some L) => L.1.toAddSubgroup
  | some none => ⊥

private def choiceP2Weight {G : Type*} [AddCommGroup G] (q : ℕ) [Fact q.Prime]
    (b : ChoiceP2 G q) : ℝ :=
  match b with
  | none => 1
  | some (some _) => -1
  | some none => (q : ℝ)

private lemma sum_abs_choiceP1Weight : ∑ b : Bool, |choiceP1Weight b| = 2 := by
  rw [Fintype.sum_bool]; simp [choiceP1Weight]; norm_num

private lemma prod_indicator_eq_sum_choice {α : Type*} [DecidableEq α] [Fintype α]
    (B : α → Type*) [∀ a, Fintype (B a)]
    (w : ∀ a, B a → ℝ) (Q : α → Prop) (P : ∀ a, B a → Prop)
    [DecidablePred Q] [∀ a b, Decidable (P a b)]
    (hQ : ∀ a, (if Q a then (1 : ℝ) else 0) = ∑ b : B a, w a b * (if P a b then 1 else 0)) :
    (∏ a : α, if Q a then (1 : ℝ) else 0) =
      ∑ f : ∀ a, B a, (∏ a, w a (f a)) * (if ∀ a, P a (f a) then 1 else 0) := by
  simp_rw [hQ, Fintype.prod_sum, Finset.prod_mul_distrib]
  refine Finset.sum_congr rfl fun f _ ↦ ?_
  by_cases hf : ∀ a, P a (f a)
  · simp [hf]
  · push Not at hf
    obtain ⟨a₀, ha₀⟩ := hf
    have hz : (∏ a, if P a (f a) then (1 : ℝ) else 0) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ a₀) (by simp [ha₀])
    simp [show ¬ ∀ a, P a (f a) from fun h ↦ ha₀ (h a₀), hz]

section Prop53ChoiceLemmas
variable {G : Type*} [AddCommGroup G] [Finite G]

private lemma choiceP1Subgroup_index
    {n : ℕ} (r : ↥((primeSetP1 G).filter (· ∣ n))) (b : Bool) :
    (choiceP1Subgroup G r.1 b).index = if b then 1 else r.1 := by
  have hdim : Module.finrank (ZMod r.1) (ellMulQuot G r.1) = 1 :=
    (mem_primeSetP1_iff.mp (Finset.mem_filter.mp r.2).1).2.2
  cases b
  · simp only [choiceP1Subgroup, Bool.false_eq_true, ↓reduceIte]
    rw [AddSubgroup.index_bot, card_space_eq_pow_finrank (ℓ := r.1) (V := ellMulQuot G r.1), hdim, pow_one]
  · simp only [choiceP1Subgroup, ↓reduceIte]
    exact AddSubgroup.index_top

private lemma choiceP2Subgroup_index
    {n : ℕ} (q : ↥((primeSetP2 G).filter (· ∣ n))) (b : ChoiceP2 G q.1) :
    (choiceP2Subgroup q.1 b).index = match b with
      | none => 1
      | some (some _) => q.1
      | some none => q.1 ^ 2 := by
  have hdim : Module.finrank (ZMod q.1) (ellMulQuot G q.1) = 2 :=
    (mem_primeSetP2_iff.mp (Finset.mem_filter.mp q.2).1).2.2
  rcases b with _ | _ | L
  · exact AddSubgroup.index_top
  · change (⊥ : AddSubgroup (ellMulQuot G q.1)).index = q.1 ^ 2
    rw [AddSubgroup.index_bot, card_space_eq_pow_finrank (ℓ := q.1) (V := ellMulQuot G q.1), hdim]
  · change L.1.toAddSubgroup.index = q.1
    rw [addSubgroup_index_submodule, hdim, L.2]; simp

private lemma indicator_choiceP1
    {n : ℕ} (r : ↥((primeSetP1 G).filter (· ∣ n))) (v₁ v₂ : ellMulQuot G r.1) :
    (if Submodule.span (ZMod r.1) ({v₁, v₂} : Set (ellMulQuot G r.1)) = ⊤ then (1 : ℝ) else 0) =
      ∑ b : Bool, choiceP1Weight b *
        (if v₁ ∈ choiceP1Subgroup G r.1 b ∧ v₂ ∈ choiceP1Subgroup G r.1 b then (1 : ℝ) else 0) := by
  have hdim : Module.finrank (ZMod r.1) (ellMulQuot G r.1) = 1 :=
    (mem_primeSetP1_iff.mp (Finset.mem_filter.mp r.2).1).2.2
  simp only [span_pair_eq_top_iff_ne_zero_of_finrank_one hdim v₁ v₂, Fintype.sum_bool,
    choiceP1Weight, choiceP1Subgroup, ↓reduceIte, Bool.false_eq_true, AddSubgroup.mem_top,
    and_self, one_mul, AddSubgroup.mem_bot]
  by_cases hz : v₁ = 0 ∧ v₂ = 0 <;> simp [hz]

private lemma indicator_choiceP2
    {n : ℕ} (q : ↥((primeSetP2 G).filter (· ∣ n))) (v₁ v₂ : ellMulQuot G q.1) :
    (if Submodule.span (ZMod q.1) ({v₁, v₂} : Set (ellMulQuot G q.1)) = ⊤ then (1 : ℝ) else 0) =
      ∑ b : ChoiceP2 G q.1, choiceP2Weight q.1 b *
        (if v₁ ∈ choiceP2Subgroup q.1 b ∧ v₂ ∈ choiceP2Subgroup q.1 b then (1 : ℝ) else 0) := by
  have hdim : Module.finrank (ZMod q.1) (ellMulQuot G q.1) = 2 :=
    (mem_primeSetP2_iff.mp (Finset.mem_filter.mp q.2).1).2.2
  rw [indicator_span_eq_top_of_finrank_two hdim v₁ v₂, Fintype.sum_option, Fintype.sum_option]
  simp only [choiceP2Weight, choiceP2Subgroup, AddSubgroup.mem_top, and_self, ↓reduceIte,
    one_mul, AddSubgroup.mem_bot, Submodule.mem_toAddSubgroup, neg_one_mul, Finset.sum_neg_distrib]
  ring

private lemma sum_abs_choiceP2Weight
    {n : ℕ} (q : ↥((primeSetP2 G).filter (· ∣ n))) :
    ∑ b : ChoiceP2 G q.1, |choiceP2Weight q.1 b| = 2 * (q.1 : ℝ) + 2 := by
  have hdim : Module.finrank (ZMod q.1) (ellMulQuot G q.1) = 2 :=
    (mem_primeSetP2_iff.mp (Finset.mem_filter.mp q.2).1).2.2
  have hcard_lines : Fintype.card (LineSubmodule G q.1) = q.1 + 1 := by
    rw [← Nat.card_eq_fintype_card]; exact card_lines_of_finrank_two hdim
  rw [Fintype.sum_option, Fintype.sum_option]
  simp [choiceP2Weight, hcard_lines]; ring

private lemma sum_choiceP1_main
    {n : ℕ} (r : ↥((primeSetP1 G).filter (· ∣ n))) :
    ∑ b : Bool, choiceP1Weight b / ((choiceP1Subgroup G r.1 b).index : ℝ) ^ 2 =
      1 - 1 / (r.1 : ℝ) ^ 2 := by
  rw [Fintype.sum_bool]; simp [choiceP1Weight, choiceP1Subgroup_index]; ring

private lemma sum_choiceP2_main
    {n : ℕ} (q : ↥((primeSetP2 G).filter (· ∣ n))) :
    ∑ b : ChoiceP2 G q.1, choiceP2Weight q.1 b / ((choiceP2Subgroup q.1 b).index : ℝ) ^ 2 =
      (1 - 1 / (q.1 : ℝ)) * (1 - 1 / (q.1 : ℝ) ^ 2) := by
  have hdim : Module.finrank (ZMod q.1) (ellMulQuot G q.1) = 2 :=
    (mem_primeSetP2_iff.mp (Finset.mem_filter.mp q.2).1).2.2
  have hcard_lines : Fintype.card (LineSubmodule G q.1) = q.1 + 1 := by
    rw [← Nat.card_eq_fintype_card]; exact card_lines_of_finrank_two hdim
  have hq0 : (q.1 : ℝ) ≠ 0 := by exact_mod_cast (instFactPrimeMemS2 q).out.ne_zero
  rw [Fintype.sum_option, Fintype.sum_option]
  simp_rw [choiceP2Weight, choiceP2Subgroup_index]
  simp [hcard_lines]
  field_simp [hq0]; ring

private abbrev Prop53Idx (G : Type*) [AddCommGroup G] (n : ℕ) :=
  Unit ⊕ ↥((primeSetP1 G).filter (· ∣ n)) ⊕ ↥((primeSetP2 G).filter (· ∣ n))

private noncomputable def prop53ModI (Λ : Finset ℕ) (n : ℕ) : Prop53Idx G n → ℕ
  | Sum.inl () => lambdaPartNat G Λ
  | Sum.inr (Sum.inl r) => r.1
  | Sum.inr (Sum.inr q) => q.1

private lemma prop53ModI_pos (Λ : Finset ℕ) (n : ℕ) (i : Prop53Idx G n) :
    0 < prop53ModI (G := G) Λ n i := by
  rcases i with _ | r | q
  · exact lambdaPartNat_pos G Λ
  · exact (instFactPrimeMemS1 r).out.pos
  · exact (instFactPrimeMemS2 q).out.pos

private lemma prop53ModI_coprime (Λ : Finset ℕ) (n : ℕ)
    (hdisj : Disjoint (primeSetP1 G) (primeSetP2 G))
    (hnΛ : ∀ ℓ ∈ Λ, ¬ (ℓ ∣ n)) {i j : Prop53Idx G n} (hij : i ≠ j) :
    Nat.Coprime (prop53ModI (G := G) Λ n i) (prop53ModI (G := G) Λ n j) := by
  have hr_cop : ∀ r : ↥((primeSetP1 G).filter (· ∣ n)), Nat.Coprime (lambdaPartNat G Λ) r.1 :=
    fun r ↦ coprime_lambdaPartNat_of_not_dvd G Λ fun ℓ hℓ hℓr ↦
      hnΛ ℓ hℓ (hℓr.trans (Finset.mem_filter.mp r.2).2)
  have hq_cop : ∀ q : ↥((primeSetP2 G).filter (· ∣ n)), Nat.Coprime (lambdaPartNat G Λ) q.1 :=
    fun q ↦ coprime_lambdaPartNat_of_not_dvd G Λ fun ℓ hℓ hℓq ↦
      hnΛ ℓ hℓ (hℓq.trans (Finset.mem_filter.mp q.2).2)
  have hrq_ne : ∀ (r : ↥((primeSetP1 G).filter (· ∣ n)))
      (q : ↥((primeSetP2 G).filter (· ∣ n))), r.1 ≠ q.1 := fun r q heq ↦
    Finset.disjoint_left.mp hdisj (heq ▸ (Finset.mem_filter.mp r.2).1) (Finset.mem_filter.mp q.2).1
  have hcop_primes : ∀ {a b : ℕ}, a.Prime → b.Prime → a ≠ b → Nat.Coprime a b :=
    fun ha hb hne ↦ ha.coprime_iff_not_dvd.mpr fun h ↦ hne ((hb.dvd_iff_eq ha.ne_one).mp h).symm
  rcases i with _ | r₁ | q₁ <;> rcases j with _ | r₂ | q₂
  · exact absurd rfl hij
  · exact hr_cop r₂
  · exact hq_cop q₂
  · exact (hr_cop r₁).symm
  · exact hcop_primes (instFactPrimeMemS1 r₁).out (instFactPrimeMemS1 r₂).out
      fun h ↦ hij (congrArg (Sum.inr ∘ Sum.inl) (Subtype.ext h))
  · exact hcop_primes (instFactPrimeMemS1 r₁).out (instFactPrimeMemS2 q₂).out (hrq_ne r₁ q₂)
  · exact (hq_cop q₁).symm
  · exact hcop_primes (instFactPrimeMemS2 q₁).out (instFactPrimeMemS1 r₂).out (hrq_ne r₂ q₁).symm
  · exact hcop_primes (instFactPrimeMemS2 q₁).out (instFactPrimeMemS2 q₂).out
      fun h ↦ hij (congrArg (Sum.inr ∘ Sum.inr) (Subtype.ext h))

private abbrev Prop53Choice (G : Type*) [AddCommGroup G] [Finite G] (n : ℕ) :=
  (∀ _r : ↥((primeSetP1 G).filter (· ∣ n)), Bool) ×
    (∀ q : ↥((primeSetP2 G).filter (· ∣ n)), ChoiceP2 G q.1)

private noncomputable def prop53SubAt (Λ : Finset ℕ) (n : ℕ) (σ : Prop53Choice G n) :
    ∀ i : Prop53Idx G n, AddSubgroup (ellMulQuot G (prop53ModI (G := G) Λ n i))
  | Sum.inl () => ⊥
  | Sum.inr (Sum.inl r) => choiceP1Subgroup G r.1 (σ.1 r)
  | Sum.inr (Sum.inr q) => choiceP2Subgroup q.1 (σ.2 q)

private noncomputable def prop53M (Λ : Finset ℕ) (n : ℕ) (σ : Prop53Choice G n) : AddSubgroup G :=
  (AddSubgroup.pi Set.univ (prop53SubAt Λ n σ)).comap
    (AddMonoidHom.pi fun i ↦ ellMulQuotMk G (prop53ModI (G := G) Λ n i))

private noncomputable def prop53K (Λ : Finset ℕ) (n : ℕ) (σ : Prop53Choice G n) :
    AddSubgroup (G × G) :=
  (prop53M Λ n σ).prod (prop53M Λ n σ)

private noncomputable def prop53Wt (n : ℕ) (σ : Prop53Choice G n) : ℝ :=
  (∏ r : ↥((primeSetP1 G).filter (· ∣ n)), choiceP1Weight (σ.1 r)) *
    (∏ q : ↥((primeSetP2 G).filter (· ∣ n)), choiceP2Weight q.1 (σ.2 q))

private lemma prop53_U_le_K (Λ : Finset ℕ) (n : ℕ)
    (U : AddSubgroup G) (hUn : Nat.Coprime n (Nat.card U))
    (hUΛ : ∀ ℓ ∈ Λ, ¬ (ℓ ∣ Nat.card U)) (σ : Prop53Choice G n) :
    U.prod U ≤ prop53K Λ n σ := by
  rw [prop53K]
  refine AddSubgroup.prod_mono ?_ ?_ <;>
  · intro u hu
    rw [prop53M, AddSubgroup.mem_comap, AddSubgroup.mem_pi]
    intro i _
    have hcop_i : Nat.Coprime (prop53ModI (G := G) Λ n i) (Nat.card U) := by
      rcases i with _ | r | q
      · exact coprime_lambdaPartNat_of_not_dvd G Λ hUΛ
      · exact hUn.coprime_dvd_left (Finset.mem_filter.mp r.2).2
      · exact hUn.coprime_dvd_left (Finset.mem_filter.mp q.2).2
    have hu0 : ellMulQuotMk G (prop53ModI (G := G) Λ n i) u = 0 :=
      (ellMulQuotMk_eq_zero_iff u).mpr (subgroup_le_ellMulSubgroup_of_coprime U hcop_i hu)
    simp [hu0]

private lemma prop53_K_index (Λ : Finset ℕ) (n : ℕ)
    (hdisj : Disjoint (primeSetP1 G) (primeSetP2 G))
    (hnΛ : ∀ ℓ ∈ Λ, ¬ (ℓ ∣ n)) (σ : Prop53Choice G n) :
    (prop53K Λ n σ).index = (Nat.card (lambdaPartQuot G Λ)) ^ 2 *
      (∏ r : ↥((primeSetP1 G).filter (· ∣ n)), ((choiceP1Subgroup G r.1 (σ.1 r)).index) ^ 2) *
      (∏ q : ↥((primeSetP2 G).filter (· ∣ n)), ((choiceP2Subgroup q.1 (σ.2 q)).index) ^ 2) := by
  have hψ_surj : Function.Surjective
      (AddMonoidHom.pi fun i : Prop53Idx G n ↦ ellMulQuotMk G (prop53ModI (G := G) Λ n i)) :=
    ellMulQuotMk_multi_surjective _ (prop53ModI_pos Λ n) (fun _ _ h ↦ prop53ModI_coprime Λ n hdisj hnΛ h)
  let φ_sub_ψ : G →+ (∀ i : Prop53Idx G n,
      ellMulQuot G (prop53ModI (G := G) Λ n i) ⧸ prop53SubAt Λ n σ i) :=
    AddMonoidHom.pi fun i ↦
      (QuotientAddGroup.mk' (prop53SubAt Λ n σ i)).comp (ellMulQuotMk G (prop53ModI (G := G) Λ n i))
  have hcomp_surj : Function.Surjective φ_sub_ψ := fun z ↦ by
    choose x hx using fun i ↦ QuotientAddGroup.mk'_surjective (prop53SubAt Λ n σ i) (z i)
    obtain ⟨g, hg⟩ := hψ_surj x
    refine ⟨g, funext fun i ↦ ?_⟩
    have hgi : ellMulQuotMk G (prop53ModI (G := G) Λ n i) g = x i := congrFun hg i
    simp only [φ_sub_ψ, AddMonoidHom.pi_apply, AddMonoidHom.coe_comp, Function.comp_apply, hgi, hx i]
  have hcomp_ker : φ_sub_ψ.ker = prop53M Λ n σ := by
    ext g
    simp only [AddMonoidHom.mem_ker, funext_iff, φ_sub_ψ, AddMonoidHom.pi_apply,
      AddMonoidHom.coe_comp, Function.comp_apply, Pi.zero_apply, prop53M, AddSubgroup.mem_comap,
      AddSubgroup.mem_pi, Set.mem_univ, forall_const]
    exact forall_congr' fun _ ↦ QuotientAddGroup.eq_zero_iff _
  have hM_idx : (prop53M Λ n σ).index = Nat.card (lambdaPartQuot G Λ) *
      (∏ r : ↥((primeSetP1 G).filter (· ∣ n)), (choiceP1Subgroup G r.1 (σ.1 r)).index) *
      (∏ q : ↥((primeSetP2 G).filter (· ∣ n)), (choiceP2Subgroup q.1 (σ.2 q)).index) := by
    have hbot : ∀ m : ℕ, Nat.card (ellMulQuot G m ⧸ (⊥ : AddSubgroup (ellMulQuot G m))) =
        Nat.card (ellMulQuot G m) := fun m ↦ by
      rw [← AddSubgroup.index_eq_card, AddSubgroup.index_bot]
    rw [AddSubgroup.index_eq_card, ← hcomp_ker,
      Nat.card_congr (QuotientAddGroup.quotientKerEquivOfSurjective φ_sub_ψ hcomp_surj).toEquiv,
      Nat.card_pi, Fintype.prod_sum_type, Fintype.prod_sum_type, Fintype.prod_unique]
    simp only [prop53SubAt, hbot, AddSubgroup.index_eq_card]
    simp only [prop53ModI, mul_assoc]; rfl
  rw [prop53K, AddSubgroup.index_prod, ← sq, hM_idx]
  simp only [mul_pow, Finset.prod_pow]

private lemma prop53_mem_K_iff (Λ : Finset ℕ) (n : ℕ)
    (R : lambdaPartQuot G Λ × lambdaPartQuot G Λ) (R_G1 R_G2 : G)
    (h1Λ : prLambda G Λ R_G1 = R.1) (h2Λ : prLambda G Λ R_G2 = R.2)
    (h1r : ∀ r : ↥((primeSetP1 G).filter (· ∣ n)), ellMulQuotMk G r.1 R_G1 = 0)
    (h2r : ∀ r : ↥((primeSetP1 G).filter (· ∣ n)), ellMulQuotMk G r.1 R_G2 = 0)
    (h1q : ∀ q : ↥((primeSetP2 G).filter (· ∣ n)), ellMulQuotMk G q.1 R_G1 = 0)
    (h2q : ∀ q : ↥((primeSetP2 G).filter (· ∣ n)), ellMulQuotMk G q.1 R_G2 = 0)
    (σ : Prop53Choice G n) (x₁ x₂ : G) :
    (x₁ - R_G1, x₂ - R_G2) ∈ prop53K Λ n σ ↔
      (prLambda G Λ x₁ = R.1 ∧ prLambda G Λ x₂ = R.2) ∧
      (∀ r : ↥((primeSetP1 G).filter (· ∣ n)),
        ellMulQuotMk G r.1 x₁ ∈ choiceP1Subgroup G r.1 (σ.1 r) ∧
        ellMulQuotMk G r.1 x₂ ∈ choiceP1Subgroup G r.1 (σ.1 r)) ∧
      (∀ q : ↥((primeSetP2 G).filter (· ∣ n)),
        ellMulQuotMk G q.1 x₁ ∈ choiceP2Subgroup q.1 (σ.2 q) ∧
        ellMulQuotMk G q.1 x₂ ∈ choiceP2Subgroup q.1 (σ.2 q)) := by
  simp only [prop53K, prop53M, AddSubgroup.mem_prod, AddSubgroup.mem_comap, AddSubgroup.mem_pi,
    Set.mem_univ, forall_const, AddMonoidHom.pi_apply]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨⟨?_, ?_⟩, fun r ↦ ⟨?_, ?_⟩, fun q ↦ ⟨?_, ?_⟩⟩
    · have h10 : prLambda G Λ (x₁ - R_G1) = 0 := AddSubgroup.mem_bot.mp (h1 (Sum.inl ()))
      rwa [map_sub, h1Λ, sub_eq_zero] at h10
    · have h20 : prLambda G Λ (x₂ - R_G2) = 0 := AddSubgroup.mem_bot.mp (h2 (Sum.inl ()))
      rwa [map_sub, h2Λ, sub_eq_zero] at h20
    · have h := h1 (Sum.inr (Sum.inl r))
      change ellMulQuotMk G r.1 (x₁ - R_G1) ∈ choiceP1Subgroup G r.1 (σ.1 r) at h
      rwa [map_sub, h1r r, sub_zero] at h
    · have h := h2 (Sum.inr (Sum.inl r))
      change ellMulQuotMk G r.1 (x₂ - R_G2) ∈ choiceP1Subgroup G r.1 (σ.1 r) at h
      rwa [map_sub, h2r r, sub_zero] at h
    · have h := h1 (Sum.inr (Sum.inr q))
      change ellMulQuotMk G q.1 (x₁ - R_G1) ∈ choiceP2Subgroup q.1 (σ.2 q) at h
      rwa [map_sub, h1q q, sub_zero] at h
    · have h := h2 (Sum.inr (Sum.inr q))
      change ellMulQuotMk G q.1 (x₂ - R_G2) ∈ choiceP2Subgroup q.1 (σ.2 q) at h
      rwa [map_sub, h2q q, sub_zero] at h
  · rintro ⟨⟨hR1, hR2⟩, hr, hq⟩
    refine ⟨?_, ?_⟩
    · rintro (_ | r | q)
      · exact AddSubgroup.mem_bot.mpr (by
          change prLambda G Λ (x₁ - R_G1) = 0; rw [map_sub, h1Λ, hR1, sub_self])
      · change ellMulQuotMk G r.1 (x₁ - R_G1) ∈ choiceP1Subgroup G r.1 (σ.1 r)
        rw [map_sub, h1r r, sub_zero]; exact (hr r).1
      · change ellMulQuotMk G q.1 (x₁ - R_G1) ∈ choiceP2Subgroup q.1 (σ.2 q)
        rw [map_sub, h1q q, sub_zero]; exact (hq q).1
    · rintro (_ | r | q)
      · exact AddSubgroup.mem_bot.mpr (by
          change prLambda G Λ (x₂ - R_G2) = 0; rw [map_sub, h2Λ, hR2, sub_self])
      · change ellMulQuotMk G r.1 (x₂ - R_G2) ∈ choiceP1Subgroup G r.1 (σ.1 r)
        rw [map_sub, h2r r, sub_zero]; exact (hr r).2
      · change ellMulQuotMk G q.1 (x₂ - R_G2) ∈ choiceP2Subgroup q.1 (σ.2 q)
        rw [map_sub, h2q q, sub_zero]; exact (hq q).2

private lemma prop53_sum_abs_wt (p : ℕ) [Fact p.Prime] (n : ℕ) :
    ∑ σ : Prop53Choice G n, |prop53Wt n σ| =
      errorTermB p (primeSetP1 G) (primeSetP2 G) n / Real.sqrt p := by
  have hprod_abs : ∀ σ : Prop53Choice G n, |prop53Wt n σ| =
      (∏ r : ↥((primeSetP1 G).filter (· ∣ n)), |choiceP1Weight (σ.1 r)|) *
      (∏ q : ↥((primeSetP2 G).filter (· ∣ n)), |choiceP2Weight q.1 (σ.2 q)|) := fun σ ↦ by
    simp only [prop53Wt, abs_mul, Finset.abs_prod]
  simp_rw [hprod_abs]
  rw [Fintype.sum_prod_type]
  dsimp only
  rw [← Finset.sum_mul_sum]
  have hsqrt_pos : (0 : ℝ) < Real.sqrt p := Real.sqrt_pos.mpr (by exact_mod_cast (Fact.out : p.Prime).pos)
  have h_rhs : errorTermB p (primeSetP1 G) (primeSetP2 G) n / Real.sqrt p =
      (∏ _r : ↥((primeSetP1 G).filter (· ∣ n)), ∑ b : Bool, |choiceP1Weight b|) *
        (∏ q : ↥((primeSetP2 G).filter (· ∣ n)), ∑ b : ChoiceP2 G q.1, |choiceP2Weight q.1 b|) := by
    simp_rw [sum_abs_choiceP1Weight, sum_abs_choiceP2Weight]
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_coe,
      Finset.prod_coe_sort ((primeSetP2 G).filter (· ∣ n)) (fun q ↦ 2 * (q : ℝ) + 2)]
    dsimp only [errorTermB]; field_simp [hsqrt_pos.ne']
  rw [h_rhs]; symm
  simp_rw [Fintype.prod_sum]

private lemma prop53_sum_main_eq (p : ℕ) [Fact p.Prime] (Λ : Finset ℕ) (n : ℕ)
    (hdisj : Disjoint (primeSetP1 G) (primeSetP2 G)) (hnΛ : ∀ ℓ ∈ Λ, ¬ (ℓ ∣ n)) (M₀ : ℕ) :
    ∑ σ : Prop53Choice G n, prop53Wt n σ * ((M₀ : ℝ) / ((prop53K Λ n σ).index : ℝ)) =
      (M₀ : ℝ) / (p : ℝ) *
        (2 * mainTermT p (primeSetP1 G) (primeSetP2 G) n / (Nat.card (lambdaPartQuot G Λ) : ℝ) ^ 2) := by
  have hterm : ∀ σ : Prop53Choice G n,
      prop53Wt n σ * ((M₀ : ℝ) / ((prop53K Λ n σ).index : ℝ)) =
      ((M₀ : ℝ) / (Nat.card (lambdaPartQuot G Λ) : ℝ) ^ 2) *
        ((∏ r : ↥((primeSetP1 G).filter (· ∣ n)),
            choiceP1Weight (σ.1 r) / ((choiceP1Subgroup G r.1 (σ.1 r)).index : ℝ) ^ 2) *
         (∏ q : ↥((primeSetP2 G).filter (· ∣ n)),
            choiceP2Weight q.1 (σ.2 q) / ((choiceP2Subgroup q.1 (σ.2 q)).index : ℝ) ^ 2)) := fun σ ↦ by
    rw [prop53_K_index Λ n hdisj hnΛ σ]; dsimp only [prop53Wt]; push_cast
    rw [Finset.prod_div_distrib, Finset.prod_div_distrib]; ring
  simp_rw [hterm, ← Finset.mul_sum]
  rw [Fintype.sum_prod_type]
  dsimp only
  rw [← Finset.sum_mul_sum]
  have hp_ne : (p : ℝ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  have h_rhs : (M₀ : ℝ) / (p : ℝ) *
      (2 * mainTermT p (primeSetP1 G) (primeSetP2 G) n / (Nat.card (lambdaPartQuot G Λ) : ℝ) ^ 2) =
      ((M₀ : ℝ) / (Nat.card (lambdaPartQuot G Λ) : ℝ) ^ 2) *
        ((∏ r : ↥((primeSetP1 G).filter (· ∣ n)), (1 - 1 / (r.1 : ℝ) ^ 2)) *
         (∏ q : ↥((primeSetP2 G).filter (· ∣ n)), (1 - 1 / (q.1 : ℝ)) * (1 - 1 / (q.1 : ℝ) ^ 2))) := by
    rw [Finset.prod_coe_sort ((primeSetP1 G).filter (· ∣ n)) (fun r ↦ 1 - 1 / (r : ℝ) ^ 2),
      Finset.prod_coe_sort ((primeSetP2 G).filter (· ∣ n))
        (fun q ↦ (1 - 1 / (q : ℝ)) * (1 - 1 / (q : ℝ) ^ 2))]
    dsimp only [mainTermT]; field_simp [hp_ne]
  rw [h_rhs]; congr 1; symm
  simp_rw [← sum_choiceP1_main, ← sum_choiceP2_main, Fintype.prod_sum]

end Prop53ChoiceLemmas

private lemma card_hyperellipticAffinePoint_bounds' {Crv : HyperellipticCurveData}
    {p : ℕ} [Fact p.Prime] (hp : Crv.HasGoodReductionAt p) {d₀ : ZMod p} (hd₀ : d₀ ≠ 0) :
    let gK := Crv.g.map (Int.castRingHom (ZMod p))
    Nat.card { pt : HyperellipticAffinePoint gK d₀ // pt.w = 0 } ≤ 2 * Crv.genus + 2 ∧
    Nat.card (HyperellipticAffinePoint gK d₀) =
      2 * (goodTSet gK d₀).card + Nat.card { pt : HyperellipticAffinePoint gK d₀ // pt.w = 0 } := by
  intro gK
  classical
  have : Finite (HyperellipticAffinePoint gK d₀) :=
    Finite.of_equiv _ (HyperellipticAffinePoint.equivProd gK d₀).symm
  let _ : Fintype { pt : HyperellipticAffinePoint gK d₀ // pt.w ≠ 0 } := Fintype.ofFinite _
  let _ : Fintype { pt : HyperellipticAffinePoint gK d₀ // pt.w = 0 } := Fintype.ofFinite _
  have hpart : HyperellipticAffinePoint gK d₀ ≃
      { pt : HyperellipticAffinePoint gK d₀ // pt.w ≠ 0 } ⊕
      { pt : HyperellipticAffinePoint gK d₀ // pt.w = 0 } :=
    { toFun := fun pt ↦ if h : pt.w = 0 then Sum.inr ⟨pt, h⟩ else Sum.inl ⟨pt, h⟩
      invFun := fun s ↦ s.elim Subtype.val Subtype.val
      left_inv := fun pt ↦ by by_cases h : pt.w = 0 <;> simp [h]
      right_inv := fun s ↦ by rcases s with ⟨pt, h⟩ | ⟨pt, h⟩ <;> simp [h] }
  have hgK_ne : gK ≠ 0 := fun h0 ↦ by
    have hpos : 0 < gK.natDegree := hp.deg_pos_zmod
    rw [h0, Polynomial.natDegree_zero] at hpos; omega
  have hcard_z : Nat.card { pt : HyperellipticAffinePoint gK d₀ // pt.w = 0 } ≤
      2 * Crv.genus + 2 := by
    let Z := { pt : HyperellipticAffinePoint gK d₀ // pt.w = 0 }
    let f : Z → gK.roots.toFinset := fun ⟨pt, hpt⟩ ↦
      ⟨pt.t, Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hgK_ne).mpr (by
        have heq := pt.eq; rw [hpt, sq, mul_zero, mul_zero] at heq; exact heq.symm))⟩
    have hf : Function.Injective f := fun ⟨p₁, hp₁⟩ ⟨p₂, hp₂⟩ h ↦
      Subtype.ext (HyperellipticAffinePoint.ext (congrArg Subtype.val h) (hp₁.trans hp₂.symm))
    have hdeg_le : gK.natDegree ≤ 2 * Crv.genus + 2 := by
      change (Crv.polyK (ZMod p)).natDegree ≤ 2 * Crv.genus + 2
      rw [hp.natDegree_polyK_zmod]; rcases Crv.deg_range with h | h <;> omega
    rw [Nat.card_eq_fintype_card]
    change Fintype.card Z ≤ 2 * Crv.genus + 2
    have hle1 : Fintype.card Z ≤ gK.roots.toFinset.card := by
      rw [← Fintype.card_coe gK.roots.toFinset]; exact Fintype.card_le_of_injective f hf
    exact hle1.trans ((Multiset.toFinset_card_le _).trans ((Polynomial.card_roots' gK).trans hdeg_le))
  refine ⟨hcard_z, ?_⟩
  rw [Nat.card_congr hpart, Nat.card_eq_fintype_card, Fintype.card_sum,
    ← Nat.card_eq_fintype_card (α := { pt : HyperellipticAffinePoint gK d₀ // pt.w ≠ 0 }),
    Nat.card_congr (hyperellipticNonZeroWEquiv gK hp.two_ne_zero hd₀), Nat.card_eq_fintype_card,
    Fintype.card_prod, Fintype.card_coe, Fintype.card_bool, mul_comm, Nat.card_eq_fintype_card]

section Prop53Discrepancy
variable (H : HypothesesH0ToH2) {p : ℕ} [Fact p.Prime] (hp₀ : H.P₀ ≤ p)
  {d₀ : ZMod p} (hd₀ : d₀ ≠ 0)

private noncomputable def prop53FInd [Finite (H.E.twistCurve d₀).toAffine.Point] (Λ : Finset ℕ)
    (R : lambdaPartQuot (H.E.twistCurve d₀).toAffine.Point Λ ×
        lambdaPartQuot (H.E.twistCurve d₀).toAffine.Point Λ)
    (n : ℕ) (c : HyperellipticAffinePoint (H.C.g.map (Int.castRingHom (ZMod p))) d₀) : ℝ :=
  let hp₁ := H.good₁ p hp₀ Fact.out
  let hp₂ := H.good₂ p hp₀ Fact.out
  let G := (H.E.twistCurve d₀).toAffine.Point
  let x₁ := evalPointZMod H.ϕ₁ hp₁ hd₀ c
  let x₂ := evalPointZMod H.ϕ₂ hp₂ hd₀ c
  (if prLambda G Λ x₁ = R.1 ∧ prLambda G Λ x₂ = R.2 then (1 : ℝ) else 0) *
    (∏ r : ↥((primeSetP1 G).filter (· ∣ n)),
      if Submodule.span (ZMod r.1) ({ellMulQuotMk G r.1 x₁, ellMulQuotMk G r.1 x₂} :
        Set (ellMulQuot G r.1)) = ⊤ then (1 : ℝ) else 0) *
    (∏ q : ↥((primeSetP2 G).filter (· ∣ n)),
      if Submodule.span (ZMod q.1) ({ellMulQuotMk G q.1 x₁, ellMulQuotMk G q.1 x₂} :
        Set (ellMulQuot G q.1)) = ⊤ then (1 : ℝ) else 0)

private lemma prop53_F_ind_expand [Finite (H.E.twistCurve d₀).toAffine.Point] (Λ : Finset ℕ)
    (R : lambdaPartQuot (H.E.twistCurve d₀).toAffine.Point Λ ×
        lambdaPartQuot (H.E.twistCurve d₀).toAffine.Point Λ)
    (n : ℕ)
    (R_G1 R_G2 : (H.E.twistCurve d₀).toAffine.Point)
    (h1Λ : prLambda (H.E.twistCurve d₀).toAffine.Point Λ R_G1 = R.1)
    (h2Λ : prLambda (H.E.twistCurve d₀).toAffine.Point Λ R_G2 = R.2)
    (h1r : ∀ r : ↥((primeSetP1 (H.E.twistCurve d₀).toAffine.Point).filter (· ∣ n)),
      ellMulQuotMk (H.E.twistCurve d₀).toAffine.Point r.1 R_G1 = 0)
    (h2r : ∀ r : ↥((primeSetP1 (H.E.twistCurve d₀).toAffine.Point).filter (· ∣ n)),
      ellMulQuotMk (H.E.twistCurve d₀).toAffine.Point r.1 R_G2 = 0)
    (h1q : ∀ q : ↥((primeSetP2 (H.E.twistCurve d₀).toAffine.Point).filter (· ∣ n)),
      ellMulQuotMk (H.E.twistCurve d₀).toAffine.Point q.1 R_G1 = 0)
    (h2q : ∀ q : ↥((primeSetP2 (H.E.twistCurve d₀).toAffine.Point).filter (· ∣ n)),
      ellMulQuotMk (H.E.twistCurve d₀).toAffine.Point q.1 R_G2 = 0)
    (c : HyperellipticAffinePoint (H.C.g.map (Int.castRingHom (ZMod p))) d₀) :
    let hp₁ := H.good₁ p hp₀ Fact.out
    let hp₂ := H.good₂ p hp₀ Fact.out
    let G := (H.E.twistCurve d₀).toAffine.Point
    prop53FInd H hp₀ hd₀ Λ R n c = ∑ σ : Prop53Choice G n, prop53Wt n σ *
      (if (evalPointZMod H.ϕ₁ hp₁ hd₀ c - R_G1, evalPointZMod H.ϕ₂ hp₂ hd₀ c - R_G2) ∈
          prop53K Λ n σ then (1 : ℝ) else 0) := by
  intro hp₁ hp₂ G
  let x₁ := evalPointZMod H.ϕ₁ hp₁ hd₀ c
  let x₂ := evalPointZMod H.ϕ₂ hp₂ hd₀ c
  have hmul1 : (∏ r : ↥((primeSetP1 G).filter (· ∣ n)),
      if Submodule.span (ZMod r.1) ({ellMulQuotMk G r.1 x₁, ellMulQuotMk G r.1 x₂} :
        Set (ellMulQuot G r.1)) = ⊤ then (1 : ℝ) else 0) =
      ∑ f : ↥((primeSetP1 G).filter (· ∣ n)) → Bool, (∏ a, choiceP1Weight (f a)) *
        (if ∀ a, ellMulQuotMk G a.1 x₁ ∈ choiceP1Subgroup G a.1 (f a) ∧
            ellMulQuotMk G a.1 x₂ ∈ choiceP1Subgroup G a.1 (f a) then (1 : ℝ) else 0) :=
    prod_indicator_eq_sum_choice (fun _ ↦ Bool) (fun _ b ↦ choiceP1Weight b) _ _
      (fun r ↦ indicator_choiceP1 r (ellMulQuotMk G r.1 x₁) (ellMulQuotMk G r.1 x₂))
  have hmul2 : (∏ q : ↥((primeSetP2 G).filter (· ∣ n)),
      if Submodule.span (ZMod q.1) ({ellMulQuotMk G q.1 x₁, ellMulQuotMk G q.1 x₂} :
        Set (ellMulQuot G q.1)) = ⊤ then (1 : ℝ) else 0) =
      ∑ f : ∀ q : ↥((primeSetP2 G).filter (· ∣ n)), ChoiceP2 G q.1,
        (∏ a, choiceP2Weight a.1 (f a)) *
          (if ∀ a, ellMulQuotMk G a.1 x₁ ∈ choiceP2Subgroup a.1 (f a) ∧
              ellMulQuotMk G a.1 x₂ ∈ choiceP2Subgroup a.1 (f a) then (1 : ℝ) else 0) :=
    prod_indicator_eq_sum_choice (fun q : ↥((primeSetP2 G).filter (· ∣ n)) ↦ ChoiceP2 G q.1)
      (fun q b ↦ choiceP2Weight q.1 b) _ _
      (fun q ↦ indicator_choiceP2 q (ellMulQuotMk G q.1 x₁) (ellMulQuotMk G q.1 x₂))
  change (if prLambda G Λ x₁ = R.1 ∧ prLambda G Λ x₂ = R.2 then (1 : ℝ) else 0) *
      (∏ r : ↥((primeSetP1 G).filter (· ∣ n)),
        if Submodule.span (ZMod r.1) ({ellMulQuotMk G r.1 x₁, ellMulQuotMk G r.1 x₂} :
          Set (ellMulQuot G r.1)) = ⊤ then (1 : ℝ) else 0) *
      (∏ q : ↥((primeSetP2 G).filter (· ∣ n)),
        if Submodule.span (ZMod q.1) ({ellMulQuotMk G q.1 x₁, ellMulQuotMk G q.1 x₂} :
          Set (ellMulQuot G q.1)) = ⊤ then (1 : ℝ) else 0) = _
  rw [hmul1, hmul2]
  conv_lhs => arg 1; rw [Finset.mul_sum]
  rw [Finset.sum_mul, Fintype.sum_prod_type]
  simp_rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun σ₁ _ ↦ Finset.sum_congr rfl fun σ₂ _ ↦ ?_
  dsimp only [prop53Wt]
  rw [prop53_mem_K_iff (G := G) Λ n R R_G1 R_G2 h1Λ h2Λ h1r h2r h1q h2q (σ₁, σ₂) x₁ x₂]
  by_cases hR : prLambda G Λ x₁ = R.1 ∧ prLambda G Λ x₂ = R.2
  · by_cases h1 : ∀ a, ellMulQuotMk G a.1 x₁ ∈ choiceP1Subgroup G a.1 (σ₁ a) ∧
      ellMulQuotMk G a.1 x₂ ∈ choiceP1Subgroup G a.1 (σ₁ a)
    · by_cases h2 : ∀ a, ellMulQuotMk G a.1 x₁ ∈ choiceP2Subgroup a.1 (σ₂ a) ∧
        ellMulQuotMk G a.1 x₂ ∈ choiceP2Subgroup a.1 (σ₂ a)
      · simp only [hR, h1, h2, implies_true, and_self, ite_true, one_mul, mul_one]
      · simp only [h2, ite_false, mul_zero, and_false]
    · simp only [h1, ite_false, zero_mul, mul_zero, false_and, and_false]
  · simp only [hR, ite_false, zero_mul, mul_zero, false_and]

private lemma prop53_F_ind_val_and_sum_diff [Finite (H.E.twistCurve d₀).toAffine.Point] (Λ : Finset ℕ)
    (R : lambdaPartQuot (H.E.twistCurve d₀).toAffine.Point Λ ×
        lambdaPartQuot (H.E.twistCurve d₀).toAffine.Point Λ)
    (n : ℕ) (hn_pos : 0 < n) (hn_dvd : n ∣ Nat.card (H.E.twistCurve d₀).toAffine.Point)
    (hunion_P : primeSetP1 (H.E.twistCurve d₀).toAffine.Point ∪
      primeSetP2 (H.E.twistCurve d₀).toAffine.Point =
      (Nat.card (H.E.twistCurve d₀).toAffine.Point).primeFactors) :
    let hp₁ := H.good₁ p hp₀ Fact.out
    let hp₂ := H.good₂ p hp₀ Fact.out
    let gK := H.C.g.map (Int.castRingHom (ZMod p))
    haveI : Finite (HyperellipticAffinePoint gK d₀) :=
      Finite.of_equiv _ (HyperellipticAffinePoint.equivProd gK d₀).symm
    let _ : Fintype (HyperellipticAffinePoint gK d₀) := Fintype.ofFinite _
    let Z_fin : Finset (HyperellipticAffinePoint gK d₀) := Finset.univ.filter fun c ↦ c.w = 0
    0 ≤ (∑ c : HyperellipticAffinePoint gK d₀, prop53FInd H hp₀ hd₀ Λ R n c) -
      ((cnRSet H.ϕ₁ H.ϕ₂ hp₁ hp₂ hd₀ Λ R n).card : ℝ) ∧
    (∑ c : HyperellipticAffinePoint gK d₀, prop53FInd H hp₀ hd₀ Λ R n c) -
      ((cnRSet H.ϕ₁ H.ϕ₂ hp₁ hp₂ hd₀ Λ R n).card : ℝ) ≤ (Z_fin.card : ℝ) := by
  intro hp₁ hp₂ gK _ Z_fin
  let G := (H.E.twistCurve d₀).toAffine.Point
  have : (H.E.toWeierstrassCurve (ZMod p)).IsElliptic := H.E.isElliptic_zmod hp₁.elliptic_good
  have : (H.E.twistCurve d₀).IsElliptic := isElliptic_twist_of_isElliptic H.E hd₀
  have hF_val : ∀ c : HyperellipticAffinePoint gK d₀,
      prop53FInd H hp₀ hd₀ Λ R n c = 0 ∨ prop53FInd H hp₀ hd₀ Λ R n c = 1 := fun c ↦ by
    let x₁ := evalPointZMod H.ϕ₁ hp₁ hd₀ c
    let x₂ := evalPointZMod H.ϕ₂ hp₂ hd₀ c
    let P₁ : ↥((primeSetP1 G).filter (· ∣ n)) → Prop := fun r ↦
      Submodule.span (ZMod r.1) ({ellMulQuotMk G r.1 x₁, ellMulQuotMk G r.1 x₂} :
        Set (ellMulQuot G r.1)) = ⊤
    let P₂ : ↥((primeSetP2 G).filter (· ∣ n)) → Prop := fun q ↦
      Submodule.span (ZMod q.1) ({ellMulQuotMk G q.1 x₁, ellMulQuotMk G q.1 x₂} :
        Set (ellMulQuot G q.1)) = ⊤
    have hF_eq : prop53FInd H hp₀ hd₀ Λ R n c =
        (if prLambda G Λ x₁ = R.1 ∧ prLambda G Λ x₂ = R.2 then (1 : ℝ) else 0) *
          (∏ r, if P₁ r then (1 : ℝ) else 0) * (∏ q, if P₂ q then (1 : ℝ) else 0) := rfl
    rw [hF_eq]
    by_cases h1 : ∀ r, P₁ r
    · by_cases h2 : ∀ q, P₂ q
      · by_cases hR : prLambda G Λ x₁ = R.1 ∧ prLambda G Λ x₂ = R.2
        · have h1' : (∏ r, if P₁ r then (1 : ℝ) else 0) = 1 :=
            Finset.prod_eq_one fun r _ ↦ by simp [h1 r]
          have h2' : (∏ q, if P₂ q then (1 : ℝ) else 0) = 1 :=
            Finset.prod_eq_one fun q _ ↦ by simp [h2 q]
          right; rw [h1', h2']; simp [hR]
        · left; simp [hR]
      · push Not at h2; obtain ⟨q, hq⟩ := h2
        have h2' : (∏ q, if P₂ q then (1 : ℝ) else 0) = 0 :=
          Finset.prod_eq_zero (Finset.mem_univ q) (by simp [hq])
        left; rw [h2', mul_zero]
    · push Not at h1; obtain ⟨r, hr⟩ := h1
      have h1' : (∏ r, if P₁ r then (1 : ℝ) else 0) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ r) (by simp [hr])
      left; rw [h1', mul_zero, zero_mul]
  have h_n_pf_iff : ∀ ℓ : ℕ, ℓ ∈ n.primeFactors ↔
      ℓ ∈ (primeSetP1 G).filter (· ∣ n) ∨ ℓ ∈ (primeSetP2 G).filter (· ∣ n) := fun ℓ ↦ by
    constructor
    · intro hℓ
      have hℓG := Nat.primeFactors_mono hn_dvd Nat.card_pos.ne' hℓ
      rw [← hunion_P, Finset.mem_union] at hℓG
      rcases hℓG with h1 | h2
      · exact Or.inl (Finset.mem_filter.mpr ⟨h1, (Nat.mem_primeFactors.mp hℓ).2.1⟩)
      · exact Or.inr (Finset.mem_filter.mpr ⟨h2, (Nat.mem_primeFactors.mp hℓ).2.1⟩)
    · rintro (h1 | h2)
      · exact Nat.mem_primeFactors.mpr
          ⟨(mem_primeSetP1_iff.mp (Finset.mem_filter.mp h1).1).1, (Finset.mem_filter.mp h1).2, hn_pos.ne'⟩
      · exact Nat.mem_primeFactors.mpr
          ⟨(mem_primeSetP2_iff.mp (Finset.mem_filter.mp h2).1).1, (Finset.mem_filter.mp h2).2, hn_pos.ne'⟩
  have hF_nz : ∀ c : HyperellipticAffinePoint gK d₀, c.w ≠ 0 →
      prop53FInd H hp₀ hd₀ Λ R n c = if c ∈ cnRSet H.ϕ₁ H.ϕ₂ hp₁ hp₂ hd₀ Λ R n then 1 else 0 := by
    intro c hcw
    have htA : c.t ∈ goodTSet gK d₀ := mem_goodTSet_iff.mpr ⟨c.w, hcw, c.eq⟩
    have hspan_c : ∀ (ℓ : ℕ) [Fact ℓ.Prime], c.t ∈ spanPrimeSet H.ϕ₁ H.ϕ₂ hp₁ hp₂ hd₀ ℓ ↔
        Submodule.span (ZMod ℓ)
          ({ellMulQuotMk G ℓ (evalPointZMod H.ϕ₁ hp₁ hd₀ c),
            ellMulQuotMk G ℓ (evalPointZMod H.ϕ₂ hp₂ hd₀ c)} : Set _) = ⊤ := fun ℓ _ ↦ by
      rw [mem_spanPrimeSet_iff_of_mem H.ϕ₁ H.ϕ₂ hp₁ hp₂ hd₀ ℓ htA, ellMulQuot_span_eq_top_iff_zmultiples]
      have hsign := (remark_3_6_sign_indep H.ϕ₁ H.ϕ₂ hp₁ hp₂ hd₀ c (chosenPoint gK d₀ htA) rfl).2.2 ℓ
      dsimp only at hsign ⊢; rw [hsign]
    have hmem_iff : c ∈ cnRSet H.ϕ₁ H.ϕ₂ hp₁ hp₂ hd₀ Λ R n ↔
        (prLambda G Λ (evalPointZMod H.ϕ₁ hp₁ hd₀ c) = R.1 ∧
         prLambda G Λ (evalPointZMod H.ϕ₂ hp₂ hd₀ c) = R.2) ∧
        (∀ r : ↥((primeSetP1 G).filter (· ∣ n)), Submodule.span (ZMod r.1)
          ({ellMulQuotMk G r.1 (evalPointZMod H.ϕ₁ hp₁ hd₀ c),
            ellMulQuotMk G r.1 (evalPointZMod H.ϕ₂ hp₂ hd₀ c)} : Set _) = ⊤) ∧
        (∀ q : ↥((primeSetP2 G).filter (· ∣ n)), Submodule.span (ZMod q.1)
          ({ellMulQuotMk G q.1 (evalPointZMod H.ϕ₁ hp₁ hd₀ c),
            ellMulQuotMk G q.1 (evalPointZMod H.ϕ₂ hp₂ hd₀ c)} : Set _) = ⊤) := by
      rw [mem_cnRSet_iff]
      simp only [Prod.ext_iff, spanSquarefreeSet, Finset.mem_filter]
      constructor
      · rintro ⟨⟨_, hsp⟩, hR⟩
        exact ⟨hR, fun r ↦ (hspan_c r.1).mp (hsp r.1 ((h_n_pf_iff r.1).mpr (Or.inl r.2))),
          fun q ↦ (hspan_c q.1).mp (hsp q.1 ((h_n_pf_iff q.1).mpr (Or.inr q.2)))⟩
      · rintro ⟨hR, h1, h2⟩
        refine ⟨⟨htA, fun ℓ hℓ ↦ ?_⟩, hR⟩
        have : Fact ℓ.Prime := ⟨Nat.prime_of_mem_primeFactors hℓ⟩
        rcases (h_n_pf_iff ℓ).mp hℓ with h1ℓ | h2ℓ
        · exact (hspan_c ℓ).mpr (h1 ⟨ℓ, h1ℓ⟩)
        · exact (hspan_c ℓ).mpr (h2 ⟨ℓ, h2ℓ⟩)
    let x₁ := evalPointZMod H.ϕ₁ hp₁ hd₀ c
    let x₂ := evalPointZMod H.ϕ₂ hp₂ hd₀ c
    let P₁ : ↥((primeSetP1 G).filter (· ∣ n)) → Prop := fun r ↦
      Submodule.span (ZMod r.1) ({ellMulQuotMk G r.1 x₁, ellMulQuotMk G r.1 x₂} :
        Set (ellMulQuot G r.1)) = ⊤
    let P₂ : ↥((primeSetP2 G).filter (· ∣ n)) → Prop := fun q ↦
      Submodule.span (ZMod q.1) ({ellMulQuotMk G q.1 x₁, ellMulQuotMk G q.1 x₂} :
        Set (ellMulQuot G q.1)) = ⊤
    change (if prLambda G Λ x₁ = R.1 ∧ prLambda G Λ x₂ = R.2 then (1 : ℝ) else 0) *
        (∏ r, if P₁ r then (1 : ℝ) else 0) * (∏ q, if P₂ q then (1 : ℝ) else 0) = _
    simp only [hmem_iff]
    by_cases hR : prLambda G Λ x₁ = R.1 ∧ prLambda G Λ x₂ = R.2
    · by_cases h1 : ∀ r, P₁ r
      · by_cases h2 : ∀ q, P₂ q
        · have h1' : (∏ r, if P₁ r then (1 : ℝ) else 0) = 1 :=
            Finset.prod_eq_one fun r _ ↦ by simp [h1 r]
          have h2' : (∏ q, if P₂ q then (1 : ℝ) else 0) = 1 :=
            Finset.prod_eq_one fun q _ ↦ by simp [h2 q]
          rw [h1', h2']
          simp only [hR, and_self, ↓reduceIte, mul_one]
          symm; simp only [ite_eq_left_iff]
          intro h; exact absurd ⟨hR, h1, h2⟩ h
        · push Not at h2; obtain ⟨q, hq⟩ := h2
          have hz : (∏ q, if P₂ q then (1 : ℝ) else 0) = 0 :=
            Finset.prod_eq_zero (Finset.mem_univ q) (by simp [hq])
          rw [hz, mul_zero]; symm; simp only [ite_eq_right_iff]
          intro h; exact absurd (h.2.2 q) hq
      · push Not at h1; obtain ⟨r, hr⟩ := h1
        have hz : (∏ r, if P₁ r then (1 : ℝ) else 0) = 0 :=
          Finset.prod_eq_zero (Finset.mem_univ r) (by simp [hr])
        rw [hz, mul_zero, zero_mul]; symm; simp only [ite_eq_right_iff]
        intro h; exact absurd (h.2.1 r) hr
    · simp only [hR, ↓reduceIte, zero_mul]; symm; simp only [ite_eq_right_iff]
      intro h; exact absurd h.1 hR
  have hnot_mem_z : ∀ c : HyperellipticAffinePoint gK d₀, c.w = 0 →
      c ∉ cnRSet H.ϕ₁ H.ϕ₂ hp₁ hp₂ hd₀ Λ R n := fun c hcw hc ↦ by
    obtain ⟨w, hw0, hweq⟩ := mem_goodTSet_iff.mp
      (Finset.mem_filter.mp ((mem_cnRSet_iff H.ϕ₁ H.ϕ₂ hp₁ hp₂ hd₀ Λ R n).mp hc).1).1
    have heq0 : gK.eval c.t = 0 := by simpa [hcw] using c.eq.symm
    rw [← hweq] at heq0
    rcases mul_eq_zero.mp heq0 with h0 | hwsq0
    · exact hd₀ h0
    · exact hw0 (mul_self_eq_zero.mp (sq w ▸ hwsq0))
  have hsplit : ∑ c : HyperellipticAffinePoint gK d₀, prop53FInd H hp₀ hd₀ Λ R n c =
      (∑ c ∈ Z_fin, prop53FInd H hp₀ hd₀ Λ R n c) +
        (∑ c ∈ Finset.univ \ Z_fin, prop53FInd H hp₀ hd₀ Λ R n c) := by
    rw [← Finset.sum_sdiff (Finset.subset_univ Z_fin), add_comm]
  have hsub : cnRSet H.ϕ₁ H.ϕ₂ hp₁ hp₂ hd₀ Λ R n ⊆ Finset.univ \ Z_fin := fun c hc ↦
    Finset.mem_sdiff.mpr ⟨Finset.mem_univ c, fun hcZ ↦ hnot_mem_z c (Finset.mem_filter.mp hcZ).2 hc⟩
  have hnz_sum : ∑ c ∈ Finset.univ \ Z_fin, prop53FInd H hp₀ hd₀ Λ R n c =
      ((cnRSet H.ϕ₁ H.ϕ₂ hp₁ hp₂ hd₀ Λ R n).card : ℝ) := by
    rw [Finset.sum_congr rfl fun c hc ↦ hF_nz c fun h0 ↦
        (Finset.mem_sdiff.mp hc).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ c, h0⟩),
      ← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr hsub,
      Finset.sum_const, nsmul_eq_mul, mul_one]
  have hz_nonneg : 0 ≤ ∑ c ∈ Z_fin, prop53FInd H hp₀ hd₀ Λ R n c :=
    Finset.sum_nonneg fun c _ ↦ by rcases hF_val c with h0 | h1 <;> linarith
  have hz_le : ∑ c ∈ Z_fin, prop53FInd H hp₀ hd₀ Λ R n c ≤ (Z_fin.card : ℝ) := by
    simpa using Finset.sum_le_sum (s := Z_fin) fun c _ ↦
      show prop53FInd H hp₀ hd₀ Λ R n c ≤ 1 by rcases hF_val c with h0 | h1 <;> linarith
  exact ⟨by linarith, by linarith⟩

private lemma prop53_M₀_sub_p_and_err [Finite (H.E.twistCurve d₀).toAffine.Point] (Λ : Finset ℕ)
    (R : lambdaPartQuot (H.E.twistCurve d₀).toAffine.Point Λ ×
        lambdaPartQuot (H.E.twistCurve d₀).toAffine.Point Λ)
    (n : ℕ) :
    let hp₁ := H.good₁ p hp₀ Fact.out
    let hp₂ := H.good₂ p hp₀ Fact.out
    let G := (H.E.twistCurve d₀).toAffine.Point
    let gK := H.C.g.map (Int.castRingHom (ZMod p))
    haveI : Finite (HyperellipticAffinePoint gK d₀) :=
      Finite.of_equiv _ (HyperellipticAffinePoint.equivProd gK d₀).symm
    let _ : Fintype (HyperellipticAffinePoint gK d₀) := Fintype.ofFinite _
    let Z_fin : Finset (HyperellipticAffinePoint gK d₀) := Finset.univ.filter fun c ↦ c.w = 0
    let M₀ := Nat.card (HyperellipticAffinePoint gK d₀)
    0 ≤ (∑ c : HyperellipticAffinePoint gK d₀, prop53FInd H hp₀ hd₀ Λ R n c) -
        ((cnRSet H.ϕ₁ H.ϕ₂ hp₁ hp₂ hd₀ Λ R n).card : ℝ) ∧
      (∑ c : HyperellipticAffinePoint gK d₀, prop53FInd H hp₀ hd₀ Λ R n c) -
        ((cnRSet H.ϕ₁ H.ϕ₂ hp₁ hp₂ hd₀ Λ R n).card : ℝ) ≤ (Z_fin.card : ℝ) →
    |(∑ c : HyperellipticAffinePoint gK d₀, prop53FInd H hp₀ hd₀ Λ R n c) -
        (M₀ : ℝ) / (p : ℝ) * (2 * mainTermT p (primeSetP1 G) (primeSetP2 G) n /
          (Nat.card (lambdaPartQuot G Λ) : ℝ) ^ 2)| ≤
        2 * (H.C.genus : ℝ) * errorTermB p (primeSetP1 G) (primeSetP2 G) n →
    |((cnRSet H.ϕ₁ H.ϕ₂ hp₁ hp₂ hd₀ Λ R n).card : ℝ) -
        2 * mainTermT p (primeSetP1 G) (primeSetP2 G) n /
          (Nat.card (lambdaPartQuot G Λ) : ℝ) ^ 2| ≤
      (10 * (H.C.genus : ℝ) + 7) * errorTermB p (primeSetP1 G) (primeSetP2 G) n := by
  intro hp₁ hp₂ G gK _ Z_fin M₀ hsum_diff hdisc_sum
  have : (H.E.toWeierstrassCurve (ZMod p)).IsElliptic := H.E.isElliptic_zmod hp₁.elliptic_good
  have : (H.E.twistCurve d₀).IsElliptic := isElliptic_twist_of_isElliptic H.E hd₀
  let P₁ := primeSetP1 G
  let P₂ := primeSetP2 G
  have h1_le_sqrt : (1 : ℝ) ≤ Real.sqrt p := by
    simpa [Real.sqrt_one] using Real.sqrt_le_sqrt (by exact_mod_cast (Fact.out : p.Prime).one_le : (1 : ℝ) ≤ p)
  obtain ⟨hZ_le, hM₀_eq⟩ := card_hyperellipticAffinePoint_bounds' hp₁.curve_good hd₀
  have hZ_card_eq : Z_fin.card = Nat.card { pt : HyperellipticAffinePoint gK d₀ // pt.w = 0 } := by
    dsimp only [Z_fin]; rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  have hZR : (Z_fin.card : ℝ) ≤ 2 * (H.C.genus : ℝ) + 2 := by
    rw [hZ_card_eq]; exact_mod_cast hZ_le
  have hg0 : (0 : ℝ) ≤ (H.C.genus : ℝ) := Nat.cast_nonneg _
  have hM₀_sub_p : |(M₀ : ℝ) - (p : ℝ)| ≤ (6 * (H.C.genus : ℝ) + 5) * Real.sqrt p := by
    have h37 := lemma_3_7_explicit hp₁.curve_good hd₀
    have hM₀R : (M₀ : ℝ) = 2 * ((goodTSet gK d₀).card : ℝ) + (Z_fin.card : ℝ) := by
      dsimp only [M₀, gK]; rw [hZ_card_eq]; exact_mod_cast hM₀_eq
    have hZ0 : (0 : ℝ) ≤ (Z_fin.card : ℝ) := Nat.cast_nonneg _
    rw [abs_sub_le_iff] at h37 ⊢; exact ⟨by nlinarith, by nlinarith⟩
  have hmain_ratio : 0 ≤ (2 * mainTermT p P₁ P₂ n / (Nat.card (lambdaPartQuot G Λ) : ℝ) ^ 2) / (p : ℝ) ∧
      (2 * mainTermT p P₁ P₂ n / (Nat.card (lambdaPartQuot G Λ) : ℝ) ^ 2) / (p : ℝ) ≤ 1 := by
    have hT0 := mainTermT_nonneg p (fun r hr ↦ (mem_primeSetP1_iff.mp (hr : r ∈ primeSetP1 G)).1.one_le)
      (fun q hq ↦ (mem_primeSetP2_iff.mp (hq : q ∈ primeSetP2 G)).1.one_le) n
    have hTp := mainTermT_le_half_p p (fun r hr ↦ (mem_primeSetP1_iff.mp (hr : r ∈ primeSetP1 G)).1.one_le)
      (fun q hq ↦ (mem_primeSetP2_iff.mp (hq : q ∈ primeSetP2 G)).1.one_le) n
    have hGΛ_pos : (1 : ℝ) ≤ (Nat.card (lambdaPartQuot G Λ) : ℝ) ^ 2 := by
      have hpos : 1 ≤ Nat.card (lambdaPartQuot G Λ) := by
        rw [natCard_lambdaPartQuot]; exact lambdaPartNat_pos G Λ
      have h1 : (1 : ℝ) ≤ Nat.card (lambdaPartQuot G Λ) := by exact_mod_cast hpos
      nlinarith
    have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).pos
    refine ⟨by positivity, ?_⟩
    rw [div_le_one hp_pos, div_le_iff₀ (by positivity)]; nlinarith
  have hB : Real.sqrt p ≤ errorTermB p P₁ P₂ n := sqrt_le_errorTermB p P₁ P₂ n
  have herr_M₀ : |(M₀ : ℝ) / (p : ℝ) * (2 * mainTermT p P₁ P₂ n / (Nat.card (lambdaPartQuot G Λ) : ℝ) ^ 2) -
      2 * mainTermT p P₁ P₂ n / (Nat.card (lambdaPartQuot G Λ) : ℝ) ^ 2| ≤
      (6 * (H.C.genus : ℝ) + 5) * errorTermB p P₁ P₂ n := by
    have hp_ne : (p : ℝ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
    have hfac : (M₀ : ℝ) / (p : ℝ) * (2 * mainTermT p P₁ P₂ n / (Nat.card (lambdaPartQuot G Λ) : ℝ) ^ 2) -
        2 * mainTermT p P₁ P₂ n / (Nat.card (lambdaPartQuot G Λ) : ℝ) ^ 2 =
        ((M₀ : ℝ) - (p : ℝ)) * ((2 * mainTermT p P₁ P₂ n / (Nat.card (lambdaPartQuot G Λ) : ℝ) ^ 2) / (p : ℝ)) := by
      field_simp [hp_ne]
    rw [hfac, abs_mul, abs_of_nonneg hmain_ratio.1]
    exact ((mul_le_of_le_one_right (abs_nonneg _) hmain_ratio.2).trans hM₀_sub_p).trans
      (mul_le_mul_of_nonneg_left hB (by linarith))
  have herr_Z : |((cnRSet H.ϕ₁ H.ϕ₂ hp₁ hp₂ hd₀ Λ R n).card : ℝ) -
      ∑ c : HyperellipticAffinePoint gK d₀, prop53FInd H hp₀ hd₀ Λ R n c| ≤
      (2 * (H.C.genus : ℝ) + 2) * errorTermB p P₁ P₂ n := by
    have h1 : |((cnRSet H.ϕ₁ H.ϕ₂ hp₁ hp₂ hd₀ Λ R n).card : ℝ) -
        ∑ c : HyperellipticAffinePoint gK d₀, prop53FInd H hp₀ hd₀ Λ R n c| ≤ (Z_fin.card : ℝ) := by
      rw [abs_sub_comm, abs_of_nonneg hsum_diff.1]; exact hsum_diff.2
    have h1_le_B : (1 : ℝ) ≤ errorTermB p P₁ P₂ n := h1_le_sqrt.trans hB
    exact h1.trans (hZR.trans (by nlinarith))
  have htri : |((cnRSet H.ϕ₁ H.ϕ₂ hp₁ hp₂ hd₀ Λ R n).card : ℝ) -
      2 * mainTermT p P₁ P₂ n / (Nat.card (lambdaPartQuot G Λ) : ℝ) ^ 2| ≤
      |((cnRSet H.ϕ₁ H.ϕ₂ hp₁ hp₂ hd₀ Λ R n).card : ℝ) -
        ∑ c : HyperellipticAffinePoint gK d₀, prop53FInd H hp₀ hd₀ Λ R n c| +
      |(∑ c : HyperellipticAffinePoint gK d₀, prop53FInd H hp₀ hd₀ Λ R n c) -
        (M₀ : ℝ) / (p : ℝ) * (2 * mainTermT p P₁ P₂ n / (Nat.card (lambdaPartQuot G Λ) : ℝ) ^ 2)| +
      |(M₀ : ℝ) / (p : ℝ) * (2 * mainTermT p P₁ P₂ n / (Nat.card (lambdaPartQuot G Λ) : ℝ) ^ 2) -
        2 * mainTermT p P₁ P₂ n / (Nat.card (lambdaPartQuot G Λ) : ℝ) ^ 2| := by
    calc |((cnRSet H.ϕ₁ H.ϕ₂ hp₁ hp₂ hd₀ Λ R n).card : ℝ) -
          2 * mainTermT p P₁ P₂ n / (Nat.card (lambdaPartQuot G Λ) : ℝ) ^ 2|
        = |(((cnRSet H.ϕ₁ H.ϕ₂ hp₁ hp₂ hd₀ Λ R n).card : ℝ) -
            ∑ c : HyperellipticAffinePoint gK d₀, prop53FInd H hp₀ hd₀ Λ R n c) +
          ((∑ c : HyperellipticAffinePoint gK d₀, prop53FInd H hp₀ hd₀ Λ R n c) -
            (M₀ : ℝ) / (p : ℝ) * (2 * mainTermT p P₁ P₂ n / (Nat.card (lambdaPartQuot G Λ) : ℝ) ^ 2)) +
          ((M₀ : ℝ) / (p : ℝ) * (2 * mainTermT p P₁ P₂ n / (Nat.card (lambdaPartQuot G Λ) : ℝ) ^ 2) -
            2 * mainTermT p P₁ P₂ n / (Nat.card (lambdaPartQuot G Λ) : ℝ) ^ 2)| := by ring_nf
      _ ≤ _ := (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
  linarith [htri, herr_Z, hdisc_sum, herr_M₀]

private lemma prop_5_3_of_discrepancy
    (U : AddSubgroup (H.E.twistCurve d₀).toAffine.Point)
    (Λ : Finset ℕ)
    (R : lambdaPartQuot (H.E.twistCurve d₀).toAffine.Point Λ ×
        lambdaPartQuot (H.E.twistCurve d₀).toAffine.Point Λ)
    (n : ℕ) (hn_pos : 0 < n) (_hn_sq : Squarefree n)
    (hn_dvd : n ∣ Nat.card (H.E.twistCurve d₀).toAffine.Point)
    (hUn : Nat.Coprime n (Nat.card U))
    (hUΛ : ∀ ℓ ∈ Λ, ¬ (ℓ ∣ Nat.card U))
    (hnΛ : ∀ ℓ ∈ Λ, ¬ (ℓ ∣ n))
    (hdisc : ∀ (H_sub : AddSubgroup ((H.E.twistCurve d₀).toAffine.Point ×
        (H.E.twistCurve d₀).toAffine.Point)),
      U.prod U ≤ H_sub →
      ∀ (R_G : (H.E.twistCurve d₀).toAffine.Point × (H.E.twistCurve d₀).toAffine.Point),
        let gK := Polynomial.map (Int.castRingHom (ZMod p)) H.C.g
        let hp₁ := H.good₁ p hp₀ Fact.out
        let hp₂ := H.good₂ p hp₀ Fact.out
        |(Nat.card { pt : HyperellipticAffinePoint gK d₀ //
            (evalPointZMod H.ϕ₁ hp₁ hd₀ pt - R_G.1,
             evalPointZMod H.ϕ₂ hp₂ hd₀ pt - R_G.2) ∈ H_sub } : ℝ) -
          (Nat.card (HyperellipticAffinePoint gK d₀) : ℝ) / (H_sub.index : ℝ)| ≤
          (2 * (H.C.genus : ℝ) - 2) * Real.sqrt p + 2) :
    let hp₁ := H.good₁ p hp₀ Fact.out
    let hp₂ := H.good₂ p hp₀ Fact.out
    let G := (H.E.twistCurve d₀).toAffine.Point
    haveI : Finite G := finite_point_of_finite _
    |((cnRSet H.ϕ₁ H.ϕ₂ hp₁ hp₂ hd₀ Λ R n).card : ℝ) -
      2 * mainTermT p (primeSetP1 G) (primeSetP2 G) n /
        (Nat.card (lambdaPartQuot G Λ) : ℝ) ^ 2| ≤
      (10 * (H.C.genus : ℝ) + 7) * errorTermB p (primeSetP1 G) (primeSetP2 G) n := by
  intro hp₁ hp₂ G
  have : Finite G := finite_point_of_finite _
  have hp3 : 3 ≤ p := by have := H.P₀_gt_two; omega
  have : (H.E.toWeierstrassCurve (ZMod p)).IsElliptic := H.E.isElliptic_zmod hp₁.elliptic_good
  have : (H.E.twistCurve d₀).IsElliptic := isElliptic_twist_of_isElliptic H.E hd₀
  let gK := H.C.g.map (Int.castRingHom (ZMod p))
  have : Finite (HyperellipticAffinePoint gK d₀) :=
    Finite.of_equiv _ (HyperellipticAffinePoint.equivProd gK d₀).symm
  let _ : Fintype (HyperellipticAffinePoint gK d₀) := Fintype.ofFinite _
  obtain ⟨_, hdisj_P, hunion_P⟩ := remark_3_6_partition H.E hp3 hp₁.elliptic_good hd₀
  have hψ_surj : Function.Surjective
      (AddMonoidHom.pi fun i : Prop53Idx G n ↦ ellMulQuotMk G (prop53ModI (G := G) Λ n i)) :=
    ellMulQuotMk_multi_surjective _ (prop53ModI_pos Λ n)
      (fun _ _ h ↦ prop53ModI_coprime Λ n hdisj_P hnΛ h)
  obtain ⟨R_G1, hRG1⟩ := hψ_surj (fun i ↦ match i with
    | Sum.inl () => R.1 | Sum.inr (Sum.inl _) => 0 | Sum.inr (Sum.inr _) => 0)
  obtain ⟨R_G2, hRG2⟩ := hψ_surj (fun i ↦ match i with
    | Sum.inl () => R.2 | Sum.inr (Sum.inl _) => 0 | Sum.inr (Sum.inr _) => 0)
  have h1Λ : prLambda G Λ R_G1 = R.1 := congrFun hRG1 (Sum.inl ())
  have h2Λ : prLambda G Λ R_G2 = R.2 := congrFun hRG2 (Sum.inl ())
  have h1r : ∀ r : ↥((primeSetP1 G).filter (· ∣ n)), ellMulQuotMk G r.1 R_G1 = 0 :=
    fun r ↦ congrFun hRG1 (Sum.inr (Sum.inl r))
  have h2r : ∀ r : ↥((primeSetP1 G).filter (· ∣ n)), ellMulQuotMk G r.1 R_G2 = 0 :=
    fun r ↦ congrFun hRG2 (Sum.inr (Sum.inl r))
  have h1q : ∀ q : ↥((primeSetP2 G).filter (· ∣ n)), ellMulQuotMk G q.1 R_G1 = 0 :=
    fun q ↦ congrFun hRG1 (Sum.inr (Sum.inr q))
  have h2q : ∀ q : ↥((primeSetP2 G).filter (· ∣ n)), ellMulQuotMk G q.1 R_G2 = 0 :=
    fun q ↦ congrFun hRG2 (Sum.inr (Sum.inr q))
  have hsum_F_eq : ∑ c : HyperellipticAffinePoint gK d₀, prop53FInd H hp₀ hd₀ Λ R n c =
      ∑ σ : Prop53Choice G n, prop53Wt n σ * (Nat.card { pt : HyperellipticAffinePoint gK d₀ //
        (evalPointZMod H.ϕ₁ hp₁ hd₀ pt - R_G1,
         evalPointZMod H.ϕ₂ hp₂ hd₀ pt - R_G2) ∈ prop53K Λ n σ } : ℝ) := by
    have hF_exp : ∀ c, prop53FInd H hp₀ hd₀ Λ R n c = ∑ σ : Prop53Choice G n, prop53Wt n σ *
        (if (evalPointZMod H.ϕ₁ hp₁ hd₀ c - R_G1, evalPointZMod H.ϕ₂ hp₂ hd₀ c - R_G2) ∈
            prop53K Λ n σ then (1 : ℝ) else 0) :=
      fun c ↦ prop53_F_ind_expand H hp₀ hd₀ Λ R n R_G1 R_G2 h1Λ h2Λ h1r h2r h1q h2q c
    simp_rw [hF_exp]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    rw [← Finset.mul_sum]; congr 1
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype, Finset.card_eq_sum_ones, Nat.cast_sum,
      Finset.sum_filter]
    exact Finset.sum_congr rfl fun c _ ↦ by split_ifs <;> simp
  let M₀ := Nat.card (HyperellipticAffinePoint gK d₀)
  have h1_le_sqrt : (1 : ℝ) ≤ Real.sqrt p := by
    simpa [Real.sqrt_one] using Real.sqrt_le_sqrt (by exact_mod_cast (Fact.out : p.Prime).one_le : (1 : ℝ) ≤ p)
  have hdisc_sum : |(∑ c : HyperellipticAffinePoint gK d₀, prop53FInd H hp₀ hd₀ Λ R n c) -
      (M₀ : ℝ) / (p : ℝ) * (2 * mainTermT p (primeSetP1 G) (primeSetP2 G) n /
        (Nat.card (lambdaPartQuot G Λ) : ℝ) ^ 2)| ≤
      2 * (H.C.genus : ℝ) * errorTermB p (primeSetP1 G) (primeSetP2 G) n := by
    rw [hsum_F_eq, ← prop53_sum_main_eq p Λ n hdisj_P hnΛ M₀, ← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have hterm_le : ∀ σ : Prop53Choice G n,
        |prop53Wt n σ * (Nat.card { pt : HyperellipticAffinePoint gK d₀ //
          (evalPointZMod H.ϕ₁ hp₁ hd₀ pt - R_G1,
           evalPointZMod H.ϕ₂ hp₂ hd₀ pt - R_G2) ∈ prop53K Λ n σ } : ℝ) -
          prop53Wt n σ * ((M₀ : ℝ) / ((prop53K Λ n σ).index : ℝ))| ≤
          |prop53Wt n σ| * (2 * (H.C.genus : ℝ) * Real.sqrt p) := fun σ ↦ by
      rw [← mul_sub, abs_mul]
      have hd := hdisc (prop53K Λ n σ) (prop53_U_le_K Λ n U hUn hUΛ σ) (R_G1, R_G2)
      exact mul_le_mul_of_nonneg_left (by dsimp only [M₀]; linarith) (abs_nonneg _)
    have hsqrt_ne : Real.sqrt p ≠ 0 := (lt_of_lt_of_le zero_lt_one h1_le_sqrt).ne'
    have hmul_eq : (errorTermB p (primeSetP1 G) (primeSetP2 G) n / Real.sqrt p) *
        (2 * (H.C.genus : ℝ) * Real.sqrt p) =
        2 * (H.C.genus : ℝ) * errorTermB p (primeSetP1 G) (primeSetP2 G) n := by
      field_simp [hsqrt_ne]
    exact ((Finset.sum_le_sum fun σ _ ↦ hterm_le σ).trans_eq
      (by rw [← Finset.sum_mul, prop53_sum_abs_wt p n])).trans_eq hmul_eq
  exact prop53_M₀_sub_p_and_err H hp₀ hd₀ Λ R n
    (prop53_F_ind_val_and_sum_diff H hp₀ hd₀ Λ R n hn_pos hn_dvd hunion_P) hdisc_sum

end Prop53Discrepancy

end Prop53Helpers

/-- **Proposition 5.3 (explicit constant)**: `#C_n^R = 2 T(n) / (#G_Λ)² + O(B(n))` with explicit
constant `10 g_C + 7` depending only on `H.C.genus`. -/
theorem prop_5_3_explicit
    (H : HypothesesH0ToH2) {p : ℕ} [Fact p.Prime] (hp₀ : H.P₀ ≤ p)
    {d₀ : ZMod p} (hd₀ : d₀ ≠ 0)
    (U : AddSubgroup (H.E.twistCurve d₀).toAffine.Point)
    (Λ : Finset ℕ)
    (R : lambdaPartQuot (H.E.twistCurve d₀).toAffine.Point Λ ×
        lambdaPartQuot (H.E.twistCurve d₀).toAffine.Point Λ)
    (n : ℕ) (hn_pos : 0 < n) (hn_sq : Squarefree n)
    (hn_dvd : n ∣ Nat.card (H.E.twistCurve d₀).toAffine.Point)
    (hUn : Nat.Coprime n (Nat.card U))
    (hUΛ : ∀ ℓ ∈ Λ, ¬ (ℓ ∣ Nat.card U))
    (hnΛ : ∀ ℓ ∈ Λ, ¬ (ℓ ∣ n))
    (hcop : Nat.Coprime (Nat.card ((H.E.twistCurve d₀).toAffine.Point ⧸ U)) (p * H.c_ker)) :
    let hp₁ := H.good₁ p hp₀ Fact.out
    let hp₂ := H.good₂ p hp₀ Fact.out
    let G := (H.E.twistCurve d₀).toAffine.Point
    haveI : Finite G := finite_point_of_finite _
    |((cnRSet H.ϕ₁ H.ϕ₂ hp₁ hp₂ hd₀ Λ R n).card : ℝ) -
      2 * mainTermT p (primeSetP1 G) (primeSetP2 G) n /
        (Nat.card (lambdaPartQuot G Λ) : ℝ) ^ 2| ≤
      (10 * (H.C.genus : ℝ) + 7) * errorTermB p (primeSetP1 G) (primeSetP2 G) n := by
  have hp₁ := H.good₁ p hp₀ Fact.out
  have : Fact (Irreducible (twistCurvePoly (ZMod p) (H.C.g.map (Int.castRingHom (ZMod p))) d₀)) :=
    twistCurvePoly_fact_irred_zmod hp₁.curve_good hd₀
  exact prop_5_3_of_discrepancy H hp₀ hd₀ U Λ R n hn_pos hn_sq hn_dvd hUn hUΛ hnΛ
    (fun H_sub hU_le R_G ↦ prop_4_3_affine H hp₀ hd₀ U H_sub hU_le R_G hcop)

/-- **Proposition 5.3**: `#C_n^R = 2 T(n) / (#G_Λ)² + O(B(n))`, with implied constant depending
only on `H.C.genus`. -/
theorem prop_5_3 (H : HypothesesH0ToH2) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ {p : ℕ} [Fact p.Prime] (hp₀ : H.P₀ ≤ p) {d₀ : ZMod p} (hd₀ : d₀ ≠ 0)
        (U : AddSubgroup (H.E.twistCurve d₀).toAffine.Point)
        (Λ : Finset ℕ)
        (R : lambdaPartQuot (H.E.twistCurve d₀).toAffine.Point Λ ×
            lambdaPartQuot (H.E.twistCurve d₀).toAffine.Point Λ)
        (n : ℕ), 0 < n → Squarefree n →
        n ∣ Nat.card (H.E.twistCurve d₀).toAffine.Point →
        Nat.Coprime n (Nat.card U) →
        (∀ ℓ ∈ Λ, ¬ (ℓ ∣ Nat.card U)) →
        (∀ ℓ ∈ Λ, ¬ (ℓ ∣ n)) →
        Nat.Coprime (Nat.card ((H.E.twistCurve d₀).toAffine.Point ⧸ U)) (p * H.c_ker) →
        let hp₁ := H.good₁ p hp₀ Fact.out
        let hp₂ := H.good₂ p hp₀ Fact.out
        let G := (H.E.twistCurve d₀).toAffine.Point
        haveI : Finite G := finite_point_of_finite _
        |((cnRSet H.ϕ₁ H.ϕ₂ hp₁ hp₂ hd₀ Λ R n).card : ℝ) -
          2 * mainTermT p (primeSetP1 G) (primeSetP2 G) n /
            (Nat.card (lambdaPartQuot G Λ) : ℝ) ^ 2| ≤
          C * errorTermB p (primeSetP1 G) (primeSetP2 G) n :=
  ⟨10 * (H.C.genus : ℝ) + 7, by positivity, by
    intro p _ hp₀ d₀ hd₀ U Λ R n hn_pos hn_sq hn_dvd hUn hUΛ hnΛ hcop
    exact prop_5_3_explicit H hp₀ hd₀ U Λ R n hn_pos hn_sq hn_dvd hUn hUΛ hnΛ hcop⟩

private lemma prop_5_3_empty_of_cnRSet_bound
    (H : HypothesesH0ToH2) {p : ℕ} [Fact p.Prime] (hp₀ : H.P₀ ≤ p)
    {d₀ : ZMod p} (hd₀ : d₀ ≠ 0) (n : ℕ) {C : ℝ} (hC : 0 ≤ C)
    (h53 :
      let hp₁ := H.good₁ p hp₀ Fact.out
      let hp₂ := H.good₂ p hp₀ Fact.out
      let G := (H.E.twistCurve d₀).toAffine.Point
      haveI : Finite G := finite_point_of_finite _
      |((cnRSet H.ϕ₁ H.ϕ₂ hp₁ hp₂ hd₀ ∅ 0 n).card : ℝ) -
        2 * mainTermT p (primeSetP1 G) (primeSetP2 G) n /
          (Nat.card (lambdaPartQuot G ∅) : ℝ) ^ 2| ≤
        C * errorTermB p (primeSetP1 G) (primeSetP2 G) n) :
    let hp₁ := H.good₁ p hp₀ Fact.out
    let hp₂ := H.good₂ p hp₀ Fact.out
    let G := (H.E.twistCurve d₀).toAffine.Point
    haveI : Finite G := finite_point_of_finite _
    |((spanSquarefreeSet H.ϕ₁ H.ϕ₂ hp₁ hp₂ hd₀ n).card : ℝ) -
      mainTermT p (primeSetP1 G) (primeSetP2 G) n| ≤
      C * errorTermB p (primeSetP1 G) (primeSetP2 G) n := by
  intro hp₁ hp₂ G
  have : Finite G := finite_point_of_finite _
  dsimp only at h53
  rw [cnRSet_empty_card, natCard_lambdaPartQuot_empty] at h53
  push_cast at h53
  rw [one_pow, div_one, ← mul_sub, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)] at h53
  nlinarith [errorTermB_nonneg p (primeSetP1 G) (primeSetP2 G) n]

/-- **Proposition 5.3 (`Λ = ∅` specialization, explicit constant)**:
`#A_n = T(n) + O(B(n))`. -/
theorem prop_5_3_empty_explicit
    (H : HypothesesH0ToH2) {p : ℕ} [Fact p.Prime] (hp₀ : H.P₀ ≤ p)
    {d₀ : ZMod p} (hd₀ : d₀ ≠ 0)
    (U : AddSubgroup (H.E.twistCurve d₀).toAffine.Point)
    (n : ℕ) (hn_pos : 0 < n) (hn_sq : Squarefree n)
    (hn_dvd : n ∣ Nat.card (H.E.twistCurve d₀).toAffine.Point)
    (hUn : Nat.Coprime n (Nat.card U))
    (hcop : Nat.Coprime (Nat.card ((H.E.twistCurve d₀).toAffine.Point ⧸ U)) (p * H.c_ker)) :
    let hp₁ := H.good₁ p hp₀ Fact.out
    let hp₂ := H.good₂ p hp₀ Fact.out
    let G := (H.E.twistCurve d₀).toAffine.Point
    haveI : Finite G := finite_point_of_finite _
    |((spanSquarefreeSet H.ϕ₁ H.ϕ₂ hp₁ hp₂ hd₀ n).card : ℝ) -
      mainTermT p (primeSetP1 G) (primeSetP2 G) n| ≤
      (10 * (H.C.genus : ℝ) + 7) * errorTermB p (primeSetP1 G) (primeSetP2 G) n :=
  prop_5_3_empty_of_cnRSet_bound H hp₀ hd₀ n (by positivity)
    (prop_5_3_explicit H hp₀ hd₀ U ∅ 0 n hn_pos hn_sq hn_dvd hUn (by simp) (by simp) hcop)

/-- **Proposition 5.3 (`Λ = ∅` specialization)**: `#A_n = T(n) + O(B(n))` with implied constant
depending only on `H.C.genus`. -/
theorem prop_5_3_empty (H : HypothesesH0ToH2) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ {p : ℕ} [Fact p.Prime] (hp₀ : H.P₀ ≤ p) {d₀ : ZMod p} (hd₀ : d₀ ≠ 0)
        (U : AddSubgroup (H.E.twistCurve d₀).toAffine.Point)
        (n : ℕ), 0 < n → Squarefree n →
        n ∣ Nat.card (H.E.twistCurve d₀).toAffine.Point →
        Nat.Coprime n (Nat.card U) →
        Nat.Coprime (Nat.card ((H.E.twistCurve d₀).toAffine.Point ⧸ U)) (p * H.c_ker) →
        let hp₁ := H.good₁ p hp₀ Fact.out
        let hp₂ := H.good₂ p hp₀ Fact.out
        let G := (H.E.twistCurve d₀).toAffine.Point
        haveI : Finite G := finite_point_of_finite _
        |((spanSquarefreeSet H.ϕ₁ H.ϕ₂ hp₁ hp₂ hd₀ n).card : ℝ) -
          mainTermT p (primeSetP1 G) (primeSetP2 G) n| ≤
          C * errorTermB p (primeSetP1 G) (primeSetP2 G) n :=
  ⟨10 * (H.C.genus : ℝ) + 7, by positivity, by
    intro p _ hp₀ d₀ hd₀ U n hn_pos hn_sq hn_dvd hUn hcop
    exact prop_5_3_empty_explicit H hp₀ hd₀ U n hn_pos hn_sq hn_dvd hUn hcop⟩

/-- **Proposition 5.3 (under `(H3)`)**: takes `U = ⊥` and `Nat.Coprime (Nat.card G) p`. -/
theorem prop_5_3_h3 (H : HypothesesH0ToH2) (h3 : HypothesisH3 H) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ {p : ℕ} [Fact p.Prime] (hp₀ : H.P₀ ≤ p) {d₀ : ZMod p} (hd₀ : d₀ ≠ 0)
        (Λ : Finset ℕ)
        (R : lambdaPartQuot (H.E.twistCurve d₀).toAffine.Point Λ ×
            lambdaPartQuot (H.E.twistCurve d₀).toAffine.Point Λ)
        (n : ℕ), 0 < n → Squarefree n →
        n ∣ Nat.card (H.E.twistCurve d₀).toAffine.Point →
        (∀ ℓ ∈ Λ, ¬ (ℓ ∣ n)) →
        Nat.Coprime (Nat.card (H.E.twistCurve d₀).toAffine.Point) p →
        let hp₁ := H.good₁ p hp₀ Fact.out
        let hp₂ := H.good₂ p hp₀ Fact.out
        let G := (H.E.twistCurve d₀).toAffine.Point
        haveI : Finite G := finite_point_of_finite _
        |((cnRSet H.ϕ₁ H.ϕ₂ hp₁ hp₂ hd₀ Λ R n).card : ℝ) -
          2 * mainTermT p (primeSetP1 G) (primeSetP2 G) n /
            (Nat.card (lambdaPartQuot G Λ) : ℝ) ^ 2| ≤
          C * errorTermB p (primeSetP1 G) (primeSetP2 G) n := by
  refine ⟨10 * (H.C.genus : ℝ) + 7, by positivity, ?_⟩
  intro p _ hp₀ d₀ hd₀ Λ R n hn_pos hn_sq hn_dvd hnΛ hcopG hp₁ hp₂ G
  have : Finite G := finite_point_of_finite _
  have : Fact (Irreducible (twistCurvePoly (ZMod p) (H.C.g.map (Int.castRingHom (ZMod p))) d₀)) :=
    twistCurvePoly_fact_irred_zmod hp₁.curve_good hd₀
  have hUn : Nat.Coprime n (Nat.card (⊥ : AddSubgroup G)) := by simp
  have hUΛ : ∀ ℓ ∈ Λ, ¬ (ℓ ∣ Nat.card (⊥ : AddSubgroup G)) := fun ℓ hℓ hℓ1 ↦ by
    simp only [Nat.card_eq_fintype_card, Fintype.card_unique, Nat.dvd_one] at hℓ1
    exact hnΛ ℓ hℓ (hℓ1 ▸ one_dvd n)
  have hcop_bot : Nat.Coprime (Nat.card (G ⧸ (⊥ : AddSubgroup G))) p := by
    rwa [← AddSubgroup.index_eq_card, AddSubgroup.index_bot]
  exact prop_5_3_of_discrepancy H hp₀ hd₀ ⊥ Λ R n hn_pos hn_sq hn_dvd hUn hUΛ hnΛ
    (fun H_sub hU_le R_G ↦ prop_4_3_affine_h3 H h3 hp₀ hd₀ ⊥ H_sub hU_le R_G hcop_bot)

/-- **Proposition 5.3 (`Λ = ∅` under `(H3)`)**: takes `U = ⊥` and `Nat.Coprime (Nat.card G) p`. -/
theorem prop_5_3_empty_h3 (H : HypothesesH0ToH2) (h3 : HypothesisH3 H) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ {p : ℕ} [Fact p.Prime] (hp₀ : H.P₀ ≤ p) {d₀ : ZMod p} (hd₀ : d₀ ≠ 0)
        (n : ℕ), 0 < n → Squarefree n →
        n ∣ Nat.card (H.E.twistCurve d₀).toAffine.Point →
        Nat.Coprime (Nat.card (H.E.twistCurve d₀).toAffine.Point) p →
        let hp₁ := H.good₁ p hp₀ Fact.out
        let hp₂ := H.good₂ p hp₀ Fact.out
        let G := (H.E.twistCurve d₀).toAffine.Point
        haveI : Finite G := finite_point_of_finite _
        |((spanSquarefreeSet H.ϕ₁ H.ϕ₂ hp₁ hp₂ hd₀ n).card : ℝ) -
          mainTermT p (primeSetP1 G) (primeSetP2 G) n| ≤
          C * errorTermB p (primeSetP1 G) (primeSetP2 G) n := by
  obtain ⟨C, hC, h53⟩ := prop_5_3_h3 H h3
  refine ⟨C, hC, ?_⟩
  intro p _ hp₀ d₀ hd₀ n hn_pos hn_sq hn_dvd hcopG
  exact prop_5_3_empty_of_cnRSet_bound H hp₀ hd₀ n hC
    (h53 hp₀ hd₀ ∅ 0 n hn_pos hn_sq hn_dvd (by simp) hcopG)

end Prop53Section

/-! ## Section 5.4: Sieving Away Primes in `P₂` (Lemma 5.4) -/

section Lemma54Section

private lemma spanSquarefreeSet_mul_prime_eq_inter {E : EllipticModelℤ} {Crv : HyperellipticCurveData}
    (ϕ₁ ϕ₂ : OddMorphismData E Crv.g) {p : ℕ} [Fact p.Prime]
    (hp₁ : ϕ₁.HasGoodReductionAt p) (hp₂ : ϕ₂.HasGoodReductionAt p)
    {d₀ : ZMod p} (hd₀ : d₀ ≠ 0) {n q : ℕ} (hn_pos : 0 < n) (hq : q.Prime) :
    spanSquarefreeSet ϕ₁ ϕ₂ hp₁ hp₂ hd₀ (n * q) =
      spanSquarefreeSet ϕ₁ ϕ₂ hp₁ hp₂ hd₀ n ∩ spanPrimeSet ϕ₁ ϕ₂ hp₁ hp₂ hd₀ q := by
  ext t
  simp only [spanSquarefreeSet, Finset.mem_inter, Finset.mem_filter,
    Nat.primeFactors_mul hn_pos.ne' hq.ne_zero, hq.primeFactors, Finset.mem_union,
    Finset.mem_singleton]
  exact ⟨fun ⟨htA, hall⟩ ↦ ⟨⟨htA, fun ℓ hℓ ↦ hall ℓ (Or.inl hℓ)⟩, hall q (Or.inr rfl)⟩,
    fun ⟨⟨htA, hn⟩, hq_mem⟩ ↦ ⟨htA, by rintro ℓ (hℓ | rfl); exacts [hn ℓ hℓ, hq_mem]⟩⟩

private lemma lemma_5_4_of_empty_bound
    (H : HypothesesH0ToH2) {C₀ : ℝ} (hC₀ : 0 ≤ C₀)
    {p : ℕ} [Fact p.Prime] (hp₀ : H.P₀ ≤ p) {d₀ : ZMod p} (hd₀ : d₀ ≠ 0)
    (n k : ℕ) (hn_pos : 0 < n) (hn_sq : Squarefree n)
    (hn_dvd : n ∣ Nat.card (H.E.twistCurve d₀).toAffine.Point)
    (_hk_pos : 0 < k)
    (hk_P2 :
      let G := (H.E.twistCurve d₀).toAffine.Point
      haveI : Finite G := finite_point_of_finite _
      k.primeFactors ⊆ primeSetP2 G)
    (hnk : Nat.Coprime n k)
    (hbd : ∀ m : ℕ, 0 < m → Squarefree m →
      m ∣ Nat.card (H.E.twistCurve d₀).toAffine.Point →
      m ∣ n * k →
      let hp₁ := H.good₁ p hp₀ Fact.out
      let hp₂ := H.good₂ p hp₀ Fact.out
      let G := (H.E.twistCurve d₀).toAffine.Point
      haveI : Finite G := finite_point_of_finite _
      |((spanSquarefreeSet H.ϕ₁ H.ϕ₂ hp₁ hp₂ hd₀ m).card : ℝ) -
        mainTermT p (primeSetP1 G) (primeSetP2 G) m| ≤
        C₀ * errorTermB p (primeSetP1 G) (primeSetP2 G) m) :
    let hp₁ := H.good₁ p hp₀ Fact.out
    let hp₂ := H.good₂ p hp₀ Fact.out
    let G := (H.E.twistCurve d₀).toAffine.Point
    haveI : Finite G := finite_point_of_finite _
    ((spanSquarefreeSet H.ϕ₁ H.ϕ₂ hp₁ hp₂ hd₀ n \
        spanSquarefreeSet H.ϕ₁ H.ϕ₂ hp₁ hp₂ hd₀ k).card : ℝ) ≤
      max 2 (4 * C₀) *
        (mainTermT p (primeSetP1 G) (primeSetP2 G) n *
            (∑ q ∈ k.primeFactors, (q : ℝ)⁻¹) +
          errorTermB p (primeSetP1 G) (primeSetP2 G) n *
            (∑ q ∈ k.primeFactors, (q : ℝ))) := by
  intro hp₁ hp₂ G
  have : Finite G := finite_point_of_finite _
  have hp3 : 3 ≤ p := by have := H.P₀_gt_two; omega
  have : (H.E.toWeierstrassCurve (ZMod p)).IsElliptic := H.E.isElliptic_zmod hp₁.elliptic_good
  have : (H.E.twistCurve d₀).IsElliptic := isElliptic_twist_of_isElliptic H.E hd₀
  obtain ⟨_, hdisj_P, _⟩ := remark_3_6_partition H.E hp3 hp₁.elliptic_good hd₀
  let P₁ := primeSetP1 G
  let P₂ := primeSetP2 G
  have hP₁_prime : ∀ r ∈ P₁, r.Prime := fun r hr ↦ (mem_primeSetP1_iff.mp hr).1
  have hP₂_prime : ∀ q ∈ P₂, q.Prime := fun q hq ↦ (mem_primeSetP2_iff.mp hq).1
  have hT_nonneg : 0 ≤ mainTermT p P₁ P₂ n :=
    mainTermT_nonneg p (fun r hr ↦ (hP₁_prime r hr).one_le) (fun q hq ↦ (hP₂_prime q hq).one_le) n
  have hB_nonneg : 0 ≤ errorTermB p P₁ P₂ n := errorTermB_nonneg p P₁ P₂ n
  have hsub_union :
      spanSquarefreeSet H.ϕ₁ H.ϕ₂ hp₁ hp₂ hd₀ n \ spanSquarefreeSet H.ϕ₁ H.ϕ₂ hp₁ hp₂ hd₀ k ⊆
        k.primeFactors.biUnion (fun q ↦
          spanSquarefreeSet H.ϕ₁ H.ϕ₂ hp₁ hp₂ hd₀ n \
            spanSquarefreeSet H.ϕ₁ H.ϕ₂ hp₁ hp₂ hd₀ (n * q)) := fun t ht ↦ by
    obtain ⟨htn, htk⟩ := Finset.mem_sdiff.mp ht
    have hex : ∃ q ∈ k.primeFactors, t ∉ spanPrimeSet H.ϕ₁ H.ϕ₂ hp₁ hp₂ hd₀ q := by
      by_contra hall; push Not at hall
      exact htk (Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp htn).1, hall⟩)
    obtain ⟨q, hqk, hnotq⟩ := hex
    refine Finset.mem_biUnion.mpr ⟨q, hqk, Finset.mem_sdiff.mpr ⟨htn, ?_⟩⟩
    rw [spanSquarefreeSet_mul_prime_eq_inter H.ϕ₁ H.ϕ₂ hp₁ hp₂ hd₀ hn_pos (Nat.prime_of_mem_primeFactors hqk)]
    exact fun hinter ↦ hnotq (Finset.mem_inter.mp hinter).2
  have hcard_sum :
      ((spanSquarefreeSet H.ϕ₁ H.ϕ₂ hp₁ hp₂ hd₀ n \
          spanSquarefreeSet H.ϕ₁ H.ϕ₂ hp₁ hp₂ hd₀ k).card : ℝ) ≤
        ∑ q ∈ k.primeFactors,
          ((spanSquarefreeSet H.ϕ₁ H.ϕ₂ hp₁ hp₂ hd₀ n \
              spanSquarefreeSet H.ϕ₁ H.ϕ₂ hp₁ hp₂ hd₀ (n * q)).card : ℝ) := by
    exact_mod_cast (Finset.card_le_card hsub_union).trans Finset.card_biUnion_le
  have hterm_le : ∀ q ∈ k.primeFactors,
      ((spanSquarefreeSet H.ϕ₁ H.ϕ₂ hp₁ hp₂ hd₀ n \
          spanSquarefreeSet H.ϕ₁ H.ϕ₂ hp₁ hp₂ hd₀ (n * q)).card : ℝ) ≤
        max 2 (4 * C₀) *
          (mainTermT p P₁ P₂ n * (q : ℝ)⁻¹ + errorTermB p P₁ P₂ n * (q : ℝ)) := by
    intro q hqk
    have hq_prime := Nat.prime_of_mem_primeFactors hqk
    have hq_dvd_k := Nat.dvd_of_mem_primeFactors hqk
    have hqP₂ : q ∈ P₂ := hk_P2 hqk
    have hq_not_P₁ : q ∉ P₁ := Finset.disjoint_right.mp hdisj_P hqP₂
    have hnq_cop : Nat.Coprime n q := hnk.coprime_dvd_right hq_dvd_k
    have hqn_not : ¬ q ∣ n := fun hd ↦ hq_prime.not_dvd_one (hnq_cop.symm.gcd_eq_one ▸ Nat.dvd_gcd dvd_rfl hd)
    have hnq_dvd_G : n * q ∣ Nat.card G := hnq_cop.mul_dvd_of_dvd_of_dvd hn_dvd (mem_primeSetP2_iff.mp hqP₂).2.1
    have hsub_eq : spanSquarefreeSet H.ϕ₁ H.ϕ₂ hp₁ hp₂ hd₀ (n * q) ⊆
        spanSquarefreeSet H.ϕ₁ H.ϕ₂ hp₁ hp₂ hd₀ n := by
      rw [spanSquarefreeSet_mul_prime_eq_inter H.ϕ₁ H.ϕ₂ hp₁ hp₂ hd₀ hn_pos hq_prime]
      exact Finset.inter_subset_left
    have hdiff_real :
        ((spanSquarefreeSet H.ϕ₁ H.ϕ₂ hp₁ hp₂ hd₀ n \
            spanSquarefreeSet H.ϕ₁ H.ϕ₂ hp₁ hp₂ hd₀ (n * q)).card : ℝ) =
          ((spanSquarefreeSet H.ϕ₁ H.ϕ₂ hp₁ hp₂ hd₀ n).card : ℝ) -
            ((spanSquarefreeSet H.ϕ₁ H.ϕ₂ hp₁ hp₂ hd₀ (n * q)).card : ℝ) := by
      rw [Finset.card_sdiff_of_subset hsub_eq, Nat.cast_sub (Finset.card_le_card hsub_eq)]
    have hn_le := (abs_sub_le_iff.mp (hbd n hn_pos hn_sq hn_dvd (dvd_mul_right n k))).1
    have hnq_le := (abs_sub_le_iff.mp (hbd (n * q) (mul_pos hn_pos hq_prime.pos)
      ((Nat.squarefree_mul hnq_cop).mpr ⟨hn_sq, hq_prime.squarefree⟩)
      hnq_dvd_G (mul_dvd_mul_left n hq_dvd_k))).2
    have hT_mul := mainTermT_mul_prime (p := p) hP₁_prime hP₂_prime hqP₂ hq_not_P₁ hqn_not
    have hB_mul := errorTermB_mul_prime (p := p) hP₁_prime hP₂_prime hqP₂ hq_not_P₁ hqn_not
    have hq2 : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq_prime.two_le
    have hq0 : (q : ℝ) ≠ 0 := by linarith
    have hT_diff : mainTermT p P₁ P₂ n - mainTermT p P₁ P₂ (n * q) ≤
        2 * mainTermT p P₁ P₂ n * (q : ℝ)⁻¹ := by
      rw [hT_mul]
      have hfac : 1 - (1 - 1 / (q : ℝ)) * (1 - 1 / (q : ℝ) ^ 2) ≤ 2 * (q : ℝ)⁻¹ := by
        have hqinv_le : (q : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
        have : 1 - (1 - 1 / (q : ℝ)) * (1 - 1 / (q : ℝ) ^ 2) =
            (q : ℝ)⁻¹ + (q : ℝ)⁻¹ ^ 2 - (q : ℝ)⁻¹ ^ 3 := by field_simp [hq0]; ring
        rw [this]; nlinarith [sq_nonneg (q : ℝ)⁻¹, show 0 ≤ (q : ℝ)⁻¹ by positivity]
      calc mainTermT p P₁ P₂ n - mainTermT p P₁ P₂ n * ((1 - 1 / (q : ℝ)) * (1 - 1 / (q : ℝ) ^ 2))
          = mainTermT p P₁ P₂ n * (1 - (1 - 1 / (q : ℝ)) * (1 - 1 / (q : ℝ) ^ 2)) := by ring
        _ ≤ mainTermT p P₁ P₂ n * (2 * (q : ℝ)⁻¹) := mul_le_mul_of_nonneg_left hfac hT_nonneg
        _ = 2 * mainTermT p P₁ P₂ n * (q : ℝ)⁻¹ := by ring
    have hB_sum : C₀ * errorTermB p P₁ P₂ n + C₀ * errorTermB p P₁ P₂ (n * q) ≤
        4 * C₀ * (errorTermB p P₁ P₂ n * (q : ℝ)) := by
      rw [hB_mul]
      nlinarith [mul_le_mul_of_nonneg_left (by linarith : (1 : ℝ) + (2 * (q : ℝ) + 2) ≤ 4 * (q : ℝ))
        (mul_nonneg hC₀ hB_nonneg)]
    have hC1 : 2 ≤ max 2 (4 * C₀) := le_max_left _ _
    have hC2 : 4 * C₀ ≤ max 2 (4 * C₀) := le_max_right _ _
    have hTq_nonneg : 0 ≤ mainTermT p P₁ P₂ n * (q : ℝ)⁻¹ := mul_nonneg hT_nonneg (by positivity)
    have hBq_nonneg : 0 ≤ errorTermB p P₁ P₂ n * (q : ℝ) := mul_nonneg hB_nonneg (by positivity)
    rw [hdiff_real]
    nlinarith [mul_le_mul_of_nonneg_right hC2 hBq_nonneg, mul_le_mul_of_nonneg_right hC1 hTq_nonneg]
  refine hcard_sum.trans ((Finset.sum_le_sum hterm_le).trans_eq ?_)
  rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]

/-- **Lemma 5.4**: bound for `#(A_n \ A_k)` when `k` is squarefree with prime divisors in `P₂`
coprime to `n` and `#U`. -/
theorem lemma_5_4 (H : HypothesesH0ToH2) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ {p : ℕ} [Fact p.Prime] (hp₀ : H.P₀ ≤ p) {d₀ : ZMod p} (hd₀ : d₀ ≠ 0)
        (U : AddSubgroup (H.E.twistCurve d₀).toAffine.Point)
        (n k : ℕ), 0 < n → Squarefree n →
        n ∣ Nat.card (H.E.twistCurve d₀).toAffine.Point →
        0 < k → Squarefree k →
        (let G := (H.E.twistCurve d₀).toAffine.Point
         haveI : Finite G := finite_point_of_finite _
         k.primeFactors ⊆ primeSetP2 G) →
        Nat.Coprime n k →
        Nat.Coprime (n * k) (Nat.card U) →
        Nat.Coprime (Nat.card ((H.E.twistCurve d₀).toAffine.Point ⧸ U)) (p * H.c_ker) →
        let hp₁ := H.good₁ p hp₀ Fact.out
        let hp₂ := H.good₂ p hp₀ Fact.out
        let G := (H.E.twistCurve d₀).toAffine.Point
        haveI : Finite G := finite_point_of_finite _
        ((spanSquarefreeSet H.ϕ₁ H.ϕ₂ hp₁ hp₂ hd₀ n \
            spanSquarefreeSet H.ϕ₁ H.ϕ₂ hp₁ hp₂ hd₀ k).card : ℝ) ≤
          C * (mainTermT p (primeSetP1 G) (primeSetP2 G) n *
              (∑ q ∈ k.primeFactors, (q : ℝ)⁻¹) +
            errorTermB p (primeSetP1 G) (primeSetP2 G) n *
              (∑ q ∈ k.primeFactors, (q : ℝ))) := by
  obtain ⟨C₀, hC₀, h53⟩ := prop_5_3_empty H
  refine ⟨max 2 (4 * C₀), by positivity, ?_⟩
  intro p _ hp₀ d₀ hd₀ U n k hn_pos hn_sq hn_dvd hk_pos _ hk_P2 hnk hUnk hcop
  exact lemma_5_4_of_empty_bound H hC₀ hp₀ hd₀ n k hn_pos hn_sq hn_dvd hk_pos hk_P2 hnk
    (fun m hm_pos hm_sq hm_dvd hm_nk ↦
      h53 hp₀ hd₀ U m hm_pos hm_sq hm_dvd (hUnk.coprime_dvd_left hm_nk) hcop)

private lemma lemma_5_4_one_of_bound
    (H : HypothesesH0ToH2) {p : ℕ} [Fact p.Prime] (hp₀ : H.P₀ ≤ p)
    {d₀ : ZMod p} (hd₀ : d₀ ≠ 0) (k : ℕ) {C : ℝ} (hC : 0 ≤ C)
    (h :
      let hp₁ := H.good₁ p hp₀ Fact.out
      let hp₂ := H.good₂ p hp₀ Fact.out
      let G := (H.E.twistCurve d₀).toAffine.Point
      haveI : Finite G := finite_point_of_finite _
      ((spanSquarefreeSet H.ϕ₁ H.ϕ₂ hp₁ hp₂ hd₀ 1 \
          spanSquarefreeSet H.ϕ₁ H.ϕ₂ hp₁ hp₂ hd₀ k).card : ℝ) ≤
        C * (mainTermT p (primeSetP1 G) (primeSetP2 G) 1 *
            (∑ q ∈ k.primeFactors, (q : ℝ)⁻¹) +
          errorTermB p (primeSetP1 G) (primeSetP2 G) 1 *
            (∑ q ∈ k.primeFactors, (q : ℝ)))) :
    let hp₁ := H.good₁ p hp₀ Fact.out
    let hp₂ := H.good₂ p hp₀ Fact.out
    let gK := H.C.g.map (Int.castRingHom (ZMod p))
    ((goodTSet gK d₀ \ spanSquarefreeSet H.ϕ₁ H.ϕ₂ hp₁ hp₂ hd₀ k).card : ℝ) ≤
      C * ((p : ℝ) * (∑ q ∈ k.primeFactors, (q : ℝ)⁻¹) +
        Real.sqrt p * (∑ q ∈ k.primeFactors, (q : ℝ))) := by
  intro hp₁ hp₂ gK
  let G := (H.E.twistCurve d₀).toAffine.Point
  have : Finite G := finite_point_of_finite _
  dsimp only at h
  rw [spanSquarefreeSet_one,
    mainTermT_one (one_notMem_primeSetP1 G) (one_notMem_primeSetP2 G),
    errorTermB_one (one_notMem_primeSetP1 G) (one_notMem_primeSetP2 G)] at h
  have hsum_inv_nonneg : 0 ≤ ∑ q ∈ k.primeFactors, (q : ℝ)⁻¹ :=
    Finset.sum_nonneg fun q _ ↦ by positivity
  have hp_le : (p : ℝ) / 2 ≤ (p : ℝ) := by linarith [show (0 : ℝ) ≤ p by positivity]
  exact h.trans (mul_le_mul_of_nonneg_left
    (add_le_add (mul_le_mul_of_nonneg_right hp_le hsum_inv_nonneg) le_rfl) hC)

/-- **Lemma 5.4 (`n = 1` specialization)**: bound for `#(A \ A_k)`. -/
theorem lemma_5_4_one (H : HypothesesH0ToH2) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ {p : ℕ} [Fact p.Prime] (hp₀ : H.P₀ ≤ p) {d₀ : ZMod p} (hd₀ : d₀ ≠ 0)
        (U : AddSubgroup (H.E.twistCurve d₀).toAffine.Point)
        (k : ℕ), 0 < k → Squarefree k →
        (let G := (H.E.twistCurve d₀).toAffine.Point
         haveI : Finite G := finite_point_of_finite _
         k.primeFactors ⊆ primeSetP2 G) →
        Nat.Coprime k (Nat.card U) →
        Nat.Coprime (Nat.card ((H.E.twistCurve d₀).toAffine.Point ⧸ U)) (p * H.c_ker) →
        let hp₁ := H.good₁ p hp₀ Fact.out
        let hp₂ := H.good₂ p hp₀ Fact.out
        let gK := H.C.g.map (Int.castRingHom (ZMod p))
        ((goodTSet gK d₀ \ spanSquarefreeSet H.ϕ₁ H.ϕ₂ hp₁ hp₂ hd₀ k).card : ℝ) ≤
          C * ((p : ℝ) * (∑ q ∈ k.primeFactors, (q : ℝ)⁻¹) +
            Real.sqrt p * (∑ q ∈ k.primeFactors, (q : ℝ))) := by
  obtain ⟨C, hC, h54⟩ := lemma_5_4 H
  refine ⟨C, hC, ?_⟩
  intro p _ hp₀ d₀ hd₀ U k hk_pos hk_sq hk_P2 hUk hcop
  exact lemma_5_4_one_of_bound H hp₀ hd₀ k hC
    (h54 hp₀ hd₀ U 1 k Nat.one_pos squarefree_one (one_dvd _) hk_pos hk_sq hk_P2
      (Nat.coprime_one_left k) (by simpa using hUk) hcop)

/-- **Lemma 5.4 (under `(H3)`)**: takes `U = ⊥` and `¬ p ∣ Nat.card G`. -/
theorem lemma_5_4_h3 (H : HypothesesH0ToH2) (h3 : HypothesisH3 H) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ {p : ℕ} [Fact p.Prime] (hp₀ : H.P₀ ≤ p) {d₀ : ZMod p} (hd₀ : d₀ ≠ 0)
        (n k : ℕ), 0 < n → Squarefree n →
        n ∣ Nat.card (H.E.twistCurve d₀).toAffine.Point →
        0 < k → Squarefree k →
        (let G := (H.E.twistCurve d₀).toAffine.Point
         haveI : Finite G := finite_point_of_finite _
         k.primeFactors ⊆ primeSetP2 G) →
        Nat.Coprime n k →
        ¬ p ∣ Nat.card (H.E.twistCurve d₀).toAffine.Point →
        let hp₁ := H.good₁ p hp₀ Fact.out
        let hp₂ := H.good₂ p hp₀ Fact.out
        let G := (H.E.twistCurve d₀).toAffine.Point
        haveI : Finite G := finite_point_of_finite _
        ((spanSquarefreeSet H.ϕ₁ H.ϕ₂ hp₁ hp₂ hd₀ n \
            spanSquarefreeSet H.ϕ₁ H.ϕ₂ hp₁ hp₂ hd₀ k).card : ℝ) ≤
          C * (mainTermT p (primeSetP1 G) (primeSetP2 G) n *
              (∑ q ∈ k.primeFactors, (q : ℝ)⁻¹) +
            errorTermB p (primeSetP1 G) (primeSetP2 G) n *
              (∑ q ∈ k.primeFactors, (q : ℝ))) := by
  obtain ⟨C₀, hC₀, h53⟩ := prop_5_3_empty_h3 H h3
  refine ⟨max 2 (4 * C₀), by positivity, ?_⟩
  intro p _ hp₀ d₀ hd₀ n k hn_pos hn_sq hn_dvd hk_pos _ hk_P2 hnk hp_ndvd
  have hcopG : Nat.Coprime (Nat.card (H.E.twistCurve d₀).toAffine.Point) p :=
    ((Fact.out : p.Prime).coprime_iff_not_dvd.mpr hp_ndvd).symm
  exact lemma_5_4_of_empty_bound H hC₀ hp₀ hd₀ n k hn_pos hn_sq hn_dvd hk_pos hk_P2 hnk
    (fun m hm_pos hm_sq hm_dvd _ ↦ h53 hp₀ hd₀ m hm_pos hm_sq hm_dvd hcopG)

/-- **Lemma 5.4 (`n = 1` under `(H3)`)**: bound for `#(A \ A_k)` under `(H3)` and `¬ p ∣ #G`. -/
theorem lemma_5_4_one_h3 (H : HypothesesH0ToH2) (h3 : HypothesisH3 H) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ {p : ℕ} [Fact p.Prime] (hp₀ : H.P₀ ≤ p) {d₀ : ZMod p} (hd₀ : d₀ ≠ 0)
        (k : ℕ), 0 < k → Squarefree k →
        (let G := (H.E.twistCurve d₀).toAffine.Point
         haveI : Finite G := finite_point_of_finite _
         k.primeFactors ⊆ primeSetP2 G) →
        ¬ p ∣ Nat.card (H.E.twistCurve d₀).toAffine.Point →
        let hp₁ := H.good₁ p hp₀ Fact.out
        let hp₂ := H.good₂ p hp₀ Fact.out
        let gK := H.C.g.map (Int.castRingHom (ZMod p))
        ((goodTSet gK d₀ \ spanSquarefreeSet H.ϕ₁ H.ϕ₂ hp₁ hp₂ hd₀ k).card : ℝ) ≤
          C * ((p : ℝ) * (∑ q ∈ k.primeFactors, (q : ℝ)⁻¹) +
            Real.sqrt p * (∑ q ∈ k.primeFactors, (q : ℝ))) := by
  obtain ⟨C, hC, h54⟩ := lemma_5_4_h3 H h3
  refine ⟨C, hC, ?_⟩
  intro p _ hp₀ d₀ hd₀ k hk_pos hk_sq hk_P2 hp_ndvd
  exact lemma_5_4_one_of_bound H hp₀ hd₀ k hC
    (h54 hp₀ hd₀ 1 k Nat.one_pos squarefree_one (one_dvd _) hk_pos hk_sq hk_P2
      (Nat.coprime_one_left k) hp_ndvd)

end Lemma54Section

end Kummer

end
