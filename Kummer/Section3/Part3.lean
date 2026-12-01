/-
Copyright (c) 2026 Kummer Formalisation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Kummer.Section3.Part2
public import Kummer.Preliminaries.WeilBound
import Mathlib.Algebra.Polynomial.RingDivision
import Mathlib.Data.Nat.ChineseRemainder

@[expose] public section

open Polynomial
open scoped Classical IntermediateField

namespace Kummer

/-! ## Section 3.1: Notation 3.5, Remark 3.6, Lemmas 3.7–3.9, and Local-to-Dense / CRT Bridges -/

section StrategyNotationAndBridges

section QuotientsAndPrimeSets

section ExplicitQuotDefs

variable (G : Type*) [AddCommGroup G]

/-- Subgroup `ℓ • G = {ℓ • x | x ∈ G}` of an additive commutative group `G`. -/
def ellMulSubgroup (ℓ : ℕ) : AddSubgroup G where
  carrier := {y | ∃ x : G, ℓ • x = y}
  zero_mem' := ⟨0, nsmul_zero _⟩
  add_mem' := by rintro _ _ ⟨x, rfl⟩ ⟨y, rfl⟩; exact ⟨x + y, nsmul_add _ _ _⟩
  neg_mem' := by rintro _ ⟨x, rfl⟩; exact ⟨-x, smul_neg _ _⟩

/-- **Notation 3.5(i)**: quotient `V_ℓ = G / ℓ • G` for a finite abelian group `G`. -/
def ellMulQuot (ℓ : ℕ) : Type _ :=
  G ⧸ ellMulSubgroup G ℓ

instance instAddCommGroupEllMulQuot (ℓ : ℕ) : AddCommGroup (ellMulQuot G ℓ) :=
  inferInstanceAs (AddCommGroup (G ⧸ ellMulSubgroup G ℓ))

instance instInhabitedEllMulQuot (ℓ : ℕ) : Inhabited (ellMulQuot G ℓ) :=
  ⟨0⟩

instance instFiniteEllMulQuot [Finite G] (ℓ : ℕ) : Finite (ellMulQuot G ℓ) :=
  inferInstanceAs (Finite (G ⧸ ellMulSubgroup G ℓ))

/-- Canonical quotient homomorphism `G →+ V_ℓ = G / ℓG`. -/
def ellMulQuotMk (ℓ : ℕ) : G →+ ellMulQuot G ℓ :=
  QuotientAddGroup.mk' (ellMulSubgroup G ℓ)

lemma ellMulQuotMk_surjective (ℓ : ℕ) : Function.Surjective (ellMulQuotMk G ℓ) :=
  QuotientAddGroup.mk'_surjective _

end ExplicitQuotDefs

section ImplicitQuotLemmas

variable {G : Type*} [AddCommGroup G]

@[elab_as_elim]
lemma ellMulQuot.induction_on {ℓ : ℕ} {motive : ellMulQuot G ℓ → Prop} (x : ellMulQuot G ℓ)
    (h : ∀ g : G, motive (ellMulQuotMk G ℓ g)) : motive x :=
  QuotientAddGroup.induction_on x h

lemma ellMulQuotMk_eq_zero_iff {ℓ : ℕ} (g : G) :
    ellMulQuotMk G ℓ g = 0 ↔ ∃ x : G, ℓ • x = g :=
  QuotientAddGroup.eq_zero_iff _

lemma ellMulQuot_nsmul_eq_zero (ℓ : ℕ) (x : ellMulQuot G ℓ) : ℓ • x = 0 := by
  induction x using ellMulQuot.induction_on with
  | h g =>
    rw [← map_nsmul, ellMulQuotMk_eq_zero_iff]
    exact ⟨g, rfl⟩

section NsmulHelpers

variable {ℓ : ℕ}

private lemma ellMulQuot_nsmul_mod (m : ℕ) (x : ellMulQuot G ℓ) :
    (m % ℓ) • x = m • x := by
  conv_rhs =>
    rw [← Nat.div_add_mod m ℓ, add_nsmul, mul_comm ℓ, mul_nsmul',
      ellMulQuot_nsmul_eq_zero, nsmul_zero, zero_add]

end NsmulHelpers

end ImplicitQuotLemmas

instance instModuleZModEllMulQuot (G : Type*) [AddCommGroup G] (ℓ : ℕ) [NeZero ℓ] :
    Module (ZMod ℓ) (ellMulQuot G ℓ) where
  smul c x := c.val • x
  one_smul x := by
    change (1 : ZMod ℓ).val • x = x
    rw [← Nat.cast_one, ZMod.val_natCast, ellMulQuot_nsmul_mod, one_smul]
  mul_smul a b x := by
    change (a * b).val • x = a.val • (b.val • x)
    rw [ZMod.val_mul, ellMulQuot_nsmul_mod, mul_nsmul']
  smul_zero c := nsmul_zero c.val
  smul_add c x y := nsmul_add x y c.val
  add_smul a b x := by
    change (a + b).val • x = a.val • x + b.val • x
    rw [ZMod.val_add, ellMulQuot_nsmul_mod, add_nsmul]
  zero_smul x := by
    change (0 : ZMod ℓ).val • x = 0
    rw [ZMod.val_zero, zero_smul]

section ZModModuleLemmas

variable {G : Type*} [AddCommGroup G] {ℓ : ℕ} [NeZero ℓ]

lemma ellMulQuot_zmod_smul (c : ZMod ℓ) (x : ellMulQuot G ℓ) : c • x = c.val • x :=
  rfl

private lemma ellMulQuot_intCast_smul (k : ℤ) (x : ellMulQuot G ℓ) :
    (k : ZMod ℓ) • x = k • x := by
  cases k with
  | ofNat n =>
    simpa [ellMulQuot_zmod_smul, natCast_zsmul] using ellMulQuot_nsmul_mod n x
  | negSucc n =>
    rw [show Int.negSucc n = -((n + 1 : ℕ) : ℤ) by omega, Int.cast_neg, Int.cast_natCast,
      neg_smul, neg_zsmul, natCast_zsmul]
    congr 1
    rw [ellMulQuot_zmod_smul, ZMod.val_natCast, ellMulQuot_nsmul_mod]

lemma ellMulQuot_span_eq_top_iff_zmultiples (v₁ v₂ : ellMulQuot G ℓ) :
    Submodule.span (ZMod ℓ) ({v₁, v₂} : Set (ellMulQuot G ℓ)) = ⊤ ↔
      AddSubgroup.zmultiples v₁ ⊔ AddSubgroup.zmultiples v₂ = ⊤ := by
  constructor
  · intro h
    refine eq_top_iff.mpr fun x _ ↦ ?_
    have hx : x ∈ Submodule.span (ZMod ℓ) ({v₁, v₂} : Set (ellMulQuot G ℓ)) := h ▸ trivial
    obtain ⟨c₁, c₂, hcomb⟩ := Submodule.mem_span_pair.mp hx
    rw [← hcomb]
    exact AddSubgroup.add_mem _
      (AddSubgroup.mem_sup_left (AddSubgroup.mem_zmultiples_iff.mpr
        ⟨c₁.val, (natCast_zsmul v₁ _).trans (ellMulQuot_zmod_smul c₁ v₁).symm⟩))
      (AddSubgroup.mem_sup_right (AddSubgroup.mem_zmultiples_iff.mpr
        ⟨c₂.val, (natCast_zsmul v₂ _).trans (ellMulQuot_zmod_smul c₂ v₂).symm⟩))
  · intro h
    refine eq_top_iff.mpr fun x _ ↦ ?_
    have hx : x ∈ AddSubgroup.zmultiples v₁ ⊔ AddSubgroup.zmultiples v₂ := h ▸ trivial
    obtain ⟨_, ha, _, hb, rfl⟩ := AddSubgroup.mem_sup.mp hx
    obtain ⟨k₁, rfl⟩ := AddSubgroup.mem_zmultiples_iff.mp ha
    obtain ⟨k₂, rfl⟩ := AddSubgroup.mem_zmultiples_iff.mp hb
    exact Submodule.mem_span_pair.mpr ⟨k₁, k₂, by rw [ellMulQuot_intCast_smul, ellMulQuot_intCast_smul]⟩

end ZModModuleLemmas

section QuotEquivAndFinrank

/-- Functoriality of `ellMulQuot` under `AddEquiv`. -/
noncomputable def ellMulQuotCongr {A B : Type*} [AddCommGroup A] [AddCommGroup B] (e : A ≃+ B)
    (ℓ : ℕ) : ellMulQuot A ℓ ≃+ ellMulQuot B ℓ :=
  let toF : ellMulQuot A ℓ →+ ellMulQuot B ℓ :=
    QuotientAddGroup.lift (ellMulSubgroup A ℓ) ((ellMulQuotMk B ℓ).comp e.toAddMonoidHom) (by
      rintro _ ⟨x, rfl⟩; change ellMulQuotMk B ℓ (e (ℓ • x)) = 0
      rw [ellMulQuotMk_eq_zero_iff]; exact ⟨e x, (map_nsmul e ℓ x).symm⟩)
  { toFun := toF
    invFun := QuotientAddGroup.lift (ellMulSubgroup B ℓ)
      ((ellMulQuotMk A ℓ).comp e.symm.toAddMonoidHom) (by
        rintro _ ⟨y, rfl⟩; change ellMulQuotMk A ℓ (e.symm (ℓ • y)) = 0
        rw [ellMulQuotMk_eq_zero_iff]; exact ⟨e.symm y, (map_nsmul e.symm ℓ y).symm⟩)
    left_inv := fun x ↦ by
      induction x using ellMulQuot.induction_on with
      | h a => change ellMulQuotMk A ℓ (e.symm (e a)) = _; simp
    right_inv := fun y ↦ by
      induction y using ellMulQuot.induction_on with
      | h b => change ellMulQuotMk B ℓ (e (e.symm b)) = _; simp
    map_add' := toF.map_add }

/-- `ellMulQuot` distributes over finite products. -/
noncomputable def ellMulQuotProd (A B : Type*) [AddCommGroup A] [AddCommGroup B] (ℓ : ℕ) :
    ellMulQuot (A × B) ℓ ≃+ ellMulQuot A ℓ × ellMulQuot B ℓ :=
  let toF : ellMulQuot (A × B) ℓ →+ ellMulQuot A ℓ × ellMulQuot B ℓ :=
    QuotientAddGroup.lift (ellMulSubgroup (A × B) ℓ)
      (AddMonoidHom.prod ((ellMulQuotMk A ℓ).comp (AddMonoidHom.fst A B))
        ((ellMulQuotMk B ℓ).comp (AddMonoidHom.snd A B))) (by
      rintro _ ⟨⟨a, b⟩, rfl⟩
      ext
      · change ellMulQuotMk A ℓ (ℓ • a) = 0; rw [ellMulQuotMk_eq_zero_iff]; exact ⟨a, rfl⟩
      · change ellMulQuotMk B ℓ (ℓ • b) = 0; rw [ellMulQuotMk_eq_zero_iff]; exact ⟨b, rfl⟩)
  let inlH : ellMulQuot A ℓ →+ ellMulQuot (A × B) ℓ :=
    QuotientAddGroup.lift (ellMulSubgroup A ℓ) ((ellMulQuotMk (A × B) ℓ).comp (AddMonoidHom.inl A B))
      (by rintro _ ⟨a, rfl⟩; exact (ellMulQuotMk_eq_zero_iff _).mpr ⟨(a, 0), by ext <;> simp⟩)
  let inrH : ellMulQuot B ℓ →+ ellMulQuot (A × B) ℓ :=
    QuotientAddGroup.lift (ellMulSubgroup B ℓ) ((ellMulQuotMk (A × B) ℓ).comp (AddMonoidHom.inr A B))
      (by rintro _ ⟨b, rfl⟩; exact (ellMulQuotMk_eq_zero_iff _).mpr ⟨(0, b), by ext <;> simp⟩)
  let invF : ellMulQuot A ℓ × ellMulQuot B ℓ →+ ellMulQuot (A × B) ℓ :=
    inlH.comp (AddMonoidHom.fst _ _) + inrH.comp (AddMonoidHom.snd _ _)
  { toFun := toF
    invFun := invF
    left_inv := fun x ↦ by
      induction x using ellMulQuot.induction_on with
      | h ab =>
        change ellMulQuotMk (A × B) ℓ (ab.1, 0) + ellMulQuotMk (A × B) ℓ (0, ab.2) = _
        rw [← map_add]; simp
    right_inv := fun ⟨p, q⟩ ↦ by
      induction p using ellMulQuot.induction_on with | h a =>
      induction q using ellMulQuot.induction_on with | h b =>
      change (ellMulQuotMk A ℓ a + ellMulQuotMk A ℓ 0,
        ellMulQuotMk B ℓ 0 + ellMulQuotMk B ℓ b) = _
      simp
    map_add' := toF.map_add }

/-- For `0 < m` and `0 < ℓ`, `(ZMod m) / ℓ(ZMod m) ≃+ ZMod (Nat.gcd ℓ m)`. -/
noncomputable def ellMulQuotZMod {m ℓ : ℕ} (hm : 0 < m) (_hℓ : 0 < ℓ) :
    ellMulQuot (ZMod m) ℓ ≃+ ZMod (Nat.gcd ℓ m) :=
  let d := Nat.gcd ℓ m
  haveI : NeZero m := ⟨hm.ne'⟩
  haveI : NeZero d := ⟨(Nat.gcd_pos_of_pos_right ℓ hm).ne'⟩
  let φ : ZMod m →+ ZMod d := (ZMod.castHom (Nat.gcd_dvd_right ℓ m) (ZMod d)).toAddMonoidHom
  let toF : ellMulQuot (ZMod m) ℓ →+ ZMod d :=
    QuotientAddGroup.lift (ellMulSubgroup (ZMod m) ℓ) φ (by
      rintro _ ⟨x, rfl⟩
      change φ (ℓ • x) = 0
      rw [map_nsmul, nsmul_eq_mul,
        (ZMod.natCast_eq_zero_iff ℓ d).mpr (Nat.gcd_dvd_left ℓ m), zero_mul])
  { toFun := toF
    invFun := fun y ↦ ellMulQuotMk (ZMod m) ℓ (y.val : ZMod m)
    left_inv := fun x ↦ by
      induction x using ellMulQuot.induction_on with
      | h z =>
        let w : ZMod m := ((φ z).val : ZMod m) - z
        suffices hzero : ellMulQuotMk (ZMod m) ℓ w = 0 from
          sub_eq_zero.mp (by rw [← map_sub]; exact hzero)
        rw [ellMulQuotMk_eq_zero_iff]
        have hdvd : d ∣ w.val := by
          rw [← ZMod.natCast_eq_zero_iff]
          have hφw : φ w = 0 := by
            simp only [w, map_sub, φ, RingHom.toAddMonoidHom_eq_coe, AddMonoidHom.coe_ofClass,
              map_natCast, ZMod.natCast_zmod_val, sub_self]
          have hcast : φ w = (w.val : ZMod d) := by
            conv_lhs => rw [← ZMod.natCast_zmod_val w]
            simp [φ]
          exact hcast.symm.trans hφw
        obtain ⟨k, hk⟩ := hdvd
        have hbez : (d : ZMod m) = (ℓ : ZMod m) * (Nat.gcdA ℓ m : ZMod m) := by
          simpa [ZMod.natCast_self] using congrArg (Int.cast : ℤ → ZMod m) (Nat.gcd_eq_gcd_ab ℓ m)
        refine ⟨(Nat.gcdA ℓ m : ZMod m) * (k : ZMod m), ?_⟩
        rw [nsmul_eq_mul, ← mul_assoc, ← hbez, ← Nat.cast_mul, ← hk, ZMod.natCast_zmod_val]
    right_inv := fun y ↦ by change φ (y.val : ZMod m) = y; simp [φ]
    map_add' := toF.map_add }

private def zmodAddEquivOfEq {a b : ℕ} (h : a = b) : ZMod a ≃+ ZMod b := by
  subst h; exact AddEquiv.refl _

private def zmodOneProdAddEquiv (ℓ : ℕ) : (ZMod 1 × ZMod ℓ) ≃+ ZMod ℓ where
  toFun p := p.2
  invFun y := (0, y)
  left_inv p := by ext <;> [exact Subsingleton.elim _ _; rfl]
  right_inv _ := rfl
  map_add' _ _ := rfl

lemma ellMulQuot_finrank_of_structure {G : Type*} [AddCommGroup G] [Finite G]
    {n₁ n₂ : ℕ} (hn₁ : 0 < n₁) (hdvd₁₂ : n₁ ∣ n₂)
    (e : G ≃+ ZMod n₁ × ZMod n₂) {ℓ : ℕ} (hℓ : ℓ.Prime) (hdvd : ℓ ∣ Nat.card G) :
    haveI : Fact ℓ.Prime := ⟨hℓ⟩
    (¬ ℓ ∣ n₁ → Module.finrank (ZMod ℓ) (ellMulQuot G ℓ) = 1) ∧
    (ℓ ∣ n₁ → Module.finrank (ZMod ℓ) (ellMulQuot G ℓ) = 2) := by
  have : Fact ℓ.Prime := ⟨hℓ⟩
  have hcard_pos : 0 < Nat.card G := Nat.card_pos
  have hn₂ : 0 < n₂ := Nat.pos_of_ne_zero fun h0 ↦ by
    subst h0
    have hcard0 : Nat.card G = 0 := by
      rw [Nat.card_congr e.toEquiv, Nat.card_prod]; simp [Nat.card_zmod]
    omega
  have : NeZero n₁ := ⟨hn₁.ne'⟩
  have : NeZero n₂ := ⟨hn₂.ne'⟩
  have hcardG : Nat.card G = n₁ * n₂ := by
    rw [Nat.card_congr e.toEquiv, Nat.card_prod, Nat.card_zmod, Nat.card_zmod]
  have hℓn₂ : ℓ ∣ n₂ := (hℓ.dvd_mul.mp (hcardG ▸ hdvd)).elim (·.trans hdvd₁₂) id
  let e_add : ellMulQuot G ℓ ≃+ ZMod (Nat.gcd ℓ n₁) × ZMod ℓ :=
    ((ellMulQuotCongr e ℓ).trans (ellMulQuotProd (ZMod n₁) (ZMod n₂) ℓ)).trans
      ((ellMulQuotZMod hn₁ hℓ.pos).prodCongr
        ((ellMulQuotZMod hn₂ hℓ.pos).trans (zmodAddEquivOfEq (Nat.gcd_eq_left hℓn₂))))
  constructor
  · intro hnot
    have hg₁ : Nat.gcd ℓ n₁ = 1 := hℓ.coprime_iff_not_dvd.mpr hnot
    let e_lin : ellMulQuot G ℓ ≃ₗ[ZMod ℓ] ZMod ℓ := addEquivToZModLinearEquiv
      ((e_add.trans ((zmodAddEquivOfEq hg₁).prodCongr (AddEquiv.refl _))).trans
        (zmodOneProdAddEquiv ℓ))
    rw [e_lin.finrank_eq, Module.finrank_self]
  · intro hdvd₁
    let e_lin : ellMulQuot G ℓ ≃ₗ[ZMod ℓ] (ZMod ℓ × ZMod ℓ) := addEquivToZModLinearEquiv
      (e_add.trans ((zmodAddEquivOfEq (Nat.gcd_eq_left hdvd₁)).prodCongr (AddEquiv.refl _)))
    have : Module.Finite (ZMod ℓ) (ZMod ℓ) := Module.Finite.self (ZMod ℓ)
    rw [e_lin.finrank_eq, Module.finrank_prod, Module.finrank_self]

end QuotEquivAndFinrank

section PrimeSets

section ExplicitPrimeSets

variable (G : Type*) [AddCommGroup G]

/-- **Notation 3.5(ii)**: `P_1 = {ℓ prime dividing #G : dim_{𝔽_ℓ} V_ℓ = 1}`. -/
noncomputable def primeSetP1 : Finset ℕ :=
  (Nat.card G).primeFactors.filter fun ℓ ↦
    if hℓ : ℓ.Prime then
      haveI : Fact ℓ.Prime := ⟨hℓ⟩
      Module.finrank (ZMod ℓ) (ellMulQuot G ℓ) = 1
    else False

/-- **Notation 3.5(ii)**: `P_2 = {ℓ prime dividing #G : dim_{𝔽_ℓ} V_ℓ = 2}`. -/
noncomputable def primeSetP2 : Finset ℕ :=
  (Nat.card G).primeFactors.filter fun ℓ ↦
    if hℓ : ℓ.Prime then
      haveI : Fact ℓ.Prime := ⟨hℓ⟩
      Module.finrank (ZMod ℓ) (ellMulQuot G ℓ) = 2
    else False

end ExplicitPrimeSets

section MemPrimeSets

variable {G : Type*} [AddCommGroup G] [Finite G] {ℓ : ℕ}

lemma mem_primeSetP1_iff :
    ℓ ∈ primeSetP1 G ↔
      ∃ hℓ : ℓ.Prime, ℓ ∣ Nat.card G ∧
        haveI : Fact ℓ.Prime := ⟨hℓ⟩
        Module.finrank (ZMod ℓ) (ellMulQuot G ℓ) = 1 := by
  simp only [primeSetP1, Finset.mem_filter, Nat.mem_primeFactors, ne_eq, Nat.card_pos.ne',
    not_false_eq_true, and_true]
  exact ⟨fun ⟨⟨hℓ, hd⟩, hm⟩ ↦ ⟨hℓ, hd, by simpa [hℓ] using hm⟩,
    fun ⟨hℓ, hd, hm⟩ ↦ ⟨⟨hℓ, hd⟩, by simpa [hℓ] using hm⟩⟩

lemma mem_primeSetP2_iff :
    ℓ ∈ primeSetP2 G ↔
      ∃ hℓ : ℓ.Prime, ℓ ∣ Nat.card G ∧
        haveI : Fact ℓ.Prime := ⟨hℓ⟩
        Module.finrank (ZMod ℓ) (ellMulQuot G ℓ) = 2 := by
  simp only [primeSetP2, Finset.mem_filter, Nat.mem_primeFactors, ne_eq, Nat.card_pos.ne',
    not_false_eq_true, and_true]
  exact ⟨fun ⟨⟨hℓ, hd⟩, hm⟩ ↦ ⟨hℓ, hd, by simpa [hℓ] using hm⟩,
    fun ⟨hℓ, hd, hm⟩ ↦ ⟨⟨hℓ, hd⟩, by simpa [hℓ] using hm⟩⟩

end MemPrimeSets

end PrimeSets

end QuotientsAndPrimeSets

section GoodTAndSpanSets

section GoodTSetDefs

variable {p : ℕ} [Fact p.Prime]

/-- **Notation 3.5(iii)**: `A = {t ∈ 𝔽_p : g(t) ∈ d · (𝔽_p^×)²}`, the `t`-coordinates of affine
points `(t, w) ∈ C_{d₀}(𝔽_p)` with `w ≠ 0`. -/
noncomputable def goodTSet (gK : Polynomial (ZMod p)) (d₀ : ZMod p) : Finset (ZMod p) :=
  Finset.univ.filter fun t ↦ ∃ w : ZMod p, w ≠ 0 ∧ d₀ * w ^ 2 = gK.eval t

lemma mem_goodTSet_iff {gK : Polynomial (ZMod p)} {d₀ t : ZMod p} :
    t ∈ goodTSet gK d₀ ↔ ∃ w : ZMod p, w ≠ 0 ∧ d₀ * w ^ 2 = gK.eval t := by
  simp [goodTSet]

section GoodTChosen

variable (gK : Polynomial (ZMod p)) (d₀ : ZMod p) {t : ZMod p} (ht : t ∈ goodTSet gK d₀)

/-- Chosen coordinate `w_t ∈ 𝔽_p^×` with `d₀ * w_t² = g(t)` for `t ∈ A` (Notation 3.5(iii)). -/
noncomputable def chosenW : ZMod p :=
  Classical.choose (mem_goodTSet_iff.mp ht)

lemma chosenW_ne_zero : chosenW gK d₀ ht ≠ 0 :=
  (Classical.choose_spec (mem_goodTSet_iff.mp ht)).1

lemma chosenW_eq : d₀ * (chosenW gK d₀ ht) ^ 2 = gK.eval t :=
  (Classical.choose_spec (mem_goodTSet_iff.mp ht)).2

/-- Chosen affine point `c_t = (t, w_t) ∈ C_{d₀}(𝔽_p)` for `t ∈ A` (Notation 3.5(iii)). -/
noncomputable def chosenPoint : HyperellipticAffinePoint gK d₀ :=
  ⟨t, chosenW gK d₀ ht, chosenW_eq gK d₀ ht⟩

@[simp]
lemma chosenPoint_t : (chosenPoint gK d₀ ht).t = t := rfl

@[simp]
lemma chosenPoint_w : (chosenPoint gK d₀ ht).w = chosenW gK d₀ ht := rfl

end GoodTChosen

end GoodTSetDefs

section SpanSets

variable {E : EllipticModelℤ} {Crv : HyperellipticCurveData}
  (ϕ₁ ϕ₂ : OddMorphismData E Crv.g) {p : ℕ} [Fact p.Prime]
  (hp₁ : ϕ₁.HasGoodReductionAt p) (hp₂ : ϕ₂.HasGoodReductionAt p)
  {d₀ : ZMod p} (hd₀ : d₀ ≠ 0)

/-- **Notation 3.5(iv)**: `A_ℓ = {t ∈ A : P₁(c_t) and P₂(c_t) span V_ℓ}`. -/
noncomputable def spanPrimeSet (ℓ : ℕ) : Finset (ZMod p) :=
  haveI : (E.toWeierstrassCurve (ZMod p)).IsElliptic := E.isElliptic_zmod hp₁.elliptic_good
  haveI : (E.twistCurve d₀).IsElliptic := isElliptic_twist_of_isElliptic E hd₀
  let gK := Crv.g.map (Int.castRingHom (ZMod p))
  (goodTSet gK d₀).filter fun t ↦
    ∃ ht : t ∈ goodTSet gK d₀,
      let ct := chosenPoint gK d₀ ht
      AddSubgroup.zmultiples (ellMulQuotMk _ ℓ (evalPointZMod ϕ₁ hp₁ hd₀ ct)) ⊔
        AddSubgroup.zmultiples (ellMulQuotMk _ ℓ (evalPointZMod ϕ₂ hp₂ hd₀ ct)) = ⊤

lemma mem_spanPrimeSet_iff (ℓ : ℕ) {t : ZMod p} :
    t ∈ spanPrimeSet ϕ₁ ϕ₂ hp₁ hp₂ hd₀ ℓ ↔
      ∃ ht : t ∈ goodTSet (Crv.g.map (Int.castRingHom (ZMod p))) d₀,
        haveI : (E.toWeierstrassCurve (ZMod p)).IsElliptic := E.isElliptic_zmod hp₁.elliptic_good
        haveI : (E.twistCurve d₀).IsElliptic := isElliptic_twist_of_isElliptic E hd₀
        let ct := chosenPoint (Crv.g.map (Int.castRingHom (ZMod p))) d₀ ht
        AddSubgroup.zmultiples (ellMulQuotMk _ ℓ (evalPointZMod ϕ₁ hp₁ hd₀ ct)) ⊔
          AddSubgroup.zmultiples (ellMulQuotMk _ ℓ (evalPointZMod ϕ₂ hp₂ hd₀ ct)) = ⊤ := by
  simp only [spanPrimeSet, Finset.mem_filter]
  exact ⟨fun ⟨_, h⟩ ↦ h, fun ⟨ht, h⟩ ↦ ⟨ht, ht, h⟩⟩

lemma mem_spanPrimeSet_iff_of_mem (ℓ : ℕ) {t : ZMod p}
    (ht : t ∈ goodTSet (Crv.g.map (Int.castRingHom (ZMod p))) d₀) :
    t ∈ spanPrimeSet ϕ₁ ϕ₂ hp₁ hp₂ hd₀ ℓ ↔
      haveI : (E.toWeierstrassCurve (ZMod p)).IsElliptic := E.isElliptic_zmod hp₁.elliptic_good
      haveI : (E.twistCurve d₀).IsElliptic := isElliptic_twist_of_isElliptic E hd₀
      let ct := chosenPoint (Crv.g.map (Int.castRingHom (ZMod p))) d₀ ht
      AddSubgroup.zmultiples (ellMulQuotMk _ ℓ (evalPointZMod ϕ₁ hp₁ hd₀ ct)) ⊔
        AddSubgroup.zmultiples (ellMulQuotMk _ ℓ (evalPointZMod ϕ₂ hp₂ hd₀ ct)) = ⊤ :=
  ⟨fun h ↦ (mem_spanPrimeSet_iff ϕ₁ ϕ₂ hp₁ hp₂ hd₀ ℓ).mp h |>.2,
   fun h ↦ (mem_spanPrimeSet_iff ϕ₁ ϕ₂ hp₁ hp₂ hd₀ ℓ).mpr ⟨ht, h⟩⟩

lemma mem_spanPrimeSet_iff_module {ℓ : ℕ} [NeZero ℓ] {t : ZMod p}
    (ht : t ∈ goodTSet (Crv.g.map (Int.castRingHom (ZMod p))) d₀) :
    t ∈ spanPrimeSet ϕ₁ ϕ₂ hp₁ hp₂ hd₀ ℓ ↔
      haveI : (E.toWeierstrassCurve (ZMod p)).IsElliptic := E.isElliptic_zmod hp₁.elliptic_good
      haveI : (E.twistCurve d₀).IsElliptic := isElliptic_twist_of_isElliptic E hd₀
      let ct := chosenPoint (Crv.g.map (Int.castRingHom (ZMod p))) d₀ ht
      Submodule.span (ZMod ℓ)
        ({ellMulQuotMk _ ℓ (evalPointZMod ϕ₁ hp₁ hd₀ ct),
          ellMulQuotMk _ ℓ (evalPointZMod ϕ₂ hp₂ hd₀ ct)} : Set _) = ⊤ := by
  have : (E.toWeierstrassCurve (ZMod p)).IsElliptic := E.isElliptic_zmod hp₁.elliptic_good
  have : (E.twistCurve d₀).IsElliptic := isElliptic_twist_of_isElliptic E hd₀
  rw [mem_spanPrimeSet_iff_of_mem ϕ₁ ϕ₂ hp₁ hp₂ hd₀ ℓ ht,
    ellMulQuot_span_eq_top_iff_zmultiples]

/-- **Notation 3.5(v)**: `A_n = A ∩ ⋂_{ℓ | n prime} A_ℓ`, with `A_1 = A`. -/
noncomputable def spanSquarefreeSet (n : ℕ) : Finset (ZMod p) :=
  (goodTSet (Crv.g.map (Int.castRingHom (ZMod p))) d₀).filter fun t ↦
    ∀ ℓ ∈ n.primeFactors, t ∈ spanPrimeSet ϕ₁ ϕ₂ hp₁ hp₂ hd₀ ℓ

@[simp]
lemma spanSquarefreeSet_one :
    spanSquarefreeSet ϕ₁ ϕ₂ hp₁ hp₂ hd₀ 1 =
      goodTSet (Crv.g.map (Int.castRingHom (ZMod p))) d₀ := by
  simp [spanSquarefreeSet, Nat.primeFactors_one]

lemma mem_spanSquarefreeSet_iff {n : ℕ} (hn : n ≠ 0) {t : ZMod p} :
    t ∈ spanSquarefreeSet ϕ₁ ϕ₂ hp₁ hp₂ hd₀ n ↔
      t ∈ goodTSet (Crv.g.map (Int.castRingHom (ZMod p))) d₀ ∧
        ∀ ℓ : ℕ, ℓ.Prime → ℓ ∣ n → t ∈ spanPrimeSet ϕ₁ ϕ₂ hp₁ hp₂ hd₀ ℓ := by
  simp only [spanSquarefreeSet, Finset.mem_filter, Nat.mem_primeFactors, ne_eq, hn,
    not_false_eq_true, and_true, and_imp]

end SpanSets

end GoodTAndSpanSets

section Remark36Section

lemma remark_3_6_sign_indep {E : EllipticModelℤ} {Crv : HyperellipticCurveData}
    (ϕ₁ ϕ₂ : OddMorphismData E Crv.g) {p : ℕ} [Fact p.Prime]
    (hp₁ : ϕ₁.HasGoodReductionAt p) (hp₂ : ϕ₂.HasGoodReductionAt p)
    {d₀ : ZMod p} (hd₀ : d₀ ≠ 0)
    (pt₁ pt₂ : HyperellipticAffinePoint (Crv.g.map (Int.castRingHom (ZMod p))) d₀)
    (ht : pt₁.t = pt₂.t) :
    (pt₂ = pt₁ ∨ pt₂ = pt₁.inv) ∧
    (haveI : (E.toWeierstrassCurve (ZMod p)).IsElliptic := E.isElliptic_zmod hp₁.elliptic_good
     haveI : (E.twistCurve d₀).IsElliptic := isElliptic_twist_of_isElliptic E hd₀
     AddSubgroup.zmultiples (evalPointZMod ϕ₁ hp₁ hd₀ pt₂) ⊔
       AddSubgroup.zmultiples (evalPointZMod ϕ₂ hp₂ hd₀ pt₂) =
     AddSubgroup.zmultiples (evalPointZMod ϕ₁ hp₁ hd₀ pt₁) ⊔
       AddSubgroup.zmultiples (evalPointZMod ϕ₂ hp₂ hd₀ pt₁)) ∧
    (∀ ℓ : ℕ,
      haveI : (E.toWeierstrassCurve (ZMod p)).IsElliptic := E.isElliptic_zmod hp₁.elliptic_good
      haveI : (E.twistCurve d₀).IsElliptic := isElliptic_twist_of_isElliptic E hd₀
      AddSubgroup.zmultiples (ellMulQuotMk _ ℓ (evalPointZMod ϕ₁ hp₁ hd₀ pt₂)) ⊔
        AddSubgroup.zmultiples (ellMulQuotMk _ ℓ (evalPointZMod ϕ₂ hp₂ hd₀ pt₂)) =
      AddSubgroup.zmultiples (ellMulQuotMk _ ℓ (evalPointZMod ϕ₁ hp₁ hd₀ pt₁)) ⊔
        AddSubgroup.zmultiples (ellMulQuotMk _ ℓ (evalPointZMod ϕ₂ hp₂ hd₀ pt₁))) := by
  have hw_sq : pt₂.w ^ 2 = pt₁.w ^ 2 :=
    mul_left_cancel₀ hd₀ (by rw [pt₂.eq, ← ht, pt₁.eq])
  have hpt : pt₂ = pt₁ ∨ pt₂ = pt₁.inv :=
    (sq_eq_sq_iff_eq_or_eq_neg.mp hw_sq).imp
      (fun h ↦ HyperellipticAffinePoint.ext ht.symm h)
      (fun h ↦ HyperellipticAffinePoint.ext ht.symm h)
  have : (E.toWeierstrassCurve (ZMod p)).IsElliptic := E.isElliptic_zmod hp₁.elliptic_good
  have : (E.twistCurve d₀).IsElliptic := isElliptic_twist_of_isElliptic E hd₀
  refine ⟨hpt, ?_, fun ℓ ↦ ?_⟩ <;> rcases hpt with rfl | rfl <;> simp [evalPointZMod_inv]

lemma remark_3_6_partition (E : EllipticModelℤ) {p : ℕ} [hp_prime : Fact p.Prime]
    (hp3 : 3 ≤ p) (hpE : E.HasGoodReductionAt p) {d₀ : ZMod p} (hd₀ : d₀ ≠ 0) :
    haveI : (E.toWeierstrassCurve (ZMod p)).IsElliptic := E.isElliptic_zmod hpE
    haveI : (E.twistCurve d₀).IsElliptic := isElliptic_twist_of_isElliptic E hd₀
    let G := (E.twistCurve d₀).toAffine.Point
    haveI : Finite G := finite_point_of_finite _
    (∀ ℓ : ℕ, (hℓ : ℓ.Prime) → ℓ ∣ Nat.card G →
      haveI : Fact ℓ.Prime := ⟨hℓ⟩
      Module.finrank (ZMod ℓ) (ellMulQuot G ℓ) = 1 ∨
        Module.finrank (ZMod ℓ) (ellMulQuot G ℓ) = 2) ∧
    Disjoint (primeSetP1 G) (primeSetP2 G) ∧
    primeSetP1 G ∪ primeSetP2 G = (Nat.card G).primeFactors := by
  have : (E.toWeierstrassCurve (ZMod p)).IsElliptic := E.isElliptic_zmod hpE
  have : (E.twistCurve d₀).IsElliptic := isElliptic_twist_of_isElliptic E hd₀
  let G := (E.twistCurve d₀).toAffine.Point
  have : Finite G := finite_point_of_finite _
  obtain ⟨n₁, n₂, hn₁, hdvd₁₂, ⟨e⟩⟩ := elliptic_zmod_structure hp3 (E.twistCurve d₀)
  have hdim : ∀ ℓ : ℕ, (hℓ : ℓ.Prime) → ℓ ∣ Nat.card G →
      haveI : Fact ℓ.Prime := ⟨hℓ⟩
      Module.finrank (ZMod ℓ) (ellMulQuot G ℓ) = 1 ∨
        Module.finrank (ZMod ℓ) (ellMulQuot G ℓ) = 2 := fun ℓ hℓ hdvd ↦ by
    have hstruct := ellMulQuot_finrank_of_structure hn₁ hdvd₁₂ e hℓ hdvd
    by_cases h1 : ℓ ∣ n₁ <;> [exact .inr (hstruct.2 h1); exact .inl (hstruct.1 h1)]
  refine ⟨hdim, Finset.disjoint_left.mpr fun ℓ h1 h2 ↦ ?_, ?_⟩
  · obtain ⟨_, _, hm1⟩ := mem_primeSetP1_iff.mp h1
    obtain ⟨_, _, hm2⟩ := mem_primeSetP2_iff.mp h2
    rw [hm2] at hm1; omega
  · ext ℓ
    simp only [Finset.mem_union, mem_primeSetP1_iff, mem_primeSetP2_iff, Nat.mem_primeFactors,
      ne_eq, Nat.card_pos.ne', not_false_eq_true, and_true]
    exact ⟨by rintro (⟨hℓ, hd, _⟩ | ⟨hℓ, hd, _⟩) <;> exact ⟨hℓ, hd⟩,
      fun ⟨hℓ, hd⟩ ↦ (hdim ℓ hℓ hd).imp (fun h ↦ ⟨hℓ, hd, h⟩) (fun h ↦ ⟨hℓ, hd, h⟩)⟩

/-- **Remark 3.6**: Combines sign independence of `w_t` on spanning conditions and the
partition of prime divisors of `#G` into `P_1` (`dim = 1`) and `P_2` (`dim = 2`). -/
theorem remark_3_6 {E : EllipticModelℤ} {Crv : HyperellipticCurveData}
    (ϕ₁ ϕ₂ : OddMorphismData E Crv.g) {p : ℕ} [Fact p.Prime] (hp3 : 3 ≤ p)
    (hp₁ : ϕ₁.HasGoodReductionAt p) (hp₂ : ϕ₂.HasGoodReductionAt p)
    {d₀ : ZMod p} (hd₀ : d₀ ≠ 0) :
    (∀ (pt₁ pt₂ : HyperellipticAffinePoint (Crv.g.map (Int.castRingHom (ZMod p))) d₀),
      pt₁.t = pt₂.t → ∀ ℓ : ℕ,
      haveI : (E.toWeierstrassCurve (ZMod p)).IsElliptic := E.isElliptic_zmod hp₁.elliptic_good
      haveI : (E.twistCurve d₀).IsElliptic := isElliptic_twist_of_isElliptic E hd₀
      AddSubgroup.zmultiples (ellMulQuotMk _ ℓ (evalPointZMod ϕ₁ hp₁ hd₀ pt₂)) ⊔
        AddSubgroup.zmultiples (ellMulQuotMk _ ℓ (evalPointZMod ϕ₂ hp₂ hd₀ pt₂)) =
      AddSubgroup.zmultiples (ellMulQuotMk _ ℓ (evalPointZMod ϕ₁ hp₁ hd₀ pt₁)) ⊔
        AddSubgroup.zmultiples (ellMulQuotMk _ ℓ (evalPointZMod ϕ₂ hp₂ hd₀ pt₁))) ∧
    (haveI : (E.toWeierstrassCurve (ZMod p)).IsElliptic := E.isElliptic_zmod hp₁.elliptic_good
     haveI : (E.twistCurve d₀).IsElliptic := isElliptic_twist_of_isElliptic E hd₀
     let G := (E.twistCurve d₀).toAffine.Point
     haveI : Finite G := finite_point_of_finite _
     Disjoint (primeSetP1 G) (primeSetP2 G) ∧
       primeSetP1 G ∪ primeSetP2 G = (Nat.card G).primeFactors) :=
  ⟨fun pt₁ pt₂ ht ℓ ↦ (remark_3_6_sign_indep ϕ₁ ϕ₂ hp₁ hp₂ hd₀ pt₁ pt₂ ht).2.2 ℓ,
   (remark_3_6_partition E hp3 hp₁.elliptic_good hd₀).2⟩

end Remark36Section

section Lemma37Section

private lemma finite_hyperellipticAffinePoint {p : ℕ} [Fact p.Prime]
    (gK : Polynomial (ZMod p)) (d₀ : ZMod p) :
    Finite (HyperellipticAffinePoint gK d₀) :=
  Finite.of_equiv _ (HyperellipticAffinePoint.equivProd gK d₀).symm

/-- At most two elements of a field have a given square. -/
lemma card_sq_eq_le_two {K : Type*} [Field K] (c : K) :
    Nat.card { b : K // b ^ 2 = c } ≤ 2 := by
  classical
  by_cases hne : Nonempty { b : K // b ^ 2 = c }
  · obtain ⟨⟨b₀, hb₀⟩⟩ := hne
    have hf : Function.Injective (fun x : { b : K // b ^ 2 = c } ↦ decide (x.1 = b₀)) := by
      intro ⟨x, hx⟩ ⟨y, hy⟩ h
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp (hx.trans hb₀.symm) with rfl | rfl <;>
        rcases sq_eq_sq_iff_eq_or_eq_neg.mp (hy.trans hb₀.symm) with rfl | rfl <;>
        simp_all
    simpa [Nat.card_eq_fintype_card] using Nat.card_le_card_of_injective _ hf
  · have : IsEmpty { b : K // b ^ 2 = c } := not_nonempty_iff.mp hne
    simp

section Lemma37FixedPrime

variable {Crv : HyperellipticCurveData} {p : ℕ} [Fact p.Prime]
  (hp : Crv.HasGoodReductionAt p) {d₀ : ZMod p} (hd₀ : d₀ ≠ 0)
include hp hd₀

private lemma card_hyperellipticAffinePoint_bounds :
    let gK := Crv.g.map (Int.castRingHom (ZMod p))
    2 * (goodTSet gK d₀).card ≤ Nat.card (HyperellipticAffinePoint gK d₀) ∧
    Nat.card (HyperellipticAffinePoint gK d₀) ≤ 2 * (goodTSet gK d₀).card + 2 * Crv.genus + 2 := by
  let gK := Crv.g.map (Int.castRingHom (ZMod p))
  have : Finite (HyperellipticAffinePoint gK d₀) := finite_hyperellipticAffinePoint gK d₀
  have hsum : Nat.card (HyperellipticAffinePoint gK d₀) =
      Nat.card {pt : HyperellipticAffinePoint gK d₀ // pt.w = 0} +
      Nat.card {pt : HyperellipticAffinePoint gK d₀ // pt.w ≠ 0} := by
    rw [← Nat.card_congr (Equiv.sumCompl (fun pt : HyperellipticAffinePoint gK d₀ ↦ pt.w = 0)),
      Nat.card_sum]
  have hne : ∀ {t} (ht : t ∈ goodTSet gK d₀), -chosenW gK d₀ ht ≠ chosenW gK d₀ ht := fun ht h ↦
    (mul_eq_zero.mp (by linear_combination -h : (2 : ZMod p) * chosenW gK d₀ ht = 0)).elim
      hp.two_ne_zero (chosenW_ne_zero gK d₀ ht)
  have hnz : {pt : HyperellipticAffinePoint gK d₀ // pt.w ≠ 0} ≃ (goodTSet gK d₀) × Bool :=
    { toFun := fun ⟨pt, hpt⟩ ↦
        have ht := mem_goodTSet_iff.mpr ⟨pt.w, hpt, pt.eq⟩
        (⟨pt.t, ht⟩, decide (pt.w = chosenW gK d₀ ht))
      invFun := fun ⟨⟨t, ht⟩, b⟩ ↦
        ⟨⟨t, if b then chosenW gK d₀ ht else -chosenW gK d₀ ht, by cases b <;> simp [chosenW_eq]⟩,
          by cases b <;> simp [chosenW_ne_zero]⟩
      left_inv := fun ⟨pt, hpt⟩ ↦ by
        have ht := mem_goodTSet_iff.mpr ⟨pt.w, hpt, pt.eq⟩
        have hsq : pt.w ^ 2 = (chosenW gK d₀ ht) ^ 2 :=
          mul_left_cancel₀ hd₀ (pt.eq.trans (chosenW_eq gK d₀ ht).symm)
        apply Subtype.ext; dsimp only; refine HyperellipticAffinePoint.ext rfl ?_
        by_cases hw : pt.w = chosenW gK d₀ ht
        · simp [hw]
        · have hneg := (sq_eq_sq_iff_eq_or_eq_neg.mp hsq).resolve_left hw
          simp [hneg, hne]
      right_inv := fun ⟨⟨t, ht⟩, b⟩ ↦ by
        cases b
        · simp [hne]
        · simp }
  have hcard_nz : Nat.card {pt : HyperellipticAffinePoint gK d₀ // pt.w ≠ 0} =
      2 * (goodTSet gK d₀).card := by
    rw [Nat.card_congr hnz, Nat.card_eq_fintype_card, Fintype.card_prod, Fintype.card_coe,
      Fintype.card_bool, mul_comm]
  have hgK_ne : gK ≠ 0 := fun h0 ↦ by
    have hpos := hp.deg_pos_zmod; change 0 < gK.natDegree at hpos; simp [h0] at hpos
  have hcard_z : Nat.card {pt : HyperellipticAffinePoint gK d₀ // pt.w = 0} ≤ 2 * Crv.genus + 2 := by
    let f : {pt : HyperellipticAffinePoint gK d₀ // pt.w = 0} → gK.roots.toFinset :=
      fun ⟨pt, hpt⟩ ↦ ⟨pt.t, Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hgK_ne).mpr (by
        simpa [hpt] using pt.eq.symm))⟩
    have hf : Function.Injective f := fun ⟨_, hp₁⟩ ⟨_, hp₂⟩ h ↦
      Subtype.ext (HyperellipticAffinePoint.ext (congrArg Subtype.val h) (hp₁.trans hp₂.symm))
    have hle := Nat.card_le_card_of_injective f hf
    rw [Nat.card_eq_fintype_card (α := ↥gK.roots.toFinset), Fintype.card_coe] at hle
    have hdeg_le : gK.natDegree ≤ 2 * Crv.genus + 2 := by
      change (Crv.polyK (ZMod p)).natDegree ≤ _
      rw [hp.natDegree_polyK_zmod]; rcases Crv.deg_range with h | h <;> omega
    exact hle.trans ((Multiset.toFinset_card_le _).trans ((Polynomial.card_roots' gK).trans hdeg_le))
  dsimp only [gK] at hsum hcard_nz hcard_z ⊢
  omega

lemma cardDegOnePlaces_hyperelliptic_bounds :
    let gK := Crv.g.map (Int.castRingHom (ZMod p))
    haveI : Fact (Irreducible (twistCurvePoly (ZMod p) gK d₀)) := twistCurvePoly_fact_irred_zmod hp hd₀
    2 * (goodTSet gK d₀).card ≤ cardDegOnePlaces (ZMod p) (HyperellipticField (ZMod p) gK d₀) ∧
    cardDegOnePlaces (ZMod p) (HyperellipticField (ZMod p) gK d₀) ≤
      2 * (goodTSet gK d₀).card + 2 * Crv.genus + 4 := by
  dsimp only
  let gK := Crv.g.map (Int.castRingHom (ZMod p))
  have : Fact (Irreducible (twistCurvePoly (ZMod p) gK d₀)) := twistCurvePoly_fact_irred_zmod hp hd₀
  let f := Polynomial.C d₀ * gK
  have hf_sq : Squarefree f := squarefree_C_mul hp.2.2.2 hd₀
  have hf_deg : 0 < f.natDegree := (Polynomial.natDegree_C_mul hd₀).symm ▸ hp.deg_pos_zmod
  have hgen := HyperellipticField.adjoin_genW_eq_top (K := ZMod p) (gK := gK) (d := d₀)
  have hy := HyperellipticField.genW_sq_eq_C_mul (K := ZMod p) (gK := gK) (d := d₀)
  have heq_aff : Nat.card {q : ZMod p × ZMod p // q.2 ^ 2 = f.eval q.1} =
      Nat.card (HyperellipticAffinePoint gK d₀) :=
    (Nat.card_congr ((HyperellipticAffinePoint.equivSqProd gK hd₀).trans
      (Equiv.subtypeEquivRight fun q ↦ by simp [f]))).symm
  have hbounds := card_hyperellipticAffinePoint_bounds hp hd₀
  dsimp only [gK] at hbounds ⊢
  rcases Nat.even_or_odd f.natDegree with heven | hodd
  · rw [cardDegOnePlaces_sq_eq_even hp.two_ne_zero hf_sq hf_deg heven hgen hy, heq_aff]
    have hinf := card_sq_eq_le_two f.leadingCoeff
    dsimp only [gK]; omega
  · rw [cardDegOnePlaces_sq_eq_odd hp.two_ne_zero hf_sq hf_deg hodd hgen hy, heq_aff]
    dsimp only [gK]; omega

private lemma hasse_weil_hyperelliptic
    [Fact (Irreducible (twistCurvePoly (ZMod p) (Crv.polyK (ZMod p)) d₀))] :
    |(cardDegOnePlaces (ZMod p) (HyperellipticField (ZMod p) (Crv.polyK (ZMod p)) d₀) : ℝ) -
      ((p : ℝ) + 1)| ≤ 2 * (Crv.genus : ℝ) * Real.sqrt p := by
  have hhw := Kummer.hasse_weil_bound
    (HyperellipticField.isFunctionField (K := ZMod p) (gK := Crv.polyK (ZMod p)) (d := d₀))
    (HyperellipticField.isIntegrallyClosedIn hp.two_ne_zero hp.2.2.2 hp.deg_pos_zmod hd₀)
  rwa [HyperellipticField.genus_eq_curve_genus Crv hp.two_ne_zero hp.2.2.2
    hp.natDegree_polyK_zmod hd₀, Nat.card_zmod] at hhw

lemma lemma_3_7_two_mul_ge :
    (p : ℝ) - 2 * (Crv.genus : ℝ) * Real.sqrt p - 2 * (Crv.genus : ℝ) - 3 ≤
      2 * ((goodTSet (Crv.g.map (Int.castRingHom (ZMod p))) d₀).card : ℝ) := by
  have : Fact (Irreducible (twistCurvePoly (ZMod p) (Crv.polyK (ZMod p)) d₀)) :=
    twistCurvePoly_fact_irred_zmod hp hd₀
  have hlo := (abs_sub_le_iff.mp (hasse_weil_hyperelliptic hp hd₀)).2
  have hbR : (cardDegOnePlaces (ZMod p)
      (HyperellipticField (ZMod p) (Crv.polyK (ZMod p)) d₀) : ℝ) ≤
      2 * ((goodTSet (Crv.g.map (Int.castRingHom (ZMod p))) d₀).card : ℝ) +
        2 * (Crv.genus : ℝ) + 4 := by
    exact_mod_cast (cardDegOnePlaces_hyperelliptic_bounds hp hd₀).2
  linarith

lemma lemma_3_7_explicit :
    |((goodTSet (Crv.g.map (Int.castRingHom (ZMod p))) d₀).card : ℝ) - (p : ℝ) / 2| ≤
      (Crv.genus : ℝ) * Real.sqrt p + (Crv.genus : ℝ) + 3 / 2 := by
  have : Fact (Irreducible (twistCurvePoly (ZMod p) (Crv.polyK (ZMod p)) d₀)) :=
    twistCurvePoly_fact_irred_zmod hp hd₀
  have hhi := (abs_sub_le_iff.mp (hasse_weil_hyperelliptic hp hd₀)).1
  have hb1 : 2 * ((goodTSet (Crv.g.map (Int.castRingHom (ZMod p))) d₀).card : ℝ) ≤
      (cardDegOnePlaces (ZMod p)
        (HyperellipticField (ZMod p) (Crv.polyK (ZMod p)) d₀) : ℝ) := by
    exact_mod_cast (cardDegOnePlaces_hyperelliptic_bounds hp hd₀).1
  have hge := lemma_3_7_two_mul_ge hp hd₀
  rw [abs_sub_le_iff]; constructor <;> linarith

end Lemma37FixedPrime

/-- **Lemma 3.7**: `#A = p/2 + O(√p)`, with implied constant depending only on `Crv.genus` and
independent of `p` and `d₀`. -/
theorem lemma_3_7 (Crv : HyperellipticCurveData) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (p : ℕ) [Fact p.Prime], Crv.HasGoodReductionAt p → ∀ (d₀ : ZMod p), d₀ ≠ 0 →
        |((goodTSet (Crv.g.map (Int.castRingHom (ZMod p))) d₀).card : ℝ) - (p : ℝ) / 2| ≤
          C * Real.sqrt p := by
  refine ⟨2 * (Crv.genus : ℝ) + 3 / 2, by positivity, fun p _ hp d₀ hd₀ ↦ ?_⟩
  have h1 : (1 : ℝ) ≤ Real.sqrt p := by
    have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).one_le
    simpa [Real.sqrt_one] using Real.sqrt_le_sqrt hp1
  have hexp := lemma_3_7_explicit hp hd₀
  have hg : (0 : ℝ) ≤ (Crv.genus : ℝ) := by positivity
  nlinarith

end Lemma37Section

section Lemma38Section

private lemma addSubgroup_zmultiples_eq_top_of_ne_zero_of_prime_card {G : Type*}
    [AddCommGroup G] [Finite G] {p : ℕ} [hp : Fact p.Prime] (hcard : Nat.card G = p)
    {x : G} (hx : x ≠ 0) :
    AddSubgroup.zmultiples x = ⊤ := by
  let H := AddSubgroup.zmultiples x
  have hdvd : Nat.card H ∣ p := ⟨H.index, by rw [H.card_mul_index, hcard]⟩
  have : Nontrivial H := ⟨⟨0, ⟨x, AddSubgroup.mem_zmultiples x⟩,
    fun h ↦ hx (congrArg Subtype.val h).symm⟩⟩
  have h1lt : 1 < Nat.card H := Finite.one_lt_card
  rcases hp.out.eq_one_or_self_of_dvd (Nat.card H) hdvd with h1 | hp_eq
  · omega
  · exact AddSubgroup.index_eq_one.mp (by
      have hmul := H.card_mul_index
      have hp_pos := hp.out.pos
      nlinarith)

private lemma card_bad_eval_zero_le {E : EllipticModelℤ} {Crv : HyperellipticCurveData}
    (ϕ : OddMorphismData E Crv.g) {p : ℕ} [Fact p.Prime]
    (hp : ϕ.HasGoodReductionAt p) {d₀ : ZMod p} (hd₀ : d₀ ≠ 0) :
    haveI : (E.toWeierstrassCurve (ZMod p)).IsElliptic := E.isElliptic_zmod hp.elliptic_good
    haveI : (E.twistCurve d₀).IsElliptic := isElliptic_twist_of_isElliptic E hd₀
    let gK := Crv.g.map (Int.castRingHom (ZMod p))
    let A := goodTSet gK d₀
    (A.filter fun t ↦ ∃ ht : t ∈ A, evalPointZMod ϕ hp hd₀ (chosenPoint gK d₀ ht) = 0).card ≤
      oddMorphismDeg ϕ := by
  have : (E.toWeierstrassCurve (ZMod p)).IsElliptic := E.isElliptic_zmod hp.elliptic_good
  have : (E.twistCurve d₀).IsElliptic := isElliptic_twist_of_isElliptic E hd₀
  let gK := Crv.g.map (Int.castRingHom (ZMod p))
  let A := goodTSet gK d₀
  let bad := A.filter fun t ↦ ∃ ht : t ∈ A, evalPointZMod ϕ hp hd₀ (chosenPoint gK d₀ ht) = 0
  have : Fact (Irreducible (twistCurvePoly (ZMod p) gK d₀)) :=
    twistCurvePoly_fact_irred_zmod hp.curve_good hd₀
  have hfib : {pt : HyperellipticAffinePoint gK d₀ | evalPointZMod ϕ hp hd₀ pt = 0}.ncard ≤
      oddMorphismDeg ϕ := by
    have h := (lemma_3_1.{0} ϕ hp).2.2 d₀ hd₀ 0
    convert h using 2; ext pt
    rw [Set.mem_ofPred_eq, Set.mem_ofPred_eq, evalPointZMod_eq_evalPoint]
  have : Finite (HyperellipticAffinePoint gK d₀) := finite_hyperellipticAffinePoint gK d₀
  let S : Set (HyperellipticAffinePoint gK d₀) := {pt | evalPointZMod ϕ hp hd₀ pt = 0}
  let f : ↥bad → S := fun ⟨t, ht_bad⟩ ↦
    ⟨chosenPoint gK d₀ (Finset.mem_filter.mp ht_bad).1,
      (Finset.mem_filter.mp ht_bad).2.choose_spec⟩
  have hf : Function.Injective f := fun ⟨_, _⟩ ⟨_, _⟩ h ↦
    Subtype.ext (congrArg (fun x : S ↦ x.1.t) h)
  have hle := Nat.card_le_card_of_injective f hf
  rw [Nat.card_eq_fintype_card, Fintype.card_coe, Nat.card_coe_set_eq] at hle
  exact hle.trans hfib

section Lemma38TwoMorphisms

variable {E : EllipticModelℤ} {Crv : HyperellipticCurveData}
  (ϕ₁ ϕ₂ : OddMorphismData E Crv.g) {p : ℕ} [Fact p.Prime]
  (hp₁ : ϕ₁.HasGoodReductionAt p) (hp₂ : ϕ₂.HasGoodReductionAt p)
  {d₀ : ZMod p} (hd₀ : d₀ ≠ 0)
  (hcard :
    haveI : (E.toWeierstrassCurve (ZMod p)).IsElliptic := E.isElliptic_zmod hp₁.elliptic_good
    haveI : (E.twistCurve d₀).IsElliptic := isElliptic_twist_of_isElliptic E hd₀
    Nat.card (E.twistCurve d₀).toAffine.Point = p)
include hcard

/-- **Lemma 3.8**: If `#E_{d₀}(𝔽_p) = p`, then outside a subset of `A` of size at most
`deg ϕ₁ + deg ϕ₂`, both `ϕ₁(c_t)` and `ϕ₂(c_t)` generate `E_{d₀}(𝔽_p)`. -/
theorem lemma_3_8 :
    ∃ bad ⊆ goodTSet (Crv.g.map (Int.castRingHom (ZMod p))) d₀,
      bad.card ≤ oddMorphismDeg ϕ₁ + oddMorphismDeg ϕ₂ ∧
      ∀ (t : ZMod p) (ht : t ∈ goodTSet (Crv.g.map (Int.castRingHom (ZMod p))) d₀),
        t ∉ bad →
        haveI : (E.toWeierstrassCurve (ZMod p)).IsElliptic := E.isElliptic_zmod hp₁.elliptic_good
        haveI : (E.twistCurve d₀).IsElliptic := isElliptic_twist_of_isElliptic E hd₀
        let ct := chosenPoint (Crv.g.map (Int.castRingHom (ZMod p))) d₀ ht
        AddSubgroup.zmultiples (evalPointZMod ϕ₁ hp₁ hd₀ ct) = ⊤ ∧
        AddSubgroup.zmultiples (evalPointZMod ϕ₂ hp₂ hd₀ ct) = ⊤ := by
  have : (E.toWeierstrassCurve (ZMod p)).IsElliptic := E.isElliptic_zmod hp₁.elliptic_good
  have : (E.twistCurve d₀).IsElliptic := isElliptic_twist_of_isElliptic E hd₀
  let gK := Crv.g.map (Int.castRingHom (ZMod p))
  let A := goodTSet gK d₀
  let bad₁ := A.filter fun t ↦ ∃ ht : t ∈ A, evalPointZMod ϕ₁ hp₁ hd₀ (chosenPoint gK d₀ ht) = 0
  let bad₂ := A.filter fun t ↦ ∃ ht : t ∈ A, evalPointZMod ϕ₂ hp₂ hd₀ (chosenPoint gK d₀ ht) = 0
  refine ⟨bad₁ ∪ bad₂, Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _),
    (Finset.card_union_le bad₁ bad₂).trans
      (Nat.add_le_add (card_bad_eval_zero_le ϕ₁ hp₁ hd₀) (card_bad_eval_zero_le ϕ₂ hp₂ hd₀)),
    fun t ht hnot ↦ ?_⟩
  have hne₁ : evalPointZMod ϕ₁ hp₁ hd₀ (chosenPoint gK d₀ ht) ≠ 0 :=
    fun h0 ↦ hnot (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨ht, ht, h0⟩))
  have hne₂ : evalPointZMod ϕ₂ hp₂ hd₀ (chosenPoint gK d₀ ht) ≠ 0 :=
    fun h0 ↦ hnot (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨ht, ht, h0⟩))
  have : Finite (E.twistCurve d₀).toAffine.Point := finite_point_of_finite _
  exact ⟨addSubgroup_zmultiples_eq_top_of_ne_zero_of_prime_card hcard hne₁,
    addSubgroup_zmultiples_eq_top_of_ne_zero_of_prime_card hcard hne₂⟩

/-- **Lemma 3.8 (explicit threshold)**: if `#E_{d₀}(𝔽_p) = p` and
`p - 2 g_C √p - 2 g_C - 3 > 2 (deg ϕ₁ + deg ϕ₂)`, then the finite-field generation problem
has a solution `c_t = (t, w_t)` where each `ϕᵢ(c_t)` generates `E_{d₀}(𝔽_p)`. -/
theorem lemma_3_8_threshold
    (hthresh : (p : ℝ) - 2 * (Crv.genus : ℝ) * Real.sqrt p - 2 * (Crv.genus : ℝ) - 3 >
      2 * ((oddMorphismDeg ϕ₁ : ℝ) + (oddMorphismDeg ϕ₂ : ℝ))) :
    ∃ (t : ZMod p) (ht : t ∈ goodTSet (Crv.g.map (Int.castRingHom (ZMod p))) d₀),
      haveI : (E.toWeierstrassCurve (ZMod p)).IsElliptic := E.isElliptic_zmod hp₁.elliptic_good
      haveI : (E.twistCurve d₀).IsElliptic := isElliptic_twist_of_isElliptic E hd₀
      let ct := chosenPoint (Crv.g.map (Int.castRingHom (ZMod p))) d₀ ht
      AddSubgroup.zmultiples (evalPointZMod ϕ₁ hp₁ hd₀ ct) = ⊤ ∧
      AddSubgroup.zmultiples (evalPointZMod ϕ₂ hp₂ hd₀ ct) = ⊤ ∧
      AddSubgroup.zmultiples (evalPointZMod ϕ₁ hp₁ hd₀ ct) ⊔
        AddSubgroup.zmultiples (evalPointZMod ϕ₂ hp₂ hd₀ ct) = ⊤ := by
  obtain ⟨bad, _, hbad_card, hgen⟩ := lemma_3_8 ϕ₁ ϕ₂ hp₁ hp₂ hd₀ hcard
  have hge := lemma_3_7_two_mul_ge hp₁.curve_good hd₀
  have hbad_lt : bad.card < (goodTSet (Crv.g.map (Int.castRingHom (ZMod p))) d₀).card := by
    have hbadR : (bad.card : ℝ) ≤ (oddMorphismDeg ϕ₁ : ℝ) + (oddMorphismDeg ϕ₂ : ℝ) := by
      exact_mod_cast hbad_card
    have hltR : (bad.card : ℝ) < (goodTSet (Crv.g.map (Int.castRingHom (ZMod p))) d₀).card := by
      linarith
    exact_mod_cast hltR
  have hne : (goodTSet (Crv.g.map (Int.castRingHom (ZMod p))) d₀ \ bad).Nonempty :=
    Finset.sdiff_nonempty.mpr fun hsub ↦ absurd (Finset.card_le_card hsub) (by omega)
  obtain ⟨t, ht_sdiff⟩ := hne
  obtain ⟨htA, hnot⟩ := Finset.mem_sdiff.mp ht_sdiff
  obtain ⟨h1, h2⟩ := hgen t htA hnot
  have : (E.toWeierstrassCurve (ZMod p)).IsElliptic := E.isElliptic_zmod hp₁.elliptic_good
  have : (E.twistCurve d₀).IsElliptic := isElliptic_twist_of_isElliptic E hd₀
  exact ⟨t, htA, h1, h2, by rw [h1, top_sup_eq]⟩

end Lemma38TwoMorphisms

end Lemma38Section

section Lemma39Section

private lemma ellMulSubgroup_ne_top_of_prime_dvd_card {Q : Type*} [AddCommGroup Q] [Finite Q]
    {ℓ : ℕ} (hℓ : ℓ.Prime) (hdvd : ℓ ∣ Nat.card Q) :
    ellMulSubgroup Q ℓ ≠ ⊤ := by
  classical
  obtain ⟨ι, hι, q, hq, eexp, ⟨eQ⟩⟩ := AddCommGroup.equiv_directSum_zmod_of_finite Q
  let : Fintype ι := hι
  let e_ds : DirectSum ι (fun i ↦ ZMod (q i ^ eexp i)) ≃+ (∀ i : ι, ZMod (q i ^ eexp i)) :=
    { toFun := fun x i ↦ x i
      invFun := DFinsupp.equivFunOnFintype.symm
      left_inv := fun x ↦ DFinsupp.equivFunOnFintype_symm_coe x
      right_inv := fun _ ↦ rfl
      map_add' := fun _ _ ↦ rfl }
  let e := eQ.trans e_ds
  have hne_mod : ∀ i : ι, NeZero (q i ^ eexp i) := fun i ↦ ⟨(pow_pos (hq i).pos _).ne'⟩
  have hcardQ : Nat.card Q = ∏ i : ι, q i ^ eexp i := by
    rw [Nat.card_congr e.toEquiv, Nat.card_eq_fintype_card, Fintype.card_pi]
    exact Finset.prod_congr rfl fun i _ ↦ ZMod.card _
  have hprod_dvd : ∀ s : Finset ι, ℓ ∣ ∏ i ∈ s, q i ^ eexp i → ∃ i ∈ s, ℓ ∣ q i ^ eexp i := fun s ↦ by
    induction s using Finset.induction_on with
    | empty => simp [hℓ.not_dvd_one]
    | @insert a s has ih =>
      rw [Finset.prod_insert has]; intro hs
      rcases hℓ.dvd_mul.mp hs with ha | hs'
      · exact ⟨a, Finset.mem_insert_self a s, ha⟩
      · obtain ⟨i, hi, hid⟩ := ih hs'; exact ⟨i, Finset.mem_insert_of_mem hi, hid⟩
  obtain ⟨i₀, _, hi₀_dvd⟩ := hprod_dvd Finset.univ (hcardQ ▸ hdvd)
  have he_pos : 0 < eexp i₀ := Nat.pos_of_ne_zero fun h0 ↦ by
    rw [h0, pow_zero] at hi₀_dvd; exact hℓ.not_dvd_one hi₀_dvd
  have hq_eq : q i₀ = ℓ := ((hq i₀).dvd_iff_eq hℓ.ne_one).mp (hℓ.dvd_of_dvd_pow hi₀_dvd)
  intro htop
  obtain ⟨w, hw⟩ := show e.symm (fun i ↦ if i = i₀ then 1 else 0) ∈ ellMulSubgroup Q ℓ from
    htop ▸ trivial
  have hew : ℓ • e w i₀ = 1 := by simpa [map_nsmul] using congrArg (fun x ↦ e x i₀) hw
  have : NeZero ℓ := ⟨hℓ.ne_zero⟩
  have hdvd_pow : ℓ ∣ q i₀ ^ eexp i₀ := by rw [hq_eq]; exact dvd_pow_self ℓ he_pos.ne'
  let φ := (ZMod.castHom hdvd_pow (ZMod ℓ)).toAddMonoidHom
  have hφ := congrArg φ hew
  rw [map_nsmul, nsmul_eq_mul, ZMod.natCast_self, zero_mul,
    show φ 1 = 1 from map_one (ZMod.castHom hdvd_pow (ZMod ℓ))] at hφ
  exact hℓ.not_dvd_one ((ZMod.natCast_eq_zero_iff 1 ℓ).mp ((Nat.cast_one (R := ZMod ℓ)).trans hφ.symm))

/-- A subgroup `H ≤ G` of a finite abelian group equals `⊤` iff its image in `V_ℓ = G / ℓG`
equals `⊤` for every prime `ℓ ∣ #G`. -/
theorem addSubgroup_eq_top_iff_quot_eq_top {G : Type*} [AddCommGroup G] [Finite G]
    (H : AddSubgroup G) :
    H = ⊤ ↔ ∀ ℓ : ℕ, ℓ.Prime → ℓ ∣ Nat.card G → H.map (ellMulQuotMk G ℓ) = ⊤ := by
  constructor
  · intro htop ℓ _ _
    rw [htop]
    exact AddSubgroup.map_top_of_surjective _ (ellMulQuotMk_surjective G ℓ)
  · intro hall
    by_contra hne
    have hidx_ne1 : H.index ≠ 1 := AddSubgroup.index_eq_one.not.mpr hne
    have hcardQ_eq : Nat.card (G ⧸ H) = H.index := H.index_eq_card.symm
    have hmul := H.card_mul_index
    have hpos : 0 < Nat.card G := Nat.card_pos
    have h1lt_Q : 1 < Nat.card (G ⧸ H) := by
      have : H.index ≠ 0 := fun h0 ↦ by rw [h0, mul_zero] at hmul; omega
      omega
    let ℓ := (Nat.card (G ⧸ H)).minFac
    have hℓ : ℓ.Prime := Nat.minFac_prime (by omega)
    have hℓ_Q : ℓ ∣ Nat.card (G ⧸ H) := Nat.minFac_dvd _
    have hℓ_G : ℓ ∣ Nat.card G := hℓ_Q.trans ⟨Nat.card H, by rw [hcardQ_eq, mul_comm, hmul]⟩
    obtain ⟨q₀, hq₀⟩ := SetLike.exists_notMem_of_ne_top _
      (ellMulSubgroup_ne_top_of_prime_dvd_card hℓ hℓ_Q)
    obtain ⟨g₀, hg₀⟩ := QuotientAddGroup.mk'_surjective H q₀
    obtain ⟨h, hh, hheq⟩ := AddSubgroup.mem_map.mp
      (show ellMulQuotMk G ℓ g₀ ∈ H.map (ellMulQuotMk G ℓ) by rw [hall ℓ hℓ hℓ_G]; trivial)
    obtain ⟨y, hy⟩ := (ellMulQuotMk_eq_zero_iff (g₀ - h)).mp (by rw [map_sub, hheq, sub_self])
    apply hq₀
    refine ⟨QuotientAddGroup.mk' H y, ?_⟩
    have hh0 : QuotientAddGroup.mk' H h = 0 := (QuotientAddGroup.eq_zero_iff h).mpr hh
    rw [← map_nsmul, hy, map_sub, hh0, sub_zero, hg₀]

section Lemma39FixedPoint

variable {E : EllipticModelℤ} {Crv : HyperellipticCurveData}
  (ϕ₁ ϕ₂ : OddMorphismData E Crv.g) {p : ℕ} [Fact p.Prime]
  (hp₁ : ϕ₁.HasGoodReductionAt p) (hp₂ : ϕ₂.HasGoodReductionAt p)
  {d₀ : ZMod p} (hd₀ : d₀ ≠ 0) {t : ZMod p}
  (ht : t ∈ goodTSet (Crv.g.map (Int.castRingHom (ZMod p))) d₀)

/-- **Lemma 3.9**: For `t ∈ A`, `ϕ₁(c_t)` and `ϕ₂(c_t)` generate `G = E_{d₀}(𝔽_p)` iff their
images span `V_ℓ = G / ℓG` for every prime `ℓ ∣ #G`. -/
theorem lemma_3_9 :
    haveI : (E.toWeierstrassCurve (ZMod p)).IsElliptic := E.isElliptic_zmod hp₁.elliptic_good
    haveI : (E.twistCurve d₀).IsElliptic := isElliptic_twist_of_isElliptic E hd₀
    let ct := chosenPoint (Crv.g.map (Int.castRingHom (ZMod p))) d₀ ht
    (AddSubgroup.zmultiples (evalPointZMod ϕ₁ hp₁ hd₀ ct) ⊔
      AddSubgroup.zmultiples (evalPointZMod ϕ₂ hp₂ hd₀ ct) = ⊤) ↔
      (∀ ℓ : ℕ, ℓ.Prime → ℓ ∣ Nat.card (E.twistCurve d₀).toAffine.Point →
        t ∈ spanPrimeSet ϕ₁ ϕ₂ hp₁ hp₂ hd₀ ℓ) := by
  dsimp only
  have : (E.toWeierstrassCurve (ZMod p)).IsElliptic := E.isElliptic_zmod hp₁.elliptic_good
  have : (E.twistCurve d₀).IsElliptic := isElliptic_twist_of_isElliptic E hd₀
  let G := (E.twistCurve d₀).toAffine.Point
  have : Finite G := finite_point_of_finite _
  let ct := chosenPoint (Crv.g.map (Int.castRingHom (ZMod p))) d₀ ht
  let H : AddSubgroup G :=
    AddSubgroup.zmultiples (evalPointZMod ϕ₁ hp₁ hd₀ ct) ⊔
      AddSubgroup.zmultiples (evalPointZMod ϕ₂ hp₂ hd₀ ct)
  rw [addSubgroup_eq_top_iff_quot_eq_top H]
  refine forall₃_congr fun ℓ _ _ ↦ ?_
  have hmap_eq : H.map (ellMulQuotMk G ℓ) =
      AddSubgroup.zmultiples (ellMulQuotMk G ℓ (evalPointZMod ϕ₁ hp₁ hd₀ ct)) ⊔
        AddSubgroup.zmultiples (ellMulQuotMk G ℓ (evalPointZMod ϕ₂ hp₂ hd₀ ct)) := by
    simp only [H, AddSubgroup.map_sup, AddSubgroup.zmultiples_eq_closure,
      AddMonoidHom.map_closure, Set.image_singleton]
  rw [hmap_eq, ← mem_spanPrimeSet_iff_of_mem ϕ₁ ϕ₂ hp₁ hp₂ hd₀ ℓ ht]

/-- **Lemma 3.9 (`A_{#G}` form)**: `t ∈ A` spans `G` iff `t ∈ spanSquarefreeSet ... (#G)`. -/
theorem lemma_3_9_spanSquarefree :
    haveI : (E.toWeierstrassCurve (ZMod p)).IsElliptic := E.isElliptic_zmod hp₁.elliptic_good
    haveI : (E.twistCurve d₀).IsElliptic := isElliptic_twist_of_isElliptic E hd₀
    let ct := chosenPoint (Crv.g.map (Int.castRingHom (ZMod p))) d₀ ht
    (AddSubgroup.zmultiples (evalPointZMod ϕ₁ hp₁ hd₀ ct) ⊔
      AddSubgroup.zmultiples (evalPointZMod ϕ₂ hp₂ hd₀ ct) = ⊤) ↔
      t ∈ spanSquarefreeSet ϕ₁ ϕ₂ hp₁ hp₂ hd₀ (Nat.card (E.twistCurve d₀).toAffine.Point) := by
  dsimp only
  have : (E.toWeierstrassCurve (ZMod p)).IsElliptic := E.isElliptic_zmod hp₁.elliptic_good
  have : (E.twistCurve d₀).IsElliptic := isElliptic_twist_of_isElliptic E hd₀
  have : Finite (E.twistCurve d₀).toAffine.Point := finite_point_of_finite _
  have h39 := lemma_3_9 ϕ₁ ϕ₂ hp₁ hp₂ hd₀ ht
  dsimp only at h39
  rw [h39, mem_spanSquarefreeSet_iff ϕ₁ ϕ₂ hp₁ hp₂ hd₀ Nat.card_pos.ne']
  exact ⟨fun h ↦ ⟨ht, h⟩, fun h ↦ h.2⟩

/-- **Lemma 3.9 (`𝔽_ℓ`-span form)**. -/
theorem lemma_3_9_module :
    haveI : (E.toWeierstrassCurve (ZMod p)).IsElliptic := E.isElliptic_zmod hp₁.elliptic_good
    haveI : (E.twistCurve d₀).IsElliptic := isElliptic_twist_of_isElliptic E hd₀
    let ct := chosenPoint (Crv.g.map (Int.castRingHom (ZMod p))) d₀ ht
    (AddSubgroup.zmultiples (evalPointZMod ϕ₁ hp₁ hd₀ ct) ⊔
      AddSubgroup.zmultiples (evalPointZMod ϕ₂ hp₂ hd₀ ct) = ⊤) ↔
      (∀ ℓ : ℕ, (hℓ : ℓ.Prime) → ℓ ∣ Nat.card (E.twistCurve d₀).toAffine.Point →
        haveI : NeZero ℓ := ⟨hℓ.ne_zero⟩
        Submodule.span (ZMod ℓ)
          ({ellMulQuotMk _ ℓ (evalPointZMod ϕ₁ hp₁ hd₀ ct),
            ellMulQuotMk _ ℓ (evalPointZMod ϕ₂ hp₂ hd₀ ct)} : Set _) = ⊤) := by
  dsimp only
  have : (E.toWeierstrassCurve (ZMod p)).IsElliptic := E.isElliptic_zmod hp₁.elliptic_good
  have : (E.twistCurve d₀).IsElliptic := isElliptic_twist_of_isElliptic E hd₀
  have h39 := lemma_3_9 ϕ₁ ϕ₂ hp₁ hp₂ hd₀ ht
  dsimp only at h39
  rw [h39]
  refine forall₃_congr fun ℓ hℓ _ ↦ ?_
  have : NeZero ℓ := ⟨hℓ.ne_zero⟩
  exact mem_spanPrimeSet_iff_module ϕ₁ ϕ₂ hp₁ hp₂ hd₀ ht

end Lemma39FixedPoint

end Lemma39Section

section LocalToDenseAndCRTBridges

section PadicUnit

variable {p : ℕ} [Fact p.Prime] (d : ℚ_[p]) (hd : d ≠ 0) (hdv : d.valuation = 0)

/-- View a `p`-adic unit `d : ℚ_[p]` (`d ≠ 0`, `d.valuation = 0`) as an element of `ℤ_[p]`. -/
noncomputable def padicUnitLift : ℤ_[p] :=
  ⟨d, by change ‖d‖ ≤ 1; rw [Padic.norm_eq_zpow_neg_valuation hd, hdv, neg_zero, zpow_zero]⟩

/-- Reduction modulo `p` of a `p`-adic unit `d : ℚ_[p]` (`d ≠ 0`, `d.valuation = 0`). -/
noncomputable def padicUnitMod : ZMod p :=
  PadicInt.toZMod (padicUnitLift d hd hdv)

lemma padicUnitMod_ne_zero : padicUnitMod d hd hdv ≠ 0 := by
  have hnorm1 : ‖((padicUnitLift d hd hdv : ℤ_[p]) : ℚ_[p])‖ = 1 := by
    change ‖d‖ = 1
    rw [Padic.norm_eq_zpow_neg_valuation hd, hdv, neg_zero, zpow_zero]
  rw [padicUnitMod, ne_eq, padicInt_toZMod_eq_zero_iff]
  exact not_not.mpr ((padicInt_isUnit_iff_norm_eq_one _).mpr hnorm1)

end PadicUnit

/-- **Single-prime bridge**: from `t ∈ A_{rad(#G)}` (with `ϕ₁` unramified at `c_t`, `7 ≤ p`,
`#E_{d₀}(𝔽_p) ≠ p`) to a congruence class `s₀ (mod p²)` such that every `s ≡ s₀ (mod p²)` yields
a global twist `D = g(s) ≠ 0` with `IsSquare (d / D)` and `IsPadicDenseTwist E p D`. -/
theorem prop_3_4_two_morphisms_of_spanSquarefree {E : EllipticModelℤ} {Crv : HyperellipticCurveData}
    (ϕ₁ ϕ₂ : OddMorphismData E Crv.g) {p : ℕ} [Fact p.Prime] (hp7 : 7 ≤ p)
    (hp₁ : ϕ₁.HasGoodReductionAt p) (hp₂ : ϕ₂.HasGoodReductionAt p)
    (d : ℚ_[p]) (hd : d ≠ 0) (hdv : d.valuation = 0)
    (t : ZMod p)
    (ht : t ∈ spanSquarefreeSet ϕ₁ ϕ₂ hp₁ hp₂ (padicUnitMod_ne_zero d hd hdv)
      (haveI : (E.toWeierstrassCurve (ZMod p)).IsElliptic := E.isElliptic_zmod hp₁.elliptic_good
       haveI : (E.twistCurve (padicUnitMod d hd hdv)).IsElliptic :=
         isElliptic_twist_of_isElliptic E (padicUnitMod_ne_zero d hd hdv)
       Nat.card (E.twistCurve (padicUnitMod d hd hdv)).toAffine.Point))
    (hunr : ϕ₁.IsUnramifiedAt hp₁ (padicUnitMod_ne_zero d hd hdv)
      (chosenPoint (Crv.g.map (Int.castRingHom (ZMod p))) (padicUnitMod d hd hdv)
        (Finset.mem_filter.mp ht).1))
    (hne :
      haveI : (E.toWeierstrassCurve (ZMod p)).IsElliptic := E.isElliptic_zmod hp₁.elliptic_good
      haveI : (E.twistCurve (padicUnitMod d hd hdv)).IsElliptic :=
        isElliptic_twist_of_isElliptic E (padicUnitMod_ne_zero d hd hdv)
      Nat.card (E.twistCurve (padicUnitMod d hd hdv)).toAffine.Point ≠ p) :
    ∃ s₀ : ℤ, (s₀ : ZMod p) = t ∧
      ∀ (s : ℤ), (p : ℤ) ^ 2 ∣ s - s₀ →
        let D : ℚ := ((Crv.g.eval s : ℤ) : ℚ)
        D ≠ 0 ∧ IsSquare (d / (D : ℚ_[p])) ∧ IsPadicDenseTwist E p D := by
  let d₀ := padicUnitMod d hd hdv
  have hd₀ : d₀ ≠ 0 := padicUnitMod_ne_zero d hd hdv
  have htA : t ∈ goodTSet (Crv.g.map (Int.castRingHom (ZMod p))) d₀ := (Finset.mem_filter.mp ht).1
  let ct := chosenPoint (Crv.g.map (Int.castRingHom (ZMod p))) d₀ htA
  have : (E.toWeierstrassCurve (ZMod p)).IsElliptic := E.isElliptic_zmod hp₁.elliptic_good
  have : (E.twistCurve d₀).IsElliptic := isElliptic_twist_of_isElliptic E hd₀
  have hgen := (lemma_3_9_spanSquarefree ϕ₁ ϕ₂ hp₁ hp₂ hd₀ htA).mpr ht
  obtain ⟨s₀, hs₀, hs⟩ := prop_3_4_two_morphisms_of_ne_prime ϕ₁ ϕ₂ hp7 hp₁ hp₂ hd₀ ct
    (chosenW_ne_zero _ _ htA) hunr hne hgen
  refine ⟨s₀, hs₀, fun s hs_dvd ↦ ?_⟩
  obtain ⟨hD0, hsq_all, hdense⟩ := hs s hs_dvd
  obtain ⟨u, hu⟩ := hsq_all (padicUnitLift d hd hdv) rfl
  refine ⟨hD0, ⟨u⁻¹, ?_⟩, hdense⟩
  change (((Crv.g.eval s : ℤ) : ℚ) : ℚ_[p]) / d = u * u at hu
  rw [← inv_div, hu, mul_inv_rev]

/-- **CRT congruence helper over a `Finset ℕ`**: for pairwise coprime positive moduli `m q`
(`q ∈ S`) and residues `a q : ℤ`, there exists `s₀ : ℤ` such that every `s` with
`(∏ q ∈ S, (m q : ℤ)) ∣ s - s₀` satisfies `(m q : ℤ) ∣ s - a q` for all `q ∈ S`. -/
theorem exists_int_modEq_finset (S : Finset ℕ) (m : ℕ → ℕ)
    (hm_pos : ∀ q ∈ S, 0 < m q)
    (hcop : ∀ p ∈ S, ∀ q ∈ S, p ≠ q → Nat.Coprime (m p) (m q))
    (a : ℕ → ℤ) :
    ∃ s₀ : ℤ, (∀ q ∈ S, (m q : ℤ) ∣ s₀ - a q) ∧
      ∀ s : ℤ, (∏ q ∈ S, (m q : ℤ)) ∣ s - s₀ → ∀ q ∈ S, (m q : ℤ) ∣ s - a q := by
  let L : List ℕ := S.toList
  have hpw : L.Pairwise (Function.onFun Nat.Coprime m) :=
    (List.nodup_iff_pairwise_ne.mp S.nodup_toList).imp_of_mem fun {p q} hp hq hne ↦
      hcop p (Finset.mem_toList.mp hp) q (Finset.mem_toList.mp hq) hne
  let aNat : ℕ → ℕ := fun q ↦ ((a q).emod (m q : ℤ)).toNat
  obtain ⟨k, hk⟩ := Nat.chineseRemainderOfList aNat m L hpw
  have h_s0 : ∀ q ∈ S, (m q : ℤ) ∣ (k : ℤ) - a q := by
    intro q hq
    have hdiv1 : (m q : ℤ) ∣ (k : ℤ) - (aNat q : ℤ) :=
      (Int.natCast_modEq_iff.mpr (hk q (Finset.mem_toList.mpr hq))).symm.dvd
    have hm_posZ : (0 : ℤ) < (m q : ℤ) := Int.natCast_pos.mpr (hm_pos q hq)
    have haNat_eq : (aNat q : ℤ) = a q % (m q : ℤ) :=
      Int.toNat_of_nonneg (Int.emod_nonneg _ hm_posZ.ne')
    have hdiv2 : (m q : ℤ) ∣ (aNat q : ℤ) - a q := by
      rw [haNat_eq, Int.emod_def]
      exact ⟨-(a q / (m q : ℤ)), by ring⟩
    simpa [sub_add_sub_cancel] using dvd_add hdiv1 hdiv2
  refine ⟨(k : ℤ), h_s0, fun s hs q hq ↦ ?_⟩
  simpa [sub_add_sub_cancel] using dvd_add ((Finset.dvd_prod_of_mem _ hq).trans hs) (h_s0 q hq)

/-- Specialized CRT congruence for distinct primes `p ∈ S` modulo `p²`. -/
theorem exists_int_congr_prime_sq_finset (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime)
    (a : ℕ → ℤ) :
    ∃ s₀ : ℤ, (∀ p ∈ S, (p : ℤ) ^ 2 ∣ s₀ - a p) ∧
      ∀ s : ℤ, (∏ p ∈ S, (p : ℤ) ^ 2) ∣ s - s₀ → ∀ p ∈ S, (p : ℤ) ^ 2 ∣ s - a p :=
  exists_int_modEq_finset S (fun p ↦ p ^ 2) (fun p hp ↦ pow_pos (hS p hp).pos 2)
    (fun p hp q hq hpq ↦ ((hS p hp).coprime_iff_not_dvd.mpr fun h ↦
      hpq (((hS q hq).dvd_iff_eq (hS p hp).ne_one).mp h).symm).pow 2 2) a

section CRTFinsetBridges

variable {E : EllipticModelℤ} {Crv : HyperellipticCurveData}
  (ϕ₁ ϕ₂ : OddMorphismData E Crv.g) (S : Finset ℕ)

/-- **`S`-set CRT local-to-dense bridge**: given a nonempty finite set `S` of primes `≥ 7` of good
reduction for `ϕ₁, ϕ₂`, unit twist classes `d p : ℚ_[p]` (`v_p(d p) = 0`), and finite-field
solutions `t p ∈ A_{rad(#G_p)}` at which `ϕ₁` is unramified and `#E_{d₀,p}(𝔽_p) ≠ p`, there exists
`s₀ : ℤ` congruent to `t p` mod `p` for all `p ∈ S` such that every `s ≡ s₀ (mod ∏_{p ∈ S} p²)`
produces a single global twist `D = g(s) ≠ 0` satisfying `IsSquare (d p / D)` and
`IsPadicDenseTwist E p D` simultaneously for every `p ∈ S`. -/
theorem prop_3_4_crt_finset (hS_ne : S.Nonempty)
    (hS : ∀ p ∈ S, Fact p.Prime)
    (hp7 : ∀ p ∈ S, 7 ≤ p)
    (hp₁ : ∀ p ∈ S, ϕ₁.HasGoodReductionAt p) (hp₂ : ∀ p ∈ S, ϕ₂.HasGoodReductionAt p) :
    haveI : ∀ p : S, Fact p.1.Prime := fun p ↦ hS p.1 p.2
    ∀ (d : ∀ p : S, ℚ_[p.1])
      (_hd : ∀ p : S, d p ≠ 0)
      (_hdv : ∀ p : S, (d p).valuation = 0)
      (t : ∀ p : S, ZMod p.1)
      (ht : ∀ p : S,
        t p ∈ spanSquarefreeSet ϕ₁ ϕ₂ (hp₁ p.1 p.2) (hp₂ p.1 p.2)
          (padicUnitMod_ne_zero (d p) (_hd p) (_hdv p))
          (haveI : (E.toWeierstrassCurve (ZMod p.1)).IsElliptic :=
             E.isElliptic_zmod (hp₁ p.1 p.2).elliptic_good
           haveI : (E.twistCurve (padicUnitMod (d p) (_hd p) (_hdv p))).IsElliptic :=
             isElliptic_twist_of_isElliptic E (padicUnitMod_ne_zero (d p) (_hd p) (_hdv p))
           Nat.card (E.twistCurve (padicUnitMod (d p) (_hd p) (_hdv p))).toAffine.Point)),
      (∀ p : S, ϕ₁.IsUnramifiedAt (hp₁ p.1 p.2) (padicUnitMod_ne_zero (d p) (_hd p) (_hdv p))
        (chosenPoint (Crv.g.map (Int.castRingHom (ZMod p.1)))
          (padicUnitMod (d p) (_hd p) (_hdv p)) (Finset.mem_filter.mp (ht p)).1)) →
      (∀ p : S,
        haveI : (E.toWeierstrassCurve (ZMod p.1)).IsElliptic :=
          E.isElliptic_zmod (hp₁ p.1 p.2).elliptic_good
        haveI : (E.twistCurve (padicUnitMod (d p) (_hd p) (_hdv p))).IsElliptic :=
          isElliptic_twist_of_isElliptic E (padicUnitMod_ne_zero (d p) (_hd p) (_hdv p))
        Nat.card (E.twistCurve (padicUnitMod (d p) (_hd p) (_hdv p))).toAffine.Point ≠ p.1) →
      ∃ s₀ : ℤ,
        (∀ (p : S), (s₀ : ZMod p.1) = t p) ∧
        ∀ (s : ℤ), (∏ q ∈ S, (q : ℤ) ^ 2) ∣ s - s₀ →
          let D : ℚ := ((Crv.g.eval s : ℤ) : ℚ)
          D ≠ 0 ∧ ∀ (p : S), IsSquare (d p / (D : ℚ_[p.1])) ∧ IsPadicDenseTwist E p.1 D := by
  intro d hd hdv t ht hunr hne
  have : ∀ p : S, Fact p.1.Prime := fun p ↦ hS p.1 p.2
  classical
  have hsingle : ∀ p : S, ∃ s_p : ℤ, (s_p : ZMod p.1) = t p ∧
      ∀ s : ℤ, (p.1 : ℤ) ^ 2 ∣ s - s_p →
        let D : ℚ := ((Crv.g.eval s : ℤ) : ℚ)
        D ≠ 0 ∧ IsSquare (d p / (D : ℚ_[p.1])) ∧ IsPadicDenseTwist E p.1 D := fun p ↦
    prop_3_4_two_morphisms_of_spanSquarefree ϕ₁ ϕ₂ (hp7 p.1 p.2) (hp₁ p.1 p.2)
      (hp₂ p.1 p.2) (d p) (hd p) (hdv p) (t p) (ht p) (hunr p) (hne p)
  choose sp hsp_zmod hsp_prop using hsingle
  let a : ℕ → ℤ := fun q ↦ if hq : q ∈ S then sp ⟨q, hq⟩ else 0
  obtain ⟨s₀, hs₀_mod, hs₀_all⟩ :=
    exists_int_congr_prime_sq_finset S (fun q hq ↦ (hS q hq).out) a
  refine ⟨s₀, fun p ↦ ?_, fun s hs_dvd ↦ ?_⟩
  · have hdvd1 : (p.1 : ℤ) ∣ s₀ - sp p :=
      dvd_trans ⟨(p.1 : ℤ), sq _⟩ (by simpa [a, p.2] using hs₀_mod p.1 p.2)
    have hmod := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p.1).mpr hdvd1
    rw [Int.cast_sub, sub_eq_zero] at hmod
    exact hmod.trans (hsp_zmod p)
  · obtain ⟨q₀, hq₀⟩ := hS_ne
    have hD0 := (hsp_prop ⟨q₀, hq₀⟩ s (by simpa [a, hq₀] using hs₀_all s hs_dvd q₀ hq₀)).1
    exact ⟨hD0, fun p ↦ (hsp_prop p s (by simpa [a, p.2] using hs₀_all s hs_dvd p.1 p.2)).2⟩

/-- **`S`-set CRT local-to-dense bridge with auxiliary coprime modulus `M`**: combines simultaneous
`p²`-congruences for all `p ∈ S` with a prescribed congruence `s ≡ a₀ (mod M)` (`Nat.Coprime M p`
for all `p ∈ S`). -/
theorem prop_3_4_crt_finset_with_aux (hS : ∀ p ∈ S, Fact p.Prime)
    (hp7 : ∀ p ∈ S, 7 ≤ p)
    (hp₁ : ∀ p ∈ S, ϕ₁.HasGoodReductionAt p) (hp₂ : ∀ p ∈ S, ϕ₂.HasGoodReductionAt p) :
    haveI : ∀ p : S, Fact p.1.Prime := fun p ↦ hS p.1 p.2
    ∀ (d : ∀ p : S, ℚ_[p.1])
      (_hd : ∀ p : S, d p ≠ 0)
      (_hdv : ∀ p : S, (d p).valuation = 0)
      (t : ∀ p : S, ZMod p.1)
      (ht : ∀ p : S,
        t p ∈ spanSquarefreeSet ϕ₁ ϕ₂ (hp₁ p.1 p.2) (hp₂ p.1 p.2)
          (padicUnitMod_ne_zero (d p) (_hd p) (_hdv p))
          (haveI : (E.toWeierstrassCurve (ZMod p.1)).IsElliptic :=
             E.isElliptic_zmod (hp₁ p.1 p.2).elliptic_good
           haveI : (E.twistCurve (padicUnitMod (d p) (_hd p) (_hdv p))).IsElliptic :=
             isElliptic_twist_of_isElliptic E (padicUnitMod_ne_zero (d p) (_hd p) (_hdv p))
           Nat.card (E.twistCurve (padicUnitMod (d p) (_hd p) (_hdv p))).toAffine.Point)),
      (∀ p : S, ϕ₁.IsUnramifiedAt (hp₁ p.1 p.2) (padicUnitMod_ne_zero (d p) (_hd p) (_hdv p))
        (chosenPoint (Crv.g.map (Int.castRingHom (ZMod p.1)))
          (padicUnitMod (d p) (_hd p) (_hdv p)) (Finset.mem_filter.mp (ht p)).1)) →
      (∀ p : S,
        haveI : (E.toWeierstrassCurve (ZMod p.1)).IsElliptic :=
          E.isElliptic_zmod (hp₁ p.1 p.2).elliptic_good
        haveI : (E.twistCurve (padicUnitMod (d p) (_hd p) (_hdv p))).IsElliptic :=
          isElliptic_twist_of_isElliptic E (padicUnitMod_ne_zero (d p) (_hd p) (_hdv p))
        Nat.card (E.twistCurve (padicUnitMod (d p) (_hd p) (_hdv p))).toAffine.Point ≠ p.1) →
      ∀ (M : ℕ), 0 < M → (∀ p ∈ S, Nat.Coprime M p) → ∀ a₀ : ℤ,
      ∃ s₀ : ℤ,
        (M : ℤ) ∣ s₀ - a₀ ∧
        (∀ (p : S), (s₀ : ZMod p.1) = t p) ∧
        ∀ (s : ℤ), ((M : ℤ) * ∏ q ∈ S, (q : ℤ) ^ 2) ∣ s - s₀ →
          (M : ℤ) ∣ s - a₀ ∧
          ∀ (p : S),
            let D : ℚ := ((Crv.g.eval s : ℤ) : ℚ)
            D ≠ 0 ∧ IsSquare (d p / (D : ℚ_[p.1])) ∧ IsPadicDenseTwist E p.1 D := by
  intro d hd hdv t ht hunr hne M hM hcopM a₀
  have : ∀ p : S, Fact p.1.Prime := fun p ↦ hS p.1 p.2
  classical
  by_cases hS_empty : S = ∅
  · subst hS_empty
    exact ⟨a₀, by simp, fun p ↦ False.elim (Finset.notMem_empty p.1 p.2),
      fun s hs ↦ ⟨by simpa using hs, fun p ↦ False.elim (Finset.notMem_empty p.1 p.2)⟩⟩
  · obtain ⟨s₁, hs₁_zmod, hs₁_prop⟩ := prop_3_4_crt_finset ϕ₁ ϕ₂ S
      (Finset.nonempty_iff_ne_empty.mpr hS_empty) hS hp7 hp₁ hp₂ d hd hdv t ht hunr hne
    let P : ℕ := ∏ q ∈ S, q ^ 2
    have hP_pos : 0 < P := Finset.prod_pos fun q hq ↦ pow_pos (hS q hq).out.pos 2
    have hcopMP : Nat.Coprime M P :=
      Nat.Coprime.prod_right fun q hq ↦ (hcopM q hq).pow_right 2
    let fMod : ℕ → ℕ := fun i ↦ if i = 0 then M else P
    let fRes : ℕ → ℤ := fun i ↦ if i = 0 then a₀ else s₁
    have hpair : ∀ i ∈ ({0, 1} : Finset ℕ), ∀ j ∈ ({0, 1} : Finset ℕ), i ≠ j →
        Nat.Coprime (fMod i) (fMod j) := by
      intro i hi j hj hij
      rcases (by simpa using hi : i = 0 ∨ i = 1) with rfl | rfl <;>
        rcases (by simpa using hj : j = 0 ∨ j = 1) with rfl | rfl
      · exact absurd rfl hij
      · exact hcopMP
      · exact hcopMP.symm
      · exact absurd rfl hij
    have hm_pos : ∀ i ∈ ({0, 1} : Finset ℕ), 0 < fMod i := by
      intro i hi
      rcases (by simpa using hi : i = 0 ∨ i = 1) with rfl | rfl <;> simp [fMod, hM, hP_pos]
    obtain ⟨s₀, hs₀_mod, _⟩ := exists_int_modEq_finset {0, 1} fMod hm_pos hpair fRes
    have hs₀_M : (M : ℤ) ∣ s₀ - a₀ := by simpa [fMod, fRes] using hs₀_mod 0 (by simp)
    have hs₀_P : (∏ q ∈ S, (q : ℤ) ^ 2) ∣ s₀ - s₁ := by
      rw [show (∏ q ∈ S, (q : ℤ) ^ 2) = (P : ℤ) by push_cast [P]; rfl]
      simpa [fMod, fRes] using hs₀_mod 1 (by simp)
    refine ⟨s₀, hs₀_M, fun p ↦ ?_, fun s hs_dvd ↦ ?_⟩
    · have hp_dvd_P : (p.1 : ℤ) ∣ ∏ q ∈ S, (q : ℤ) ^ 2 :=
        dvd_trans ⟨(p.1 : ℤ), sq _⟩ (Finset.dvd_prod_of_mem (fun q : ℕ ↦ (q : ℤ) ^ 2) p.2)
      have hmod := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p.1).mpr (hp_dvd_P.trans hs₀_P)
      rw [Int.cast_sub, sub_eq_zero] at hmod
      exact hmod.trans (hs₁_zmod p)
    · have hsM : (M : ℤ) ∣ s - a₀ := by
        simpa [sub_add_sub_cancel] using dvd_add (dvd_trans (dvd_mul_right _ _) hs_dvd) hs₀_M
      have hsP : (∏ q ∈ S, (q : ℤ) ^ 2) ∣ s - s₁ := by
        simpa [sub_add_sub_cancel] using dvd_add (dvd_trans (dvd_mul_left _ _) hs_dvd) hs₀_P
      obtain ⟨hD0, hs_all⟩ := hs₁_prop s hsP
      exact ⟨hsM, fun p ↦ ⟨hD0, hs_all p⟩⟩

end CRTFinsetBridges

end LocalToDenseAndCRTBridges

end StrategyNotationAndBridges

end Kummer
