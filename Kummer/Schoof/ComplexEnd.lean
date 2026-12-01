/-
Copyright (c) 2026 Kummer Formalisation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Kummer.External
public import Kummer.Schoof.ModularPoly
public import Kummer.Schoof.VeluExplicit
public import TauCeti.Analysis.Complex.UpperHalfPlane.PeriodPair
public import TauCeti.Analysis.Complex.UpperHalfPlane.FixedDetMatrices
public import TauCeti.LinearAlgebra.Matrix.FixedDetMatrices
public import TauCeti.Algebra.Module.Primitive
public import TauCeti.Analysis.SpecialFunctions.Elliptic.Uniformization
public import TauCeti.Analysis.SpecialFunctions.Elliptic.AdditionTheorem
public import TauCeti.Analysis.SpecialFunctions.Elliptic.Torsion
public import TauCeti.Analysis.SpecialFunctions.Elliptic.LatticeClassification
public import TauCeti.NumberTheory.ModularForms.LevelOne.CyclicIsogenyPolynomial
public import TauCeti.NumberTheory.BinaryQuadraticForm.Basic
public import TauCeti.NumberTheory.BinaryQuadraticForm.Content
public import TauCeti.NumberTheory.BinaryQuadraticForm.OfMatrix
public import TauCeti.NumberTheory.BinaryQuadraticForm.Root
public import TauCeti.NumberTheory.BinaryQuadraticForm.HilbertClassPolynomial
public import TauCeti.AlgebraicGeometry.EllipticCurve.NormalForms
public import TauCeti.AlgebraicGeometry.EllipticCurve.DivisionPolynomial.Torsion.AlgClosed
public import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Velu.Isogeny
public import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Velu.Exhaustive
public import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.VariableChange
public import TauCeti.AlgebraicGeometry.EllipticCurve.VariableChange.Basic
public import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.FormalSeries.Basic
public import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.FormalSeries.Order
public import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.FormalSeries.Hom
public import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Hom.BaseChange
public import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Hom.Ring
public import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Hom.ComplexMultiplication
public import TauCeti.RingTheory.PowerSeries.Substitution
public import Mathlib.AlgebraicGeometry.EllipticCurve.IsomOfJ
public import Mathlib.AlgebraicGeometry.EllipticCurve.ModelsWithJ
public import Mathlib.FieldTheory.Galois.Infinite
public import Mathlib.FieldTheory.IsSepClosed
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import Mathlib.RingTheory.Polynomial.IsIntegral

/-!
# Complex Endomorphisms and Hilbert Class Polynomials

This module connects complex analytic uniformization (`PeriodPair`), Vélu quotients,
modular polynomials, formal-series linear coefficients of elliptic curve endomorphisms,
and CM discriminants via Hilbert class polynomials:

* Section A: Sublattice quotients `L₁.lattice ≤ L₂.lattice` give finite subgroups
  `Φ = L₂.lattice.map L₁.weierstrassPointHom`, exact Vélu equality
  `L₂.weierstrassCurve = L₁.weierstrassCurve.toAffine.veluCurve Φ`, and vanishing of
  the modular polynomial `Φ_N(j(E), j(E/Φ))` for cyclic `Φ`.
* Section B: The linear coefficient `formalLinearCoeff : End E →+* F` of the formal
  group power series, its injectivity in characteristic zero, and functoriality under
  field embeddings.
* Section C: The isomorphism `End_ℂ(L.weierstrassCurve) ≃+* endLattice L`, surjectivity
  of base change from algebraically closed characteristic-zero fields, nonvanishing of
  `hilbertClassPolynomial n` at non-CM `j`-invariants, and integrality (`ℤ[X]` descent)
  of `hilbertClassPolynomial n`.
-/

noncomputable section

public section

namespace Kummer.Schoof

open scoped UpperHalfPlane Classical Polynomial PeriodPair
open WeierstrassCurve WeierstrassCurve.Affine TauCeti.Isogeny

/-! ### Section A: Analytic Lattices, Vélu Quotients, and Modular Polynomial -/

private lemma coe_toGLReal_apply {N : ℕ} [NeZero N] (M : _root_.FixedDetMatrix (Fin 2) ℤ N)
    (i j : Fin 2) :
    ((_root_.FixedDetMatrices.toGLReal (NeZero.ne (N : ℤ)) M i j : ℝ) : ℂ) = (M.1 i j : ℂ) := by
  rw [_root_.FixedDetMatrices.toGLReal_apply]; exact Complex.ofReal_intCast _

private lemma int_combo_eq_zero_iff (L : PeriodPair) {m n : ℤ}
    (h : (m : ℂ) * L.ω₁ + (n : ℂ) * L.ω₂ = 0) : m = 0 ∧ n = 0 := by
  have hs : (m : ℝ) • L.ω₁ + (n : ℝ) • L.ω₂ = 0 := by
    simpa only [Complex.real_smul, Complex.ofReal_intCast] using h
  have h0 := LinearIndependent.pair_iff.mp L.indep _ _ hs
  exact ⟨by exact_mod_cast h0.1, by exact_mod_cast h0.2⟩

section AnalyticVelu

section PeriodPairBase

variable (L : PeriodPair)

/-- Construct a `PeriodPair` with the opposite first period, preserving the lattice and curve
while flipping the sign of `Im(ω₁ / ω₂)`. -/
private def negFirstPeriod : PeriodPair where
  ω₁ := -L.ω₁
  ω₂ := L.ω₂
  indep := by
    rw [LinearIndependent.pair_iff]
    intro s t hst
    have h0 := LinearIndependent.pair_iff.mp L.indep (-s) t (by simpa [smul_neg, neg_smul] using hst)
    exact ⟨by linarith [h0.1], h0.2⟩

private lemma lattice_negFirstPeriod :
    (negFirstPeriod L).lattice = L.lattice := by
  ext x
  simp only [PeriodPair.mem_lattice, negFirstPeriod]
  constructor <;> rintro ⟨m, n, rfl⟩ <;> exact ⟨-m, n, by push_cast; ring⟩

private lemma weierstrassCurve_negFirstPeriod :
    (negFirstPeriod L).weierstrassCurve = L.weierstrassCurve :=
  PeriodPair.weierstrassCurve_eq_of_lattice_eq (lattice_negFirstPeriod L)

/-- Every `PeriodPair` has a basis generating the same lattice with `0 < Im(ω₁ / ω₂)`. -/
lemma exists_periodPair_im_pos :
    ∃ L' : PeriodPair, L'.lattice = L.lattice ∧ L'.weierstrassCurve = L.weierstrassCurve ∧
      0 < (L'.ω₁ / L'.ω₂).im := by
  rcases lt_or_gt_of_ne L.im_ω₁_div_ω₂_ne_zero with hneg | hpos
  · refine ⟨negFirstPeriod L, lattice_negFirstPeriod L, weierstrassCurve_negFirstPeriod L, ?_⟩
    change 0 < (-L.ω₁ / L.ω₂).im
    rw [neg_div, Complex.neg_im]; linarith
  · exact ⟨L, rfl, rfl, hpos⟩

/-- Complex uniformization `ℂ →+ (L.weierstrassCurve.toAffine ⁄ ℂ).toAffine.Point` valued in the
self-base-changed point group used by Vélu quotients. -/
noncomputable def weierstrassPointHomBC :
    ℂ →+ (L.weierstrassCurve.toAffine ⁄ ℂ).toAffine.Point :=
  (WeierstrassCurve.Affine.Point.equivBaseChangeSelf L.weierstrassCurve.toAffine).toAddMonoidHom.comp
    L.weierstrassPointHom

private lemma ker_weierstrassPointHomBC :
    (weierstrassPointHomBC L).ker = L.lattice.toAddSubgroup := by
  ext z; simp [weierstrassPointHomBC, ← L.ker_weierstrassPointHom]

private lemma weierstrassPointHomBC_surjective :
    Function.Surjective (weierstrassPointHomBC L) := fun P => by
  obtain ⟨z, hz⟩ := L.weierstrassPoint_surjective
    ((WeierstrassCurve.Affine.Point.equivBaseChangeSelf L.weierstrassCurve.toAffine).symm P)
  exact ⟨z, by simp [weierstrassPointHomBC, hz]⟩

/-- For `q ∉ L.lattice`, the Eisenstein coset sums `L.sumInvPow q 4` and `L.sumInvPow q 6`
reduce to the Vélu summands `3 * x^2 + a₄` and `5 * x^3 + 3 * a₄ * x + 2 * a₆` at `x = ℘[L] q`. -/
private lemma coset_invPow_four_and_six {q : ℂ} (hq : q ∉ L.lattice) :
    3 * L.sumInvPow q 4 = 3 * ℘[L] q ^ 2 + L.weierstrassCurve.a₄ ∧
    5 * L.sumInvPow q 6 =
      5 * ℘[L] q ^ 3 + 3 * L.weierstrassCurve.a₄ * ℘[L] q + 2 * L.weierstrassCurve.a₆ := by
  have hfps := L.hasFPowerSeriesAt_weierstrassPExcept q
  rw [L.weierstrassPExcept_of_notMem q hq] at hfps
  obtain ⟨r, hpr⟩ := hfps
  have hcoeff (n : ℕ) (hn : n ≠ 0) :
      iteratedDeriv n ℘[L] q = (n.factorial : ℂ) * ((n + 1 : ℂ) * L.sumInvPow q (n + 2)) := by
    have h_fact := hpr.factorial_smul 1 n
    simp only [FormalMultilinearSeries.apply_eq_prod_smul_coeff, Finset.prod_const,
      Finset.card_univ, Fintype.card_fin, smul_eq_mul, nsmul_eq_mul, one_pow, one_mul,
      FormalMultilinearSeries.coeff_ofScalars, hn, ↓reduceIte] at h_fact
    rw [← iteratedDeriv_eq_iteratedFDeriv] at h_fact
    rw [h_fact]
  have hopen : (L.lattice : Set ℂ)ᶜ ∈ nhds q := L.isClosed_lattice.isOpen_compl.mem_nhds hq
  have hderiv_p : ∀ z ∉ L.lattice, deriv ℘[L] =ᶠ[nhds z] ℘'[L] := fun z hz => by
    filter_upwards [L.isClosed_lattice.isOpen_compl.mem_nhds hz] with w hw
    exact (L.hasDerivAt_weierstrassP hw).deriv
  have hit2 : ∀ z ∉ L.lattice, iteratedDeriv 2 ℘[L] z = 6 * ℘[L] z ^ 2 - L.g₂ / 2 := fun z hz => by
    rw [iteratedDeriv_succ, iteratedDeriv_one, Filter.EventuallyEq.deriv_eq (hderiv_p z hz)]
    exact (L.hasDerivAt_derivWeierstrassP hz).deriv
  have h4 : HasDerivAt (fun w => 12 * ℘[L] w * ℘'[L] w)
      (12 * ℘'[L] q ^ 2 + 12 * ℘[L] q * (6 * ℘[L] q ^ 2 - L.g₂ / 2)) q := by
    convert ((L.hasDerivAt_weierstrassP hq).const_mul 12).mul (L.hasDerivAt_derivWeierstrassP hq)
      using 1
    ring
  have hit3 : iteratedDeriv 3 ℘[L] =ᶠ[nhds q] (fun w => 12 * ℘[L] w * ℘'[L] w) := by
    have h2 : iteratedDeriv 2 ℘[L] =ᶠ[nhds q] (fun w => 6 * ℘[L] w ^ 2 - L.g₂ / 2) := by
      filter_upwards [hopen] with z hz; exact hit2 z hz
    filter_upwards [h2.eventually_nhds, hopen] with z hz2 hz
    have hz3 : deriv (fun w => 6 * ℘[L] w ^ 2 - L.g₂ / 2) =ᶠ[nhds z]
        (fun w => 12 * ℘[L] w * ℘'[L] w) := by
      filter_upwards [L.isClosed_lattice.isOpen_compl.mem_nhds hz] with w hw
      have hsq : HasDerivAt (fun t => 6 * ℘[L] t ^ 2 - L.g₂ / 2) (12 * ℘[L] w * ℘'[L] w) w := by
        convert (((L.hasDerivAt_weierstrassP hw).pow 2).const_mul 6).sub_const (L.g₂ / 2) using 1
        ring
      exact hsq.deriv
    rw [iteratedDeriv_succ, Filter.EventuallyEq.deriv_eq hz2]
    exact hz3.self_of_nhds
  have hc2 := hcoeff 2 (by norm_num)
  have hc4 := hcoeff 4 (by norm_num)
  rw [hit2 q hq] at hc2
  rw [iteratedDeriv_succ, Filter.EventuallyEq.deriv_eq hit3, h4.deriv] at hc4
  have hsq : ℘'[L] q ^ 2 = 4 * ℘[L] q ^ 3 - L.g₂ * ℘[L] q - L.g₃ := L.derivWeierstrassP_sq q hq
  simp only [Nat.factorial, Nat.cast_ofNat] at hc2 hc4
  rw [PeriodPair.weierstrassCurve_a₄, PeriodPair.weierstrassCurve_a₆]
  exact ⟨by linear_combination -hc2 / 2, by linear_combination -hc4 / 24 + hsq / 2⟩

end PeriodPairBase

section LatticeInclusion

variable {L₁ L₂ : PeriodPair} (h : L₁.lattice ≤ L₂.lattice)
include h

/-- For two period pairs with `0 < Im(ω₁ / ω₂)` and `L₁.lattice ≤ L₂.lattice`, the transition
matrix expressing `(L₁.ω₁, L₁.ω₂)` in `(L₂.ω₁, L₂.ω₂)` has strictly positive determinant. -/
private lemma exists_matrix_lattice_le_pos
    (him1 : 0 < (L₁.ω₁ / L₁.ω₂).im) (him2 : 0 < (L₂.ω₁ / L₂.ω₂).im) :
    ∃ A : Matrix (Fin 2) (Fin 2) ℤ,
      0 < A.det ∧
      L₁.ω₁ = (A 0 0 : ℂ) * L₂.ω₁ + (A 0 1 : ℂ) * L₂.ω₂ ∧
      L₁.ω₂ = (A 1 0 : ℂ) * L₂.ω₁ + (A 1 1 : ℂ) * L₂.ω₂ := by
  rcases PeriodPair.mem_lattice.mp (h L₁.ω₁_mem_lattice) with ⟨a, b, hab⟩
  rcases PeriodPair.mem_lattice.mp (h L₁.ω₂_mem_lattice) with ⟨c, d, hcd⟩
  refine ⟨!![a, b; c, d], ?_, hab.symm, hcd.symm⟩
  let τ₂ : ℂ := L₂.ω₁ / L₂.ω₂
  have hω₂ : L₂.ω₂ ≠ 0 := L₂.ω₂_ne_zero
  have hden : (c : ℂ) * τ₂ + d ≠ 0 := fun h0 => by
    have hc : ((c : ℂ) * τ₂ + d) * L₂.ω₂ = L₁.ω₂ := by dsimp [τ₂]; rw [← hcd]; field_simp [hω₂]
    rw [h0, zero_mul] at hc; exact L₁.ω₂_ne_zero hc.symm
  have hq : L₁.ω₁ / L₁.ω₂ = ((a : ℂ) * τ₂ + b) / ((c : ℂ) * τ₂ + d) := by
    rw [← hab, ← hcd]; dsimp [τ₂]; field_simp [hω₂]
  have him_id : (L₁.ω₁ / L₁.ω₂).im =
      ((a * d - b * c : ℤ) : ℝ) * τ₂.im / Complex.normSq ((c : ℂ) * τ₂ + d) := by
    rw [hq, Complex.div_im]
    simp only [Complex.add_im, Complex.mul_im, Complex.intCast_im, Complex.intCast_re,
      zero_mul, add_zero, Complex.add_re, Complex.mul_re, sub_zero, Int.cast_sub, Int.cast_mul]
    ring
  have hpos_ns : 0 < Complex.normSq ((c : ℂ) * τ₂ + d) := Complex.normSq_pos.mpr hden
  have hmul_pos : 0 < ((a * d - b * c : ℤ) : ℝ) * τ₂.im := by
    have hmul := mul_pos him1 hpos_ns
    rwa [him_id, div_mul_cancel₀ _ hpos_ns.ne'] at hmul
  simp only [Matrix.det_fin_two_of]
  exact_mod_cast pos_of_mul_pos_left hmul_pos him2.le

/-- Expressing a sublattice `L₁.lattice ≤ L₂.lattice` via a positive-determinant
integer matrix changing `L₂`-basis to a basis spanning `L₁.lattice`. -/
lemma exists_matrix_lattice_le :
    ∃ (ω₁' : ℂ) (indep' : LinearIndependent ℝ ![ω₁', L₁.ω₂])
      (A : Matrix (Fin 2) (Fin 2) ℤ),
      ({ ω₁ := ω₁', ω₂ := L₁.ω₂, indep := indep' } : PeriodPair).lattice = L₁.lattice ∧
      0 < A.det ∧
      ω₁' = (A 0 0 : ℂ) * L₂.ω₁ + (A 0 1 : ℂ) * L₂.ω₂ ∧
      L₁.ω₂ = (A 1 0 : ℂ) * L₂.ω₁ + (A 1 1 : ℂ) * L₂.ω₂ := by
  rcases PeriodPair.mem_lattice.mp (h L₁.ω₁_mem_lattice) with ⟨a, b, hab⟩
  rcases PeriodPair.mem_lattice.mp (h L₁.ω₂_mem_lattice) with ⟨c, d, hcd⟩
  have hdet_ne : (!![a, b; c, d] : Matrix (Fin 2) (Fin 2) ℤ).det ≠ 0 := by
    intro h0
    have hdet' : ((a : ℂ) * d - b * c) = 0 := by
      exact_mod_cast (by simpa [Matrix.det_fin_two_of] using h0 : a * d - b * c = 0)
    have hca := int_combo_eq_zero_iff L₁ (m := c) (n := -a) (by
      rw [← hab, ← hcd]; push_cast; linear_combination -(L₂.ω₂ : ℂ) * hdet')
    have hdb := int_combo_eq_zero_iff L₁ (m := d) (n := -b) (by
      rw [← hab, ← hcd]; push_cast; linear_combination (L₂.ω₁ : ℂ) * hdet')
    have ha0 : a = 0 := neg_eq_zero.mp hca.2
    have hb0 : b = 0 := neg_eq_zero.mp hdb.2
    exact LinearIndependent.ne_zero (i := 0) L₁.indep (by rw [← hab, ha0, hb0]; simp)
  rcases lt_or_gt_of_ne hdet_ne with hneg | hpos
  · refine ⟨-L₁.ω₁, (negFirstPeriod L₁).indep, !![-a, -b; c, d],
      lattice_negFirstPeriod L₁, ?_, ?_, hcd.symm⟩
    · simp only [Matrix.det_fin_two_of] at hneg ⊢; linarith
    · rw [← hab]; simp [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]; ring
  · exact ⟨L₁.ω₁, L₁.indep, !![a, b; c, d], rfl, hpos, hab.symm, hcd.symm⟩

/-- Every element of `L₂.lattice` multiplied by `A.det` lands in `L₁.lattice`,
so the quotient `L₂.lattice ⧸ L₁.lattice` is finite. -/
lemma finite_quotient_of_lattice_le :
    Finite (L₂.lattice.toAddSubgroup ⧸
      L₁.lattice.toAddSubgroup.comap L₂.lattice.toAddSubgroup.subtype) := by
  rcases exists_matrix_lattice_le h with ⟨ω₁', hindep', A, hlat, hdet, hω₁, hω₂⟩
  set N : ℕ := A.det.natAbs
  have hN_pos : 0 < N := Int.natAbs_pos.mpr hdet.ne'
  have hDet_eq : (N : ℤ) = A.det := Int.natAbs_of_nonneg hdet.le
  have hmem1 : ω₁' ∈ L₁.lattice := hlat ▸ (⟨ω₁', L₁.ω₂, hindep'⟩ : PeriodPair).ω₁_mem_lattice
  have hmem2 : L₁.ω₂ ∈ L₁.lattice := hlat ▸ (⟨ω₁', L₁.ω₂, hindep'⟩ : PeriodPair).ω₂_mem_lattice
  have hN1 : (N : ℤ) • L₂.ω₁ ∈ L₁.lattice := by
    rw [show (N : ℤ) • L₂.ω₁ = (A 1 1) • ω₁' - (A 0 1) • L₁.ω₂ by
      rw [hω₁, hω₂, hDet_eq, Matrix.det_fin_two A]
      simp only [zsmul_eq_mul, Int.cast_sub, Int.cast_mul]; ring]
    exact sub_mem (Submodule.smul_mem _ _ hmem1) (Submodule.smul_mem _ _ hmem2)
  have hN2 : (N : ℤ) • L₂.ω₂ ∈ L₁.lattice := by
    rw [show (N : ℤ) • L₂.ω₂ = (-(A 1 0)) • ω₁' + (A 0 0) • L₁.ω₂ by
      rw [hω₁, hω₂, hDet_eq, Matrix.det_fin_two A]
      simp only [zsmul_eq_mul, Int.cast_neg, Int.cast_sub, Int.cast_mul]; ring]
    exact add_mem (Submodule.smul_mem _ _ hmem1) (Submodule.smul_mem _ _ hmem2)
  let f : Fin N × Fin N → L₂.lattice.toAddSubgroup ⧸
      L₁.lattice.toAddSubgroup.comap L₂.lattice.toAddSubgroup.subtype :=
    fun p => QuotientAddGroup.mk
      ⟨((p.1 : ℕ) : ℤ) • L₂.ω₁ + ((p.2 : ℕ) : ℤ) • L₂.ω₂,
        add_mem (Submodule.smul_mem _ _ L₂.ω₁_mem_lattice)
          (Submodule.smul_mem _ _ L₂.ω₂_mem_lattice)⟩
  refine Finite.of_surjective f fun q => ?_
  induction q using QuotientAddGroup.induction_on with
  | H x =>
    rcases PeriodPair.mem_lattice.mp x.2 with ⟨m, n, hmn⟩
    have hNposZ : (0 : ℤ) < N := Nat.cast_pos.mpr hN_pos
    have hm0 := Int.emod_nonneg m hNposZ.ne'
    have hmN := Int.emod_lt_of_pos m hNposZ
    have hn0 := Int.emod_nonneg n hNposZ.ne'
    have hnN := Int.emod_lt_of_pos n hNposZ
    refine ⟨(⟨(m % N).toNat, by omega⟩, ⟨(n % N).toNat, by omega⟩), ?_⟩
    rw [QuotientAddGroup.eq]
    change -(((m % N).toNat : ℤ) • L₂.ω₁ + ((n % N).toNat : ℤ) • L₂.ω₂) + x.1 ∈ L₁.lattice
    rw [Int.toNat_of_nonneg hm0, Int.toNat_of_nonneg hn0, ← hmn]
    have hdiff : -((m % (N : ℤ)) • L₂.ω₁ + (n % (N : ℤ)) • L₂.ω₂) + (m * L₂.ω₁ + n * L₂.ω₂) =
        (m / (N : ℤ)) • ((N : ℤ) • L₂.ω₁) + (n / (N : ℤ)) • ((N : ℤ) • L₂.ω₂) := by
      have hmC : (m : ℂ) = (N : ℂ) * (m / (N : ℤ) : ℤ) + (m % (N : ℤ) : ℤ) := by
        exact_mod_cast (Int.mul_ediv_add_emod m N).symm
      have hnC : (n : ℂ) = (N : ℂ) * (n / (N : ℤ) : ℤ) + (n % (N : ℤ) : ℤ) := by
        exact_mod_cast (Int.mul_ediv_add_emod n N).symm
      simp only [zsmul_eq_mul, Int.cast_natCast]; rw [hmC, hnC]; ring
    rw [hdiff]
    exact add_mem (Submodule.smul_mem _ _ hN1) (Submodule.smul_mem _ _ hN2)

/-- For `L₁.lattice ≤ L₂.lattice`, the subgroup `Φ = L₂.lattice.map (weierstrassPointHomBC L₁)`
is finite. -/
lemma finite_map_weierstrassPointHom_of_lattice_le :
    Finite (L₂.lattice.toAddSubgroup.map (weierstrassPointHomBC L₁)) := by
  have hfin := finite_quotient_of_lattice_le h
  let qMap : (L₂.lattice.toAddSubgroup ⧸
        L₁.lattice.toAddSubgroup.comap L₂.lattice.toAddSubgroup.subtype) →+
      (L₂.lattice.toAddSubgroup.map (weierstrassPointHomBC L₁)) :=
    QuotientAddGroup.lift _
      (((weierstrassPointHomBC L₁).comp L₂.lattice.toAddSubgroup.subtype).codRestrict _
        (fun x => ⟨x.1, x.2, rfl⟩))
      (fun x hx => by
        ext1
        change weierstrassPointHomBC L₁ (x : ℂ) = 0
        rw [← AddMonoidHom.mem_ker, ker_weierstrassPointHomBC]; exact hx)
  exact Finite.of_surjective qMap (fun ⟨_, y, hy, rfl⟩ => ⟨QuotientAddGroup.mk ⟨y, hy⟩, rfl⟩)

/-- The complex Weierstrass curve of an overlattice `L₂.lattice ≥ L₁.lattice` equals
the Vélu quotient curve of `L₁.weierstrassCurve` by `Φ = L₂.lattice.map (weierstrassPointHomBC L₁)`. -/
lemma weierstrassCurve_eq_veluCurve_of_lattice_le
    (Φ : AddSubgroup (L₁.weierstrassCurve.toAffine ⁄ ℂ).toAffine.Point) [Finite Φ]
    (hΦ : Φ = L₂.lattice.toAddSubgroup.map (weierstrassPointHomBC L₁)) :
    L₂.weierstrassCurve = L₁.weierstrassCurve.toAffine.veluCurve Φ := by
  let _ : Fintype Φ := Fintype.ofFinite Φ
  rw [veluCurve_eq_shortWeierstrass]
  classical
  have hmemQ : ∀ Q : Φ, ∃ x ∈ L₂.lattice, weierstrassPointHomBC L₁ x = Q.1 := fun Q =>
    (SetLike.ext_iff.mp hΦ Q.1).mp Q.2
  have hmemPhi : ∀ x ∈ L₂.lattice, weierstrassPointHomBC L₁ x ∈ Φ := fun x hx =>
    hΦ ▸ ⟨x, hx, rfl⟩
  let s : Φ → L₂.lattice := fun Q =>
    if Q = 0 then 0 else ⟨Classical.choose (hmemQ Q), (Classical.choose_spec (hmemQ Q)).1⟩
  have hs0 : s 0 = 0 := by simp [s]
  have hs_map : ∀ Q : Φ, weierstrassPointHomBC L₁ (s Q : ℂ) = Q := fun Q => by
    by_cases hQ : Q = 0
    · subst hQ; simp [hs0]
    · dsimp only [s]; rw [ite_eq_right hQ]; exact (Classical.choose_spec (hmemQ Q)).2
  have hs_notMem : ∀ Q : Φ, Q ≠ 0 → (s Q : ℂ) ∉ L₁.lattice := fun Q hQ hmem => hQ (by
    ext1; rw [← hs_map Q, show weierstrassPointHomBC L₁ (s Q : ℂ) = 0 from by
      rw [← AddMonoidHom.mem_ker, ker_weierstrassPointHomBC]; exact hmem]; rfl)
  let e : Φ × L₁.lattice ≃ L₂.lattice :=
    { toFun := fun ⟨Q, l⟩ => ⟨(s Q : ℂ) + (l : ℂ), add_mem (s Q).2 (h l.2)⟩
      invFun := fun y =>
        let Q : Φ := ⟨weierstrassPointHomBC L₁ y.1, hmemPhi y.1 y.2⟩
        ⟨Q, ⟨y.1 - (s Q : ℂ), show y.1 - (s Q : ℂ) ∈ L₁.lattice.toAddSubgroup by
          rw [← ker_weierstrassPointHomBC, AddMonoidHom.mem_ker, map_sub, hs_map Q, sub_self]⟩⟩
      left_inv := fun ⟨Q, l⟩ => by
        have hQeq : (⟨weierstrassPointHomBC L₁ ((s Q : ℂ) + (l : ℂ)),
            hmemPhi _ (add_mem (s Q).2 (h l.2))⟩ : Φ) = Q := by
          ext1; change weierstrassPointHomBC L₁ ((s Q : ℂ) + (l : ℂ)) = (Q : _)
          rw [map_add, hs_map Q, show weierstrassPointHomBC L₁ l.1 = 0 from by
            rw [← AddMonoidHom.mem_ker, ker_weierstrassPointHomBC]; exact l.2, add_zero]
        refine Prod.ext hQeq (Subtype.ext ?_)
        dsimp only
        rw [congrArg (fun x : Φ => (s x : ℂ)) hQeq, add_sub_cancel_left]
      right_inv := fun y => by ext1; simp }
  have hG_split (k : ℕ) (hk : 3 ≤ k) (heven : Even k) :
      L₂.G k - L₁.G k = ∑ Q : Φ, if Q = 0 then 0 else L₁.sumInvPow (s Q : ℂ) k := by
    have hsum2 : Summable (fun y : L₂.lattice => (y : ℂ) ^ (-(k : ℤ))) := by
      simpa [PeriodPair.sumInvPow] using (L₂.hasSum_sumInvPow 0 (r := k) (by omega)).summable
    have hL_eq : ∀ P : PeriodPair, P.G k = ∑' y : P.lattice, (y : ℂ) ^ (-(k : ℤ)) := fun P => by
      rw [← congrFun P.sumInvPow_zero k, PeriodPair.sumInvPow]
      exact tsum_congr fun _ => by simp [zpow_neg]
    have hsum_prod : Summable (fun p : Φ × L₁.lattice =>
        ((s p.1 : ℂ) + (p.2 : ℂ)) ^ (-(k : ℤ))) := (e.summable_iff).mpr hsum2
    have he_val : ∀ p : Φ × L₁.lattice, (e p : ℂ) = (s p.1 : ℂ) + (p.2 : ℂ) := fun ⟨_, _⟩ => rfl
    rw [hL_eq L₂, hL_eq L₁, ← e.tsum_eq, show ∑' p : Φ × L₁.lattice, ((e p : ℂ)) ^ (-(k : ℤ)) =
        ∑ Q : Φ, ∑' l : L₁.lattice, ((s Q : ℂ) + (l : ℂ)) ^ (-(k : ℤ)) by
      simp_rw [he_val]
      rw [Summable.tsum_prod hsum_prod, tsum_fintype]]
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (0 : Φ)),
      show (∑' l : L₁.lattice, ((s 0 : ℂ) + (l : ℂ)) ^ (-(k : ℤ))) =
        ∑' l : L₁.lattice, (l : ℂ) ^ (-(k : ℤ)) by simp [hs0],
      add_sub_cancel_left, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (0 : Φ)),
      ite_eq_left_iff.mpr (fun h0 => absurd rfl h0), zero_add]
    refine Finset.sum_congr rfl fun Q hQ => ?_
    have hQ0 : Q ≠ 0 := (Finset.mem_erase.mp hQ).1
    rw [ite_eq_right_iff.mpr (fun h0 => absurd h0 hQ0), PeriodPair.sumInvPow,
      ← (Equiv.neg L₁.lattice).tsum_eq]
    refine tsum_congr fun l => ?_
    simp only [Equiv.neg_apply, Submodule.coe_neg, zpow_neg]
    congr 1
    rw [zpow_natCast, show (s Q : ℂ) + -(l : ℂ) = -((l : ℂ) - (s Q : ℂ)) by ring, heven.neg_pow]
  have hterm (Q : Φ) (hQ : Q ≠ 0) :
      3 * L₁.sumInvPow (s Q : ℂ) 4 =
        3 * (Q : (L₁.weierstrassCurve.toAffine ⁄ ℂ).toAffine.Point).xCoord ^ 2 +
          L₁.weierstrassCurve.a₄ ∧
      5 * L₁.sumInvPow (s Q : ℂ) 6 =
        5 * (Q : (L₁.weierstrassCurve.toAffine ⁄ ℂ).toAffine.Point).xCoord ^ 3 +
          3 * L₁.weierstrassCurve.a₄ *
            (Q : (L₁.weierstrassCurve.toAffine ⁄ ℂ).toAffine.Point).xCoord +
          2 * L₁.weierstrassCurve.a₆ := by
    have hnot : (s Q : ℂ) ∉ L₁.lattice := hs_notMem Q hQ
    have hQeq : (Q : (L₁.weierstrassCurve.toAffine ⁄ ℂ).toAffine.Point) =
        Point.equivBaseChangeSelf L₁.weierstrassCurve.toAffine (L₁.weierstrassPoint (s Q : ℂ)) := by
      simpa [weierstrassPointHomBC] using (hs_map Q).symm
    have hx : (Q : (L₁.weierstrassCurve.toAffine ⁄ ℂ).toAffine.Point).xCoord = ℘[L₁] (s Q : ℂ) := by
      rw [hQeq, Point.xCoord_equivBaseChangeSelf, L₁.weierstrassPoint_of_notMem hnot, Point.xCoord_some]
    rw [hx]; exact coset_invPow_four_and_six L₁ hnot
  have hsum_eq : ∀ {k : ℕ} (_ : 3 ≤ k) (_ : Even k) (m : ℂ)
      (g : (L₁.weierstrassCurve.toAffine ⁄ ℂ).toAffine.Point → ℂ)
      (_ : ∀ Q : Φ, Q ≠ 0 → m * L₁.sumInvPow (s Q : ℂ) k = g Q),
      m * (L₂.G k - L₁.G k) =
        ∑ Q : Φ, if (Q : (L₁.weierstrassCurve.toAffine ⁄ ℂ).toAffine.Point) = 0 then 0 else g Q :=
    fun {k} hk heven m g hg => by
    rw [hG_split k hk heven, Finset.mul_sum]
    refine Finset.sum_congr rfl fun Q _ => ?_
    by_cases hQ : Q = 0
    · subst hQ; simp
    · have hQpt : (Q : (L₁.weierstrassCurve.toAffine ⁄ ℂ).toAffine.Point) ≠ 0 :=
        fun h0 => hQ (Subtype.ext h0)
      rw [ite_eq_right_iff.mpr (fun h0 => absurd h0 hQ),
        ite_eq_right_iff.mpr (fun h0 => absurd h0 hQpt)]
      exact hg Q hQ
  ext <;> simp only [PeriodPair.weierstrassCurve_a₁, PeriodPair.weierstrassCurve_a₂,
    PeriodPair.weierstrassCurve_a₃, PeriodPair.weierstrassCurve_a₄, PeriodPair.weierstrassCurve_a₆,
    PeriodPair.g₂, PeriodPair.g₃]
  · have hsum4 := hsum_eq (by norm_num) (by decide) 3
      (fun P => 3 * P.xCoord ^ 2 + L₁.weierstrassCurve.a₄) (fun Q hQ => (hterm Q hQ).1)
    rw [← veluV_eq_sum_fintype] at hsum4
    linear_combination -5 * hsum4
  · have hsum6 := hsum_eq (by norm_num) (by decide) 5
      (fun P => 5 * P.xCoord ^ 3 + 3 * L₁.weierstrassCurve.a₄ * P.xCoord + 2 * L₁.weierstrassCurve.a₆)
      (fun Q hQ => (hterm Q hQ).2)
    rw [← veluW_eq_sum_fintype] at hsum6
    linear_combination -7 * hsum6

end LatticeInclusion

/-- Minimal positive generator of an `AddSubgroup ℤ` containing a positive integer. -/
private lemma exists_min_generator_int_subgroup (S : AddSubgroup ℤ) {N : ℕ} (hN : 0 < N)
    (hmem : (N : ℤ) ∈ S) :
    ∃ d : ℕ, 0 < d ∧ (d : ℤ) ∈ S ∧ ∀ x ∈ S, (d : ℤ) ∣ x := by
  have hex : ∃ k : ℕ, 0 < k ∧ (k : ℤ) ∈ S := ⟨N, hN, hmem⟩
  classical
  let d := Nat.find hex
  have hd : 0 < d ∧ (d : ℤ) ∈ S := Nat.find_spec hex
  refine ⟨d, hd.1, hd.2, fun x hx => ?_⟩
  have hdm : x % (d : ℤ) ∈ S := by
    have hsub : x - (x / (d : ℤ)) • (d : ℤ) ∈ S := S.sub_mem hx (S.zsmul_mem hd.2 _)
    convert hsub using 1
    rw [zsmul_eq_mul, mul_comm]
    exact (sub_eq_of_eq_add' (Int.mul_ediv_add_emod x (d : ℤ)).symm).symm
  have hm0 : 0 ≤ x % (d : ℤ) := Int.emod_nonneg x (Int.ofNat_ne_zero.mpr hd.1.ne')
  have hm_lt : x % (d : ℤ) < d := Int.emod_lt_of_pos x (Nat.cast_pos.mpr hd.1)
  by_contra hndvd
  have hm_ne : x % (d : ℤ) ≠ 0 := fun h0 => hndvd (Int.dvd_of_emod_eq_zero h0)
  exact Nat.find_min hex (by omega : (x % (d : ℤ)).toNat < d)
    ⟨by omega, by rw [Int.toNat_of_nonneg hm0]; exact hdm⟩

/-- Hermite normal form for any subgroup `M ≤ ℤ × ℤ` containing `((N : ℤ), 0)` and `(0, (N : ℤ))`
for some `N > 0`: `M` has a `ℤ`-basis `((a : ℤ), 0)` and `(b, (c : ℤ))` with `0 < a, 0 < c`,
and `Nat.card ((ℤ × ℤ) ⧸ M) = a * c`. -/
private lemma hermite_normal_basis_int_prod (M : AddSubgroup (ℤ × ℤ)) {N : ℕ} (hN : 0 < N)
    (hN1 : ((N : ℤ), (0 : ℤ)) ∈ M) (hN2 : ((0 : ℤ), (N : ℤ)) ∈ M) :
    ∃ (a c : ℕ) (b : ℤ), 0 < a ∧ 0 < c ∧
      ((a : ℤ), (0 : ℤ)) ∈ M ∧ (b, (c : ℤ)) ∈ M ∧
      (∀ p ∈ M, ∃ m n : ℤ, p = m • ((a : ℤ), (0 : ℤ)) + n • (b, (c : ℤ))) ∧
      Nat.card ((ℤ × ℤ) ⧸ M) = a * c := by
  obtain ⟨a, ha_pos, ha_mem, ha_dvd⟩ :=
    exists_min_generator_int_subgroup (M.comap (AddMonoidHom.inl ℤ ℤ)) hN hN1
  obtain ⟨c, hc_pos, ⟨⟨b, c'⟩, hbc_mem, hc'_eq⟩, hc_dvd⟩ :=
    exists_min_generator_int_subgroup (M.map (AddMonoidHom.snd ℤ ℤ)) hN ⟨(0, N), hN2, rfl⟩
  dsimp at hc'_eq; subst hc'_eq
  have hbasis : ∀ p ∈ M, ∃ m n : ℤ, p = m • ((a : ℤ), (0 : ℤ)) + n • (b, (c : ℤ)) := by
    rintro ⟨u, v⟩ huv
    rcases hc_dvd v ⟨(u, v), huv, rfl⟩ with ⟨n, rfl⟩
    have hdiff : (u - n * b, (0 : ℤ)) ∈ M := by
      have : (u, (c : ℤ) * n) - n • (b, (c : ℤ)) = (u - n * b, 0) := by
        ext <;> dsimp [zsmul_eq_mul]; ring
      exact this ▸ M.sub_mem huv (M.zsmul_mem hbc_mem n)
    rcases ha_dvd (u - n * b) hdiff with ⟨m, hm⟩
    exact ⟨m, n, by ext <;> dsimp [zsmul_eq_mul] <;> [linarith; ring]⟩
  have hbasis_uniq : ∀ (m n : ℤ) (i₁ i₂ j₁ j₂ : ℕ), i₁ < a → i₂ < a → j₁ < c → j₂ < c →
      ((i₁ : ℤ), (j₁ : ℤ)) - ((i₂ : ℤ), (j₂ : ℤ)) = m • ((a : ℤ), (0 : ℤ)) + n • (b, (c : ℤ)) →
      i₁ = i₂ ∧ j₁ = j₂ := by
    intro m n i₁ i₂ j₁ j₂ hi₁ hi₂ hj₁ hj₂ hmn
    have h1 := congrArg Prod.fst hmn
    have h2 := congrArg Prod.snd hmn
    dsimp [zsmul_eq_mul] at h1 h2
    have hn0 : n = 0 := by nlinarith
    subst hn0
    have hm0 : m = 0 := by nlinarith
    subst hm0; omega
  refine ⟨a, c, b, ha_pos, hc_pos, ha_mem, hbc_mem, hbasis, ?_⟩
  let reduce : ℤ × ℤ → Fin a × Fin c := fun p =>
    let u' := p.1 - (p.2 / (c : ℤ)) * b
    (⟨(u' % (a : ℤ)).toNat, by
      have := Int.emod_lt_of_pos u' (Nat.cast_pos.mpr ha_pos)
      have := Int.emod_nonneg u' (Int.ofNat_ne_zero.mpr ha_pos.ne')
      omega⟩,
     ⟨(p.2 % (c : ℤ)).toNat, by
      have := Int.emod_lt_of_pos p.2 (Nat.cast_pos.mpr hc_pos)
      have := Int.emod_nonneg p.2 (Int.ofNat_ne_zero.mpr hc_pos.ne')
      omega⟩)
  have hreduce_mod : ∀ p : ℤ × ℤ,
      p - ((((reduce p).1 : ℕ) : ℤ), (((reduce p).2 : ℕ) : ℤ)) ∈ M := fun p => by
    let u' := p.1 - (p.2 / (c : ℤ)) * b
    have hred_eq : ((((reduce p).1 : ℕ) : ℤ), (((reduce p).2 : ℕ) : ℤ)) =
        (u' % (a : ℤ), p.2 % (c : ℤ)) := by
      ext <;> dsimp [reduce]
      · exact Int.toNat_of_nonneg (Int.emod_nonneg u' (Int.ofNat_ne_zero.mpr ha_pos.ne'))
      · exact Int.toNat_of_nonneg (Int.emod_nonneg p.2 (Int.ofNat_ne_zero.mpr hc_pos.ne'))
    rw [hred_eq, show p - (u' % (a : ℤ), p.2 % (c : ℤ)) =
        (u' / (a : ℤ)) • ((a : ℤ), (0 : ℤ)) + (p.2 / (c : ℤ)) • (b, (c : ℤ)) by
      have := Int.mul_ediv_add_emod u' (a : ℤ)
      have := Int.mul_ediv_add_emod p.2 (c : ℤ)
      ext <;> dsimp [zsmul_eq_mul] <;> linarith]
    exact M.add_mem (M.zsmul_mem ha_mem _) (M.zsmul_mem hbc_mem _)
  let e : Fin a × Fin c ≃ ((ℤ × ℤ) ⧸ M) :=
    { toFun := fun p => QuotientAddGroup.mk ((p.1 : ℤ), (p.2 : ℤ))
      invFun := fun q => Quotient.liftOn' q reduce fun p₁ p₂ hp => by
        rw [QuotientAddGroup.leftRel_apply] at hp
        have hsub : ((((reduce p₁).1 : ℕ) : ℤ), (((reduce p₁).2 : ℕ) : ℤ)) -
            ((((reduce p₂).1 : ℕ) : ℤ), (((reduce p₂).2 : ℕ) : ℤ)) ∈ M := by
          rw [show ((((reduce p₁).1 : ℕ) : ℤ), (((reduce p₁).2 : ℕ) : ℤ)) -
              ((((reduce p₂).1 : ℕ) : ℤ), (((reduce p₂).2 : ℕ) : ℤ)) =
              (p₂ - ((((reduce p₂).1 : ℕ) : ℤ), (((reduce p₂).2 : ℕ) : ℤ))) -
              (p₁ - ((((reduce p₁).1 : ℕ) : ℤ), (((reduce p₁).2 : ℕ) : ℤ))) - (-p₁ + p₂) by
            ext <;> dsimp <;> ring]
          exact M.sub_mem (M.sub_mem (hreduce_mod p₂) (hreduce_mod p₁)) hp
        obtain ⟨m, n, hmn⟩ := hbasis _ hsub
        obtain ⟨hi, hj⟩ := hbasis_uniq m n _ _ _ _ (reduce p₁).1.2 (reduce p₂).1.2
          (reduce p₁).2.2 (reduce p₂).2.2 hmn
        ext <;> omega
      left_inv := fun ⟨i, j⟩ => by
        dsimp [reduce]
        ext <;> simp [Int.emod_eq_of_lt (Nat.cast_nonneg _) (Nat.cast_lt.mpr i.2),
          Int.emod_eq_of_lt (Nat.cast_nonneg _) (Nat.cast_lt.mpr j.2),
          Int.ediv_eq_zero_of_lt (Nat.cast_nonneg _) (Nat.cast_lt.mpr j.2)]
      right_inv := fun q => by
        induction q using QuotientAddGroup.induction_on with
        | H p =>
          change QuotientAddGroup.mk (((reduce p).1 : ℤ), ((reduce p).2 : ℤ)) =
            QuotientAddGroup.mk p
          rw [QuotientAddGroup.eq, show -(((reduce p).1 : ℤ), ((reduce p).2 : ℤ)) + p =
              p - ((((reduce p).1 : ℕ) : ℤ), (((reduce p).2 : ℕ) : ℤ)) by ext <;> dsimp <;> ring]
          exact hreduce_mod p }
  rw [← Nat.card_congr e, Nat.card_prod, Nat.card_fin, Nat.card_fin]

/-- Every finite subgroup `Φ` of `(L₁.weierstrassCurve.toAffine ⁄ ℂ)(ℂ)` is
`L₂.lattice.map (weierstrassPointHomBC L₁)` for some `L₂ : PeriodPair` with `L₁.lattice ≤ L₂.lattice`. -/
lemma exists_periodPair_of_lattice_le_of_finite (L₁ : PeriodPair)
    (Φ : AddSubgroup (L₁.weierstrassCurve.toAffine ⁄ ℂ).toAffine.Point) [Finite Φ] :
    ∃ L₂ : PeriodPair, L₁.lattice ≤ L₂.lattice ∧
      Φ = L₂.lattice.toAddSubgroup.map (weierstrassPointHomBC L₁) := by
  let _ := Fintype.ofFinite Φ
  let N : ℕ := Fintype.card Φ
  have hN_pos : 0 < N := Fintype.card_pos
  have hN_ne : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hN_pos.ne'
  set Λ₂ : AddSubgroup ℂ := Φ.comap (weierstrassPointHomBC L₁)
  have hL₁_le : L₁.lattice.toAddSubgroup ≤ Λ₂ := fun z hz => by
    change weierstrassPointHomBC L₁ z ∈ Φ
    rw [show weierstrassPointHomBC L₁ z = 0 from by
      rw [← AddMonoidHom.mem_ker, ker_weierstrassPointHomBC]; exact hz]
    exact Φ.zero_mem
  have hmulN : ∀ z ∈ Λ₂, (N : ℤ) • z ∈ L₁.lattice := fun z hz => by
    change (N : ℤ) • z ∈ L₁.lattice.toAddSubgroup
    rw [← ker_weierstrassPointHomBC, AddMonoidHom.mem_ker, map_zsmul, natCast_zsmul]
    exact congrArg Subtype.val
      (addOrderOf_dvd_iff_nsmul_eq_zero.mp addOrderOf_dvd_card :
        N • (⟨weierstrassPointHomBC L₁ z, hz⟩ : Φ) = 0)
  let ψ : (ℤ × ℤ) →+ ℂ :=
    { toFun := fun p => ((p.1 : ℂ) / N) * L₁.ω₁ + ((p.2 : ℂ) / N) * L₁.ω₂
      map_zero' := by simp
      map_add' := fun p q => by simp only [Prod.fst_add, Prod.snd_add, Int.cast_add]; ring }
  let M : AddSubgroup (ℤ × ℤ) := Λ₂.comap ψ
  have hN1 : ((N : ℤ), (0 : ℤ)) ∈ M := by
    change ψ ((N : ℤ), (0 : ℤ)) ∈ Λ₂
    rw [show ψ ((N : ℤ), (0 : ℤ)) = L₁.ω₁ by simp [ψ, hN_ne]]
    exact hL₁_le L₁.ω₁_mem_lattice
  have hN2 : ((0 : ℤ), (N : ℤ)) ∈ M := by
    change ψ ((0 : ℤ), (N : ℤ)) ∈ Λ₂
    rw [show ψ ((0 : ℤ), (N : ℤ)) = L₁.ω₂ by simp [ψ, hN_ne]]
    exact hL₁_le L₁.ω₂_mem_lattice
  obtain ⟨a, c, b, ha_pos, hc_pos, ha_mem, hbc_mem, hbasis, _⟩ :=
    hermite_normal_basis_int_prod M hN_pos hN1 hN2
  let ω₁' := ψ ((a : ℤ), (0 : ℤ))
  let ω₂' := ψ (b, (c : ℤ))
  have hindep : LinearIndependent ℝ ![ω₁', ω₂'] := by
    rw [LinearIndependent.pair_iff]
    intro s t hst
    have hzero := LinearIndependent.pair_iff.mp L₁.indep (s * a / N + t * b / N) (t * c / N) (by
      simp only [ω₁', ω₂', ψ, AddMonoidHom.coe_mk, ZeroHom.coe_mk, Int.cast_zero, zero_div,
        zero_mul, add_zero, Complex.real_smul, Int.cast_natCast] at hst ⊢
      push_cast; linear_combination hst)
    have hNℝ : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN_pos.ne'
    have ht0 : t = 0 := (mul_eq_zero.mp ((div_eq_zero_iff.mp hzero.2).resolve_right hNℝ)).resolve_right
      (Nat.cast_ne_zero.mpr hc_pos.ne')
    have hs0 : s = 0 := by
      have h1 := hzero.1; rw [ht0, zero_mul, zero_div, add_zero] at h1
      exact (mul_eq_zero.mp ((div_eq_zero_iff.mp h1).resolve_right hNℝ)).resolve_right
        (Nat.cast_ne_zero.mpr ha_pos.ne')
    exact ⟨hs0, ht0⟩
  let L₂ : PeriodPair := ⟨ω₁', ω₂', hindep⟩
  have hL2_eq_Λ2 : L₂.lattice.toAddSubgroup = Λ₂ := by
    ext z; constructor
    · intro hz; rcases PeriodPair.mem_lattice.mp hz with ⟨m, n, rfl⟩
      convert Λ₂.add_mem (Λ₂.zsmul_mem ha_mem m) (Λ₂.zsmul_mem hbc_mem n) using 1
      simp [L₂, ω₁', ω₂', zsmul_eq_mul]
    · intro hz
      rcases PeriodPair.mem_lattice.mp (hmulN z hz) with ⟨u, v, huv⟩
      have hψuv : ψ (u, v) = z := by
        dsimp [ψ]; rw [zsmul_eq_mul] at huv; push_cast at huv ⊢
        apply mul_left_cancel₀ hN_ne; field_simp [hN_ne]; linear_combination -huv.symm
      obtain ⟨m, n, hmn⟩ := hbasis (u, v) (by change ψ (u, v) ∈ Λ₂; rwa [hψuv])
      rw [← hψuv, hmn, map_add, map_zsmul, map_zsmul]
      exact PeriodPair.mem_lattice.mpr ⟨m, n, by simp [L₂, ω₁', ω₂', zsmul_eq_mul]⟩
  refine ⟨L₂, fun z hz => by change z ∈ L₂.lattice.toAddSubgroup; rw [hL2_eq_Λ2]; exact hL₁_le hz, ?_⟩
  ext Q
  simp only [AddSubgroup.mem_map]
  constructor
  · intro hQ; obtain ⟨z, rfl⟩ := weierstrassPointHomBC_surjective L₁ Q
    exact ⟨z, by change z ∈ L₂.lattice.toAddSubgroup; rw [hL2_eq_Λ2]; exact hQ, rfl⟩
  · rintro ⟨z, hz, rfl⟩
    change z ∈ L₂.lattice.toAddSubgroup at hz; rwa [hL2_eq_Λ2] at hz

/-- If `Φ` is a cyclic finite subgroup of `L.weierstrassCurve(ℂ)` of order `N > 0`,
then `modularPolynomial N` vanishes at `(L.weierstrassCurve.j, (veluCurve Φ).j)`. -/
lemma evalModular_modularPolynomial_j_veluCurve_eq_zero (L : PeriodPair)
    (Φ : AddSubgroup (L.weierstrassCurve.toAffine ⁄ ℂ).toAffine.Point) [Finite Φ] [IsAddCyclic Φ]
    (hN : 0 < Nat.card Φ) :
    evalModular (modularPolynomial (Nat.card Φ))
      L.weierstrassCurve.j (L.weierstrassCurve.toAffine.veluCurve Φ).j = 0 := by
  have : NeZero (Nat.card Φ) := ⟨hN.ne'⟩
  obtain ⟨L₁', hlat1, hW1, him1⟩ := exists_periodPair_im_pos L
  obtain ⟨L₂, hle, hΦ⟩ := exists_periodPair_of_lattice_le_of_finite L Φ
  obtain ⟨L₂', hlat2, hW2, him2⟩ := exists_periodPair_im_pos L₂
  have hle' : L₁'.lattice ≤ L₂'.lattice := by rwa [hlat1, hlat2]
  have hWvelu : L₂.weierstrassCurve = L.weierstrassCurve.toAffine.veluCurve Φ :=
    weierstrassCurve_eq_veluCurve_of_lattice_le (L₁ := L) (L₂ := L₂) hle Φ hΦ
  let τ₁ : ℍ := ⟨L₁'.ω₁ / L₁'.ω₂, him1⟩
  let τ₂ : ℍ := ⟨L₂'.ω₁ / L₂'.ω₂, him2⟩
  obtain ⟨A, hdetA, hω₁, hω₂⟩ := exists_matrix_lattice_le_pos hle' him1 him2
  have hj_of : ∀ (P : PeriodPair) (hp : 0 < (P.ω₁ / P.ω₂).im),
      P.weierstrassCurve.j = TauCeti.ModularForm.j ⟨P.ω₁ / P.ω₂, hp⟩ := fun P hp => by
    let τ : ℍ := ⟨P.ω₁ / P.ω₂, hp⟩
    have hlat : ((Units.mk0 P.ω₂ P.ω₂_ne_zero) • τ.periodPair).lattice = P.lattice := by
      ext z
      simp only [PeriodPair.mem_lattice, PeriodPair.smul_ω₁, PeriodPair.smul_ω₂,
        UpperHalfPlane.periodPair_ω₁, UpperHalfPlane.periodPair_ω₂, Units.val_mk0, mul_one, τ]
      have hdiv : P.ω₂ * (P.ω₁ / P.ω₂) = P.ω₁ := mul_div_cancel₀ _ P.ω₂_ne_zero
      constructor <;> rintro ⟨m, n, rfl⟩ <;> exact ⟨m, n, by simp [hdiv]⟩
    rw [PeriodPair.weierstrassCurve_j_eq_of_lattice_eq_smul hlat.symm,
      UpperHalfPlane.weierstrassCurve_j_periodPair]
  have hj1 : L.weierstrassCurve.j = TauCeti.ModularForm.j τ₁ := by
    simp_rw [← hW1]; exact hj_of L₁' him1
  have hj2 : (L.weierstrassCurve.toAffine.veluCurve Φ).j = TauCeti.ModularForm.j τ₂ := by
    simp_rw [← hWvelu, ← hW2]; exact hj_of L₂' him2
  let ψ₂ : (ℤ × ℤ) →+ L₂'.lattice.toAddSubgroup :=
    { toFun := fun p => ⟨(p.1 : ℂ) * L₂'.ω₁ + (p.2 : ℂ) * L₂'.ω₂,
        PeriodPair.mem_lattice.mpr ⟨p.1, p.2, rfl⟩⟩
      map_zero' := by ext1; simp
      map_add' := fun p q => by ext1; dsimp; simp only [Int.cast_add]; ring }
  have hψ₂_bij : Function.Bijective ψ₂ := by
    refine ⟨fun p q h => ?_, fun ⟨z, hz⟩ => by
      rcases PeriodPair.mem_lattice.mp hz with ⟨m, n, rfl⟩; exact ⟨(m, n), by ext1; rfl⟩⟩
    have hv := congrArg Subtype.val h
    dsimp [ψ₂] at hv
    have h0 := int_combo_eq_zero_iff L₂' (m := p.1 - q.1) (n := p.2 - q.2) (by
      push_cast; linear_combination hv)
    ext <;> [exact sub_eq_zero.mp h0.1; exact sub_eq_zero.mp h0.2]
  let K : AddSubgroup (ℤ × ℤ) :=
    (L₁'.lattice.toAddSubgroup.comap L₂'.lattice.toAddSubgroup.subtype).comap ψ₂
  have hK_mem : ∀ p : ℤ × ℤ, p ∈ K ↔ ∃ m n : ℤ,
      p = m • (A 0 0, A 0 1) + n • (A 1 0, A 1 1) := fun p => by
    change (p.1 : ℂ) * L₂'.ω₁ + (p.2 : ℂ) * L₂'.ω₂ ∈ L₁'.lattice ↔ _
    constructor
    · intro hp
      rcases PeriodPair.mem_lattice.mp hp with ⟨m, n, hmn⟩
      have h0 := int_combo_eq_zero_iff L₂' (m := p.1 - (m * A 0 0 + n * A 1 0))
        (n := p.2 - (m * A 0 1 + n * A 1 1)) (by
          push_cast; linear_combination hmn.symm + (m : ℂ) * hω₁ + (n : ℂ) * hω₂)
      exact ⟨m, n, by ext <;> dsimp [zsmul_eq_mul] <;> omega⟩
    · rintro ⟨m, n, rfl⟩
      rw [PeriodPair.mem_lattice]
      exact ⟨m, n, by dsimp; simp only [Int.cast_add, Int.cast_mul]
                      linear_combination (m : ℂ) * hω₁ + (n : ℂ) * hω₂⟩
  let qK : (ℤ × ℤ) →+ Φ :=
    { toFun := fun p => ⟨weierstrassPointHomBC L (ψ₂ p : ℂ),
        hΦ ▸ ⟨(ψ₂ p : ℂ), hlat2 ▸ (ψ₂ p).2, rfl⟩⟩
      map_zero' := by ext1; simp
      map_add' := fun p q => by ext1; simp [map_add] }
  have hqK_surj : Function.Surjective qK := by
    rintro ⟨Q, hQ⟩
    rw [hΦ] at hQ
    rcases hQ with ⟨z, hz, rfl⟩
    obtain ⟨p, hp⟩ := hψ₂_bij.2 ⟨z, hlat2 ▸ hz⟩
    exact ⟨p, Subtype.ext (by change weierstrassPointHomBC L (ψ₂ p : ℂ) = _; rw [hp])⟩
  have hqK_ker : qK.ker = K := by
    ext p
    rw [AddMonoidHom.mem_ker, Subtype.ext_iff]
    change weierstrassPointHomBC L (ψ₂ p : ℂ) = 0 ↔ (ψ₂ p : ℂ) ∈ L₁'.lattice
    rw [← AddMonoidHom.mem_ker, ker_weierstrassPointHomBC, hlat1]; rfl
  let eKΦ : ((ℤ × ℤ) ⧸ K) ≃+ Φ :=
    (QuotientAddGroup.quotientAddEquivOfEq hqK_ker.symm).trans
      (QuotientAddGroup.quotientKerEquivOfSurjective qK hqK_surj)
  have hK_cyc : IsAddCyclic ((ℤ × ℤ) ⧸ K) := by
    obtain ⟨g, hg⟩ := ‹IsAddCyclic Φ›
    exact ⟨eKΦ.symm g, fun q => by
      obtain ⟨k, hk⟩ := hg (eKΦ q)
      dsimp only at hk
      exact ⟨k, eKΦ.injective (by rw [map_zsmul, eKΦ.apply_symm_apply, hk])⟩⟩
  set D_pos : ℕ := A.det.natAbs
  have hD_pos : 0 < D_pos := Int.natAbs_pos.mpr hdetA.ne'
  have hD_eq : (D_pos : ℤ) = A.det := Int.natAbs_of_nonneg hdetA.le
  have hKN1 : ((D_pos : ℤ), (0 : ℤ)) ∈ K := (hK_mem _).mpr ⟨A 1 1, -A 0 1, by
    ext <;> dsimp [zsmul_eq_mul] <;> [rw [hD_eq, Matrix.det_fin_two A]; skip] <;> ring⟩
  have hKN2 : ((0 : ℤ), (D_pos : ℤ)) ∈ K := (hK_mem _).mpr ⟨-A 1 0, A 0 0, by
    ext <;> dsimp [zsmul_eq_mul] <;> [skip; rw [hD_eq, Matrix.det_fin_two A]] <;> ring⟩
  obtain ⟨u, w, v, hu_pos, hw_pos, hu_mem, hvw_mem, hK_basis, hcardK⟩ :=
    hermite_normal_basis_int_prod K hD_pos hKN1 hKN2
  have hcard_eq : u * w = Nat.card Φ := by rw [← hcardK, Nat.card_congr eKΦ.toEquiv]
  obtain ⟨b00, b01, hb0⟩ := (hK_mem ((u : ℤ), (0 : ℤ))).mp hu_mem
  obtain ⟨b10, b11, hb1⟩ := (hK_mem (v, (w : ℤ))).mp hvw_mem
  obtain ⟨c00, c01, hc0⟩ := hK_basis (A 0 0, A 0 1) ((hK_mem _).mpr ⟨1, 0, by simp⟩)
  obtain ⟨c10, c11, hc1⟩ := hK_basis (A 1 0, A 1 1) ((hK_mem _).mpr ⟨0, 1, by simp⟩)
  let B : Matrix (Fin 2) (Fin 2) ℤ := !![b00, b01; b10, b11]
  let C : Matrix (Fin 2) (Fin 2) ℤ := !![c00, c01; c10, c11]
  let M₁ : Matrix (Fin 2) (Fin 2) ℤ := !![(u : ℤ), 0; v, (w : ℤ)]
  have hBA : B * A = M₁ := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [B, M₁, Matrix.mul_apply, Fin.sum_univ_two]
    · exact (congrArg Prod.fst hb0).symm
    · exact (congrArg Prod.snd hb0).symm
    · exact (congrArg Prod.fst hb1).symm
    · exact (congrArg Prod.snd hb1).symm
  have hCM : C * M₁ = A := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [C, M₁, Matrix.mul_apply, Fin.sum_univ_two]
    · simpa [zsmul_eq_mul] using (congrArg Prod.fst hc0).symm
    · simpa [zsmul_eq_mul] using (congrArg Prod.snd hc0).symm
    · simpa [zsmul_eq_mul] using (congrArg Prod.fst hc1).symm
    · simpa [zsmul_eq_mul] using (congrArg Prod.snd hc1).symm
  have hCB_det : C.det * B.det = 1 := by
    have hDetEq : (C * B).det * A.det = 1 * A.det := by
      rw [← Matrix.det_mul, Matrix.mul_assoc, hBA, hCM, one_mul]
    rw [← Matrix.det_mul]
    exact mul_right_cancel₀ hdetA.ne' hDetEq
  have hM₁_pos : 0 < M₁.det := by
    simp only [M₁, Matrix.det_fin_two_of, zero_mul, sub_zero]
    exact mul_pos (Nat.cast_pos.mpr hu_pos) (Nat.cast_pos.mpr hw_pos)
  have hB1 : B.det = 1 := Int.eq_one_of_mul_eq_one_left
    (by have : B.det * A.det = M₁.det := by rw [← Matrix.det_mul, hBA]
        nlinarith : 0 < B.det).le hCB_det
  have hDetK : A.det = (Nat.card Φ : ℤ) := by
    have : M₁.det = B.det * A.det := by rw [← hBA, Matrix.det_mul]
    rw [hB1, one_mul] at this
    rw [← this]; simp only [M₁, Matrix.det_fin_two_of, zero_mul, sub_zero]
    exact_mod_cast hcard_eq
  have hPrim : TauCeti.IsPrimitive A := by
    obtain ⟨g, hg⟩ := hK_cyc
    obtain ⟨⟨x₀, y₀⟩, hxy₀⟩ := QuotientAddGroup.mk_surjective g
    obtain ⟨k₁, hk₁⟩ := hg (QuotientAddGroup.mk (1, 0))
    obtain ⟨k₂, hk₂⟩ := hg (QuotientAddGroup.mk (0, 1))
    dsimp only at hk₁ hk₂
    rw [← hxy₀, ← QuotientAddGroup.mk_zsmul, QuotientAddGroup.eq] at hk₁ hk₂
    obtain ⟨m₁, n₁, hmn₁⟩ := (hK_mem _).mp hk₁
    obtain ⟨m₂, n₂, hmn₂⟩ := (hK_mem _).mp hk₂
    have h1a : 1 - (m₁ * A 0 0 + n₁ * A 1 0) = k₁ * x₀ := by
      have h := congrArg Prod.fst hmn₁; dsimp [zsmul_eq_mul] at h; linarith
    have h1b : -(m₁ * A 0 1 + n₁ * A 1 1) = k₁ * y₀ := by
      have h := congrArg Prod.snd hmn₁; dsimp [zsmul_eq_mul] at h; linarith
    have h2a : -(m₂ * A 0 0 + n₂ * A 1 0) = k₂ * x₀ := by
      have h := congrArg Prod.fst hmn₂; dsimp [zsmul_eq_mul] at h; linarith
    have h2b : 1 - (m₂ * A 0 1 + n₂ * A 1 1) = k₂ * y₀ := by
      have h := congrArg Prod.snd hmn₂; dsimp [zsmul_eq_mul] at h; linarith
    let P₁ := m₁ * A 0 0 + n₁ * A 1 0
    let Q₁ := m₁ * A 0 1 + n₁ * A 1 1
    let P₂ := m₂ * A 0 0 + n₂ * A 1 0
    let Q₂ := m₂ * A 0 1 + n₂ * A 1 1
    have hcomb : (1 - Q₂) * P₁ + Q₂ + Q₁ * P₂ = 1 := by
      have h0 : (1 - P₁) * (1 - Q₂) - Q₁ * P₂ = 0 := by
        dsimp [P₁, Q₁, P₂, Q₂]; rw [h1a, h2b]
        calc (k₁ * x₀) * (k₂ * y₀) - Q₁ * P₂ = (k₁ * y₀) * (k₂ * x₀) - Q₁ * P₂ := by ring
          _ = (-Q₁) * (-P₂) - Q₁ * P₂ := by rw [← h1b, ← h2a]
          _ = 0 := by ring
      linear_combination -h0
    rw [TauCeti.isPrimitive_def]
    refine ⟨{
      toFun := fun M => (1 - Q₂) * (m₁ * M 0 0 + n₁ * M 1 0) + (m₂ * M 0 1 + n₂ * M 1 1) +
        Q₁ * (m₂ * M 0 0 + n₂ * M 1 0)
      map_add' := fun M N => by simp only [Matrix.add_apply]; ring
      map_smul' := fun r M => by simp only [Matrix.smul_apply, smul_eq_mul, RingHom.id_apply]; ring }, ?_⟩
    simp only [LinearMap.coe_mk, AddHom.coe_mk]
    dsimp [P₁, Q₁, P₂, Q₂] at hcomb; linear_combination hcomb
  let M : _root_.FixedDetMatrix (Fin 2) ℤ (Nat.card Φ) := ⟨A, hDetK⟩
  have hτ_eq : τ₁ = _root_.FixedDetMatrices.toGLReal (NeZero.ne (Nat.card Φ : ℤ)) M • τ₂ := by
    apply UpperHalfPlane.ext
    rw [UpperHalfPlane.coe_smul_of_det_pos]
    · simp only [UpperHalfPlane.num, UpperHalfPlane.denom]
      rw [coe_toGLReal_apply M 0 0, coe_toGLReal_apply M 0 1,
        coe_toGLReal_apply M 1 0, coe_toGLReal_apply M 1 1]
      have hden_ne : (A 1 0 : ℂ) * (τ₂ : ℂ) + (A 1 1 : ℂ) ≠ 0 := fun h0 => L₁'.ω₂_ne_zero (by
        rw [hω₂]
        calc (A 1 0 : ℂ) * L₂'.ω₁ + (A 1 1 : ℂ) * L₂'.ω₂
            = ((A 1 0 : ℂ) * (τ₂ : ℂ) + (A 1 1 : ℂ)) * L₂'.ω₂ := by
                dsimp [τ₂]; field_simp [L₂'.ω₂_ne_zero]
          _ = 0 := by rw [h0, zero_mul])
      rw [eq_div_iff hden_ne]; dsimp [τ₁, τ₂]; field_simp [L₁'.ω₂_ne_zero, L₂'.ω₂_ne_zero]
      rw [hω₁, hω₂]; ring
    · rw [_root_.FixedDetMatrices.det_toGLReal]; exact_mod_cast hN
  rw [hj1, hj2, evalModular_modularPolynomial_eq_cyclicIsogenyPolynomial, hτ_eq]
  exact TauCeti.ModularForm.isRoot_cyclicIsogenyPolynomial (A := M)
    TauCeti.ModularForm.j_smul_SL2Z hPrim τ₂

end AnalyticVelu

/-! ### Section B: Formal Linear Coefficient of Endomorphisms -/

section FormalCoeff

variable {F : Type*} [Field F]

private lemma isSeparable_of_charZero [CharZero F] {W₁ W₂ : WeierstrassCurve F}
    (ψ : TauCeti.Isogeny W₁.toAffine W₂.toAffine) :
    Algebra.IsSeparable ψ.fieldPullback.fieldRange W₁.toAffine.FunctionField := by
  have : CharZero ψ.fieldPullback.fieldRange :=
    _root_.charZero_of_injective_ringHom (algebraMap F ψ.fieldPullback.fieldRange).injective
  have : PerfectField ψ.fieldPullback.fieldRange := PerfectField.ofCharZero
  have : FiniteDimensional ψ.fieldPullback.fieldRange W₁.toAffine.FunctionField := ψ.finiteDimensional
  have : Algebra.IsAlgebraic ψ.fieldPullback.fieldRange W₁.toAffine.FunctionField :=
    Algebra.IsAlgebraic.of_finite _ _
  exact Algebra.IsAlgebraic.isSeparable_of_perfectField

section TwoCurves

variable {W₁ W₂ : WeierstrassCurve F}

/-- The linear coefficient (`X¹` coefficient of the formal-group power series) of a
morphism `f : Hom W₁.toAffine W₂.toAffine`. -/
def formalLinearCoeff (f : Hom W₁.toAffine W₂.toAffine) : F :=
  PowerSeries.coeff 1 f.formalSeries

@[simp]
lemma formalLinearCoeff_zero :
    formalLinearCoeff (0 : Hom W₁.toAffine W₂.toAffine) = 0 := by
  simp [formalLinearCoeff]

@[simp]
private lemma formalLinearCoeff_variableChangeIsogeny (C : VariableChange F)
    (hC : C • W₁.toAffine = W₂.toAffine) :
    formalLinearCoeff (Hom.ofIsogeny (variableChangeIsogeny C hC)) = (C.u : F) := by
  simp [formalLinearCoeff, Hom.formalSeries_ofIsogeny, coeff_one_formalSeries_variableChangeIsogeny]

section EllipticTarget

variable [W₂.IsElliptic]

lemma formalLinearCoeff_add (f g : Hom W₁.toAffine W₂.toAffine) :
    formalLinearCoeff (f + g) = formalLinearCoeff f + formalLinearCoeff g := by
  dsimp [formalLinearCoeff]
  have hcd : ∀ p : PowerSeries F,
      PowerSeries.coeff 1 p = MvPowerSeries.coeff (Finsupp.single () 1) p :=
    fun p => congrArg (fun L : PowerSeries F →ₗ[F] F => L p)
      (PowerSeries.coeff_def (s := Finsupp.single () 1) Finsupp.single_eq_same)
  rw [Hom.formalSeries_add, hcd, hcd, hcd]
  let G := W₂.formalGroup
  have h00 : G.toPowerSeries.subst ![0, 0] = (0 : PowerSeries F) := by
    have h := congrArg Subtype.val (add_zero (0 : G.Point Unit))
    rwa [FormalGroup.add_apply] at h
  have hc1 : ∀ h : Hom W₁.toAffine W₂.toAffine,
      MvPowerSeries.constantCoeff (h.formalSeries : MvPowerSeries Unit F) = 0 :=
    fun h => Hom.constantCoeff_formalSeries h
  have hord : ∀ h : Hom W₁.toAffine W₂.toAffine,
      ((1 : ℕ) : ℕ∞) ≤ MvPowerSeries.order ((h.formalSeries : MvPowerSeries Unit F) - 0) :=
    fun h => by rw [sub_zero, Nat.cast_one]
                exact MvPowerSeries.one_le_order_iff_constCoeff_eq_zero.mpr (hc1 h)
  have hsub := G.coeff_subst_sub_subst_of_degree_le
    (hc1 f) MvPowerSeries.constantCoeff_zero (hc1 g) MvPowerSeries.constantCoeff_zero
    (hord f) (hord g) (e := Finsupp.single () 1) (by rw [Finsupp.degree_single])
  rw [h00] at hsub
  simpa only [sub_zero] using hsub

lemma formalLinearCoeff_neg (f : Hom W₁.toAffine W₂.toAffine) :
    formalLinearCoeff (-f) = -formalLinearCoeff f := by
  have h := formalLinearCoeff_add f (-f)
  rw [add_neg_cancel, formalLinearCoeff_zero] at h
  exact eq_neg_of_add_eq_zero_right h.symm

lemma formalLinearCoeff_sub (f g : Hom W₁.toAffine W₂.toAffine) :
    formalLinearCoeff (f - g) = formalLinearCoeff f - formalLinearCoeff g := by
  rw [sub_eq_add_neg, formalLinearCoeff_add, formalLinearCoeff_neg, sub_eq_add_neg]

/-- In characteristic zero, `formalLinearCoeff` on `Hom W₁.toAffine W₂.toAffine` is injective. -/
lemma formalLinearCoeff_injective [CharZero F] :
    Function.Injective (formalLinearCoeff (W₁ := W₁) (W₂ := W₂)) := by
  intro f g hfg
  have hsub : formalLinearCoeff (f - g) = 0 := by rw [formalLinearCoeff_sub, hfg, sub_self]
  by_contra hne
  rcases Hom.eq_zero_or_exists_ofIsogeny (f - g) with h0 | ⟨ψ, hψ⟩
  · exact sub_ne_zero.mpr hne h0
  · have := isSeparable_of_charZero ψ
    have hcoeff := coeff_one_formalSeries_ne_zero_of_isSeparable ψ
    rw [hψ, show formalLinearCoeff (Hom.ofIsogeny ψ) =
      PowerSeries.coeff 1 ψ.formalSeries from by simp [formalLinearCoeff]] at hsub
    exact hcoeff hsub

end EllipticTarget

end TwoCurves

@[simp]
lemma formalLinearCoeff_comp {W₁ W₂ W₃ : WeierstrassCurve F}
    (g : Hom W₂.toAffine W₃.toAffine) (f : Hom W₁.toAffine W₂.toAffine) :
    formalLinearCoeff (g.comp f) = formalLinearCoeff g * formalLinearCoeff f := by
  dsimp [formalLinearCoeff]
  rw [Hom.formalSeries_comp]
  exact PowerSeries.coeff_one_subst (Hom.constantCoeff_formalSeries f) g.formalSeries

@[simp]
private lemma formalLinearCoeff_veluIsogeny (W : WeierstrassCurve F) [W.IsElliptic] [W.IsShortNF]
    (Φ : AddSubgroup (W.toAffine ⁄ F).toAffine.Point) [Finite Φ] :
    formalLinearCoeff (Hom.ofIsogeny (veluIsogeny W.toAffine Φ)) = 1 := by
  simp [formalLinearCoeff, Hom.formalSeries_ofIsogeny, coeff_one_formalSeries_veluIsogeny]

/-- `formalLinearCoeff` as a ring homomorphism `Hom W.toAffine W.toAffine →+* F`. -/
def formalLinearCoeffRingHom (W : WeierstrassCurve F) [W.IsElliptic] :
    Hom W.toAffine W.toAffine →+* F where
  toFun := formalLinearCoeff
  map_one' := by simp [formalLinearCoeff, Hom.formalSeries_id]
  map_mul' f g := formalLinearCoeff_comp f g
  map_zero' := formalLinearCoeff_zero
  map_add' := formalLinearCoeff_add

/-- Base change along `ι : F →+* K` commutes with `formalLinearCoeff`. -/
lemma formalLinearCoeff_map {K : Type*} [Field K] (ι : F →+* K)
    {W₁ W₂ : WeierstrassCurve F} (f : Hom W₁.toAffine W₂.toAffine) :
    formalLinearCoeff (f.map ι) = ι (formalLinearCoeff f) := by
  simp [formalLinearCoeff, hom_formalSeries_map]

section HomCast

variable {W₁ W₁' W₂ W₂' : WeierstrassCurve F}

private noncomputable def homCast (h₁ : W₁ = W₁') (h₂ : W₂ = W₂')
    (f : Hom W₁.toAffine W₂.toAffine) : Hom W₁'.toAffine W₂'.toAffine :=
  h₂ ▸ h₁ ▸ f

private lemma formalLinearCoeff_homCast
    (h₁ : W₁ = W₁') (h₂ : W₂ = W₂') (f : Hom W₁.toAffine W₂.toAffine) :
    formalLinearCoeff (homCast h₁ h₂ f) = formalLinearCoeff f := by
  subst h₁; subst h₂; rfl

end HomCast

end FormalCoeff

/-! ### Section C: Complex Endomorphism Ring, Base Change, and Hilbert Class Polynomial -/

section ComplexCM

section EndLattice

variable (L : PeriodPair)

/-- The subring of `ℂ` preserving the lattice `L.lattice`. -/
def endLattice : Subring ℂ where
  carrier := {α : ℂ | ∀ z ∈ L.lattice, α * z ∈ L.lattice}
  mul_mem' hα hβ z hz := by rw [mul_assoc]; exact hα _ (hβ z hz)
  one_mem' z hz := by simpa using hz
  add_mem' hα hβ z hz := by rw [add_mul]; exact L.lattice.add_mem (hα z hz) (hβ z hz)
  zero_mem' z _ := by simp [L.lattice.zero_mem]
  neg_mem' hα z hz := by rw [neg_mul]; exact L.lattice.neg_mem (hα z hz)

private lemma formalLinearCoeff_mem_endLattice
    (f : Hom L.weierstrassCurve.toAffine L.weierstrassCurve.toAffine) :
    formalLinearCoeff f ∈ endLattice L := by
  rcases Hom.eq_zero_or_exists_ofIsogeny f with rfl | ⟨ψ, rfl⟩
  · simp [formalLinearCoeff, (endLattice L).zero_mem]
  · have := isSeparable_of_charZero ψ
    obtain ⟨C, ⟨hC, hfac⟩, -⟩ :=
      existsUnique_variableChangeIsogeny_comp_veluIsogeny_eq_of_isSeparable ψ
    have hα : formalLinearCoeff (Hom.ofIsogeny ψ) = (C.u : ℂ) := by
      rw [← hfac, ← Hom.ofIsogeny_comp_ofIsogeny, formalLinearCoeff_comp,
        formalLinearCoeff_variableChangeIsogeny, formalLinearCoeff_veluIsogeny, mul_one]
    rw [hα]
    have : Finite ψ.ker := ψ.finite_ker
    obtain ⟨L₂, hle, hΦ⟩ := exists_periodPair_of_lattice_le_of_finite L ψ.ker
    have hV : L₂.weierstrassCurve = L.weierstrassCurve.toAffine.veluCurve ψ.ker :=
      weierstrassCurve_eq_veluCurve_of_lattice_le hle ψ.ker hΦ
    have : (C • L₂.weierstrassCurve.toAffine).IsShortNF := by
      rw [show C • L₂.weierstrassCurve.toAffine = L.weierstrassCurve.toAffine from by
        rw [hV]; exact hC]
      exact L.isShortNF_weierstrassCurve
    have hC_short : C = ⟨C.u, 0, 0, 0⟩ := VariableChange.eq_mk_u_of_isShortNF L₂.weierstrassCurve C
      (isUnit_iff_ne_zero.mpr (by norm_num : (2 : ℂ) ≠ 0)).isRegular
      (isUnit_iff_ne_zero.mpr (by norm_num : (3 : ℂ) ≠ 0)).isRegular
    have hlat : (C.u • L₂).lattice = L.lattice := PeriodPair.weierstrassCurve_eq_iff_lattice_eq.mp
      (by rw [PeriodPair.weierstrassCurve_smul, ← hC_short, hV]; exact hC)
    intro z hz
    rcases PeriodPair.mem_lattice.mp (hle hz) with ⟨m, n, hmn⟩
    rw [← hlat, PeriodPair.mem_lattice]
    exact ⟨m, n, by rw [PeriodPair.smul_ω₁, PeriodPair.smul_ω₂, ← hmn]; ring⟩

/-- The analytic endomorphism ring isomorphism `End_ℂ(L.weierstrassCurve) ≃+* endLattice L`. -/
def endRingEquivEndLattice :
    Hom L.weierstrassCurve.toAffine L.weierstrassCurve.toAffine ≃+* endLattice L := by
  let toEnd : Hom L.weierstrassCurve.toAffine L.weierstrassCurve.toAffine →+* endLattice L :=
    { toFun := fun f => ⟨formalLinearCoeff f, formalLinearCoeff_mem_endLattice L f⟩
      map_one' := Subtype.ext (formalLinearCoeffRingHom L.weierstrassCurve).map_one
      map_mul' := fun f g => Subtype.ext ((formalLinearCoeffRingHom L.weierstrassCurve).map_mul f g)
      map_zero' := Subtype.ext (formalLinearCoeffRingHom L.weierstrassCurve).map_zero
      map_add' := fun f g => Subtype.ext ((formalLinearCoeffRingHom L.weierstrassCurve).map_add f g) }
  refine RingEquiv.ofBijective toEnd ⟨fun _ _ hf => formalLinearCoeff_injective (congrArg Subtype.val hf), ?_⟩
  rintro ⟨α, hα⟩
  by_cases h0 : α = 0
  · subst h0; exact ⟨0, Subtype.ext formalLinearCoeff_zero⟩
  · let u : ℂˣ := Units.mk0 α h0
    let L₂ := u⁻¹ • L
    have hle : L.lattice ≤ L₂.lattice := fun z hz => by
      rcases PeriodPair.mem_lattice.mp (hα z hz) with ⟨m, n, hmn⟩
      rw [PeriodPair.mem_lattice]
      refine ⟨m, n, ?_⟩
      rw [PeriodPair.smul_ω₁, PeriodPair.smul_ω₂, Units.val_inv_eq_inv_val]
      calc m * ((u : ℂ)⁻¹ * L.ω₁) + n * ((u : ℂ)⁻¹ * L.ω₂)
          = (u : ℂ)⁻¹ * (m * L.ω₁ + n * L.ω₂) := by ring
        _ = (u : ℂ)⁻¹ * (α * z) := by rw [hmn]
        _ = z := by simp [u, h0]
    let Φ : AddSubgroup (L.weierstrassCurve.toAffine ⁄ ℂ).toAffine.Point :=
      L₂.lattice.toAddSubgroup.map (weierstrassPointHomBC L)
    have : Finite Φ := finite_map_weierstrassPointHom_of_lattice_le hle
    have hV : L₂.weierstrassCurve = L.weierstrassCurve.toAffine.veluCurve Φ :=
      weierstrassCurve_eq_veluCurve_of_lattice_le hle Φ rfl
    let C : VariableChange ℂ := ⟨u, 0, 0, 0⟩
    have hC : C • L.weierstrassCurve.toAffine.veluCurve Φ = L.weierstrassCurve.toAffine := by
      have hlat_eq : (u • L₂).lattice = L.lattice := by
        ext z
        simp only [L₂, PeriodPair.mem_lattice, PeriodPair.smul_ω₁, PeriodPair.smul_ω₂,
          Units.val_inv_eq_inv_val]
        constructor <;> rintro ⟨m, n, rfl⟩ <;> exact ⟨m, n, by field_simp [u.ne_zero]⟩
      rw [← hV, ← PeriodPair.weierstrassCurve_smul]
      exact PeriodPair.weierstrassCurve_eq_of_lattice_eq hlat_eq
    refine ⟨Hom.ofIsogeny ((variableChangeIsogeny C hC).comp
      (veluIsogeny L.weierstrassCurve.toAffine Φ)), Subtype.ext ?_⟩
    change formalLinearCoeff (Hom.ofIsogeny ((variableChangeIsogeny C hC).comp
      (veluIsogeny L.weierstrassCurve.toAffine Φ))) = α
    rw [← Hom.ofIsogeny_comp_ofIsogeny, formalLinearCoeff_comp,
      formalLinearCoeff_variableChangeIsogeny, formalLinearCoeff_veluIsogeny, mul_one]
    rfl

end EndLattice

/-- Any elliptic curve over a field of characteristic zero is isomorphic via a `VariableChange`
to one in short Weierstrass normal form. -/
private lemma exists_isShortNF_variableChange {F : Type*} [Field F] [CharZero F]
    (W : WeierstrassCurve F) :
    ∃ (V : WeierstrassCurve F) (_ : V.IsShortNF) (C : VariableChange F),
      C • W = V := by
  let s : F := -W.a₁ / 2
  let r : F := -(W.a₁ ^ 2 + 4 * W.a₂) / 12
  let t : F := -(W.a₃ + r * W.a₁) / 2
  let C : VariableChange F := ⟨1, r, s, t⟩
  have h2 : (2 : F) ≠ 0 := by norm_num
  have h3 : (3 : F) ≠ 0 := by norm_num
  refine ⟨C • W, ⟨?_, ?_, ?_⟩, C, rfl⟩
  · simp [C, WeierstrassCurve.variableChange_a₁, s]; field_simp [h2]; ring
  · simp [C, WeierstrassCurve.variableChange_a₂, s, r]; field_simp [h2, h3]; ring
  · simp [C, WeierstrassCurve.variableChange_a₃, s, t]; field_simp [h2]; ring

/-- Over an algebraically closed field `K`, any root in `Ω` (along `ι : K →+* Ω`) of a nonzero
polynomial `P.map ι` lies in `Set.range ι`. -/
private lemma mem_range_of_isRoot_map_of_isAlgClosed {K Ω : Type*} [Field K] [IsAlgClosed K]
    [Field Ω] (ι : K →+* Ω) {P : K[X]} (hP : P ≠ 0) {u' : Ω} (hu' : (P.map ι).IsRoot u') :
    u' ∈ Set.range ι := by
  obtain ⟨m, hm⟩ := (Polynomial.splits_iff_exists_multiset).mp (IsAlgClosed.splits P)
  have hmap : P.map ι = Polynomial.C (ι P.leadingCoeff) *
      (m.map (fun a => Polynomial.X - Polynomial.C (ι a))).prod := by
    conv_lhs => rw [hm]; simp [Polynomial.map_multiset_prod]
  rw [hmap, Polynomial.IsRoot, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_multiset_prod, mul_eq_zero] at hu'
  rcases hu' with hlead | hprod
  · exact absurd (Polynomial.leadingCoeff_eq_zero.mp (ι.injective (by simpa using hlead))) hP
  · obtain ⟨p, hp, hpeval⟩ := Multiset.mem_map.mp (Multiset.prod_eq_zero_iff.mp hprod)
    obtain ⟨a, _, rfl⟩ := Multiset.mem_map.mp hp
    simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C] at hpeval
    exact ⟨a, (sub_eq_zero.mp hpeval).symm⟩

private lemma exists_poly_map_eq_of_coeff_mem_range {R S : Type*} [CommRing R] [CommRing S]
    (ι : R →+* S) (P : S[X]) (hcoeff : ∀ i : ℕ, ∃ r : R, ι r = P.coeff i) :
    ∃ Q : R[X], Q.map ι = P := by
  choose c hc using hcoeff
  refine ⟨∑ i ∈ Finset.range (P.natDegree + 1), Polynomial.monomial i (c i), ?_⟩
  ext i
  rw [Polynomial.coeff_map, ← Polynomial.lcoeff_apply, map_sum]
  simp only [Polynomial.lcoeff_apply, Polynomial.coeff_monomial_apply]
  by_cases hi : i < P.natDegree + 1
  · simp [Finset.mem_range.mpr hi, hc i]
  · simp [Finset.mem_range.not.mpr hi,
      Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : P.natDegree < i)]

section AlgClosedMap

variable {K Ω : Type*} [Field K] [CharZero K] [IsAlgClosed K] [Field Ω] (ι : K →+* Ω)

/-- Short-NF + `[IsSepClosed Ω]` case of `surjective_homMap_of_isAlgClosed`. -/
private lemma surjective_homMap_of_isAlgClosed_of_isShortNF_of_isSepClosed [IsSepClosed Ω]
    (A B : WeierstrassCurve K) [A.IsElliptic] [B.IsElliptic] [A.IsShortNF] [B.IsShortNF] :
    Function.Surjective (fun f : Hom A.toAffine B.toAffine => f.map ι) := by
  intro f'
  rcases Hom.eq_zero_or_exists_ofIsogeny f' with rfl | ⟨ψ', hψ'⟩
  · exact ⟨0, Hom.zero_map ι⟩
  · have : CharZero Ω := _root_.charZero_of_injective_ringHom ι.injective
    have := isSeparable_of_charZero ψ'
    obtain ⟨C', ⟨hC', hfac'⟩, -⟩ :=
      existsUnique_variableChangeIsogeny_comp_veluIsogeny_eq_of_isSeparable ψ'
    have hfin_ker : Finite ψ'.ker := ψ'.finite_ker
    let _ : Fintype ψ'.ker := Fintype.ofFinite _
    let Φ : AddSubgroup (A.toAffine ⁄ K).toAffine.Point := ψ'.ker.comap (pointMapBaseChange A ι)
    have hΦ_bij : ∀ Q', Q' ∈ ψ'.ker ↔ ∃ Q ∈ Φ, pointMapBaseChange A ι Q = Q' := by
      intro Q'
      refine ⟨fun hQ' => ?_, by rintro ⟨Q, hQ, rfl⟩; exact hQ⟩
      have hord : ((Fintype.card ψ'.ker : ℤ) • Q') = 0 := by
        rw [natCast_zsmul]
        exact congrArg Subtype.val (addOrderOf_dvd_iff_nsmul_eq_zero.mp addOrderOf_dvd_card :
          (Fintype.card ψ'.ker • (⟨Q', hQ'⟩ : ψ'.ker)) = 0)
      have hQ_range : ∃ Q : (A.toAffine ⁄ K).toAffine.Point, pointMapBaseChange A ι Q = Q' := by
        let _ : Algebra K Ω := ι.toAlgebra
        have hbc : ((A.map ι).toAffine ⁄ Ω).toAffine = (A.baseChange Ω).toAffine := by ext <;> rfl
        let Q'' : (A.baseChange Ω).toAffine.Point :=
          AddEquiv.cast (M := fun V : Affine Ω => V.Point) hbc Q'
        have hord'' : ((Fintype.card ψ'.ker : ℤ) • Q'') = 0 := by
          dsimp [Q'']; rw [← map_zsmul, hord, map_zero]
        obtain ⟨Q₀, hQ₀⟩ := A.mem_range_baseChange_of_zsmul_eq_zero_of_isAlgClosed
          (Int.natCast_ne_zero.mpr (Fintype.card_pos (α := ψ'.ker)).ne') hord''
        let Q : (A.toAffine ⁄ K).toAffine.Point := Affine.Point.equivBaseChangeSelf A.toAffine Q₀
        refine ⟨Q, ?_⟩
        rcases Q₀ with _ | ⟨x, y, hns⟩
        · have hQ0' : Q'' = 0 := by rw [← hQ₀, ← Affine.Point.zero_def, map_zero]
          have hQ'0 : Q' = 0 := (AddEquiv.cast (M := fun V : Affine Ω => V.Point) hbc).injective
            (by rw [map_zero]; exact hQ0')
          have hQzero : Q = 0 := by
            dsimp [Q]; rw [← Affine.Point.zero_def]
            exact (Affine.Point.equivBaseChangeSelf A.toAffine).map_zero
          rw [hQzero, map_zero, hQ'0]
        · have hQnz : Q ≠ 0 := fun h0 => Affine.Point.some_ne_zero _
            ((Affine.Point.equivBaseChangeSelf A.toAffine).injective
              (h0.trans (Affine.Point.equivBaseChangeSelf A.toAffine).map_zero.symm))
          obtain ⟨hns'', hQ''_eq⟩ := (⟨_, by
            rw [← hQ₀]; exact Affine.Point.map_some (f := Algebra.ofId K Ω) hns⟩ :
            ∃ hns'', Q'' = Affine.Point.some (ι x) (ι y) hns'')
          have hQ'_eq : Q' = Affine.Point.some (ι x) (ι y) (hbc.symm ▸ hns'') := by
            have hc : Q' = AddEquiv.cast (M := fun V : Affine Ω => V.Point) hbc.symm Q'' := by
              simp [Q'', AddEquiv.cast_apply]
            rw [hc, hQ''_eq, AddEquiv.cast_apply]
            exact Affine.Point.cast_some hbc.symm hns''
          have hnsA : A.toAffine.Nonsingular x y := hns
          have hQ_def : Q = Affine.Point.equivBaseChangeSelf A.toAffine
              (Affine.Point.some x y hnsA) := rfl
          have hxQ : (pointMapBaseChange A ι Q).xCoord = ι x := by
            rw [xCoord_pointMapBaseChange, hQ_def, Affine.Point.xCoord_equivBaseChangeSelf,
              Affine.Point.xCoord_some]
          have hyQ : (pointMapBaseChange A ι Q).yCoord = ι y := by
            rw [yCoord_pointMapBaseChange, hQ_def, Affine.Point.yCoord_equivBaseChangeSelf,
              Affine.Point.yCoord_some]
          cases hpt : pointMapBaseChange A ι Q with
          | zero => exact absurd (pointMapBaseChange_injective A ι (by rw [hpt, map_zero]; rfl)) hQnz
          | some x₁ y₁ hns₁ =>
            rw [hpt, Affine.Point.xCoord_some] at hxQ
            rw [hpt, Affine.Point.yCoord_some] at hyQ
            subst hxQ hyQ; rw [hQ'_eq]
      obtain ⟨Q, hQ⟩ := hQ_range
      exact ⟨Q, by change pointMapBaseChange A ι Q ∈ ψ'.ker; rwa [hQ], hQ⟩
    have : Finite Φ := Finite.of_injective
      (fun Q : Φ => (⟨pointMapBaseChange A ι Q.1, (hΦ_bij _).mpr ⟨Q.1, Q.2, rfl⟩⟩ : ψ'.ker))
      (fun Q₁ Q₂ h => Subtype.ext (pointMapBaseChange_injective A ι (congrArg Subtype.val h)))
    have hVmap : (A.toAffine.veluCurve Φ).map ι = (A.map ι).toAffine.veluCurve ψ'.ker :=
      map_veluCurve_of_isShortNF ι A Φ ψ'.ker hΦ_bij
    set V := A.toAffine.veluCurve Φ
    have : V.IsShortNF := isShortNF_veluCurve A Φ
    have : ((A.map ι).toAffine.veluCurve ψ'.ker).IsShortNF :=
      hVmap ▸ WeierstrassCurve.isShortNF_map V ι
    have : (C' • ((A.map ι).toAffine.veluCurve ψ'.ker).toAffine).IsShortNF := by
      rw [show C' • ((A.map ι).toAffine.veluCurve ψ'.ker).toAffine = (B.map ι).toAffine from hC']
      exact WeierstrassCurve.isShortNF_map B ι
    have h2Ω : IsRegular (2 : Ω) := (isUnit_iff_ne_zero.mpr (by norm_num : (2 : Ω) ≠ 0)).isRegular
    have h3Ω : IsRegular (3 : Ω) := (isUnit_iff_ne_zero.mpr (by norm_num : (3 : Ω) ≠ 0)).isRegular
    have hC'_short : C' = ⟨C'.u, 0, 0, 0⟩ :=
      VariableChange.eq_mk_u_of_isShortNF ((A.map ι).toAffine.veluCurve ψ'.ker) C' h2Ω h3Ω
    have hinv_pow : ∀ k : ℕ, (C'.u : Ω) ^ k * ((C'.u⁻¹ : Ωˣ) : Ω) ^ k = 1 := fun k => by
      rw [Units.val_inv_eq_inv_val, ← mul_pow, mul_inv_cancel₀ C'.u.ne_zero, one_pow]
    have h4 : (C'.u : Ω) ^ 4 * ι B.a₄ = ι V.a₄ := by
      have h := congrArg WeierstrassCurve.a₄ hC'
      rw [WeierstrassCurve.variableChange_a₄_of_isShortNF
        ((A.map ι).toAffine.veluCurve ψ'.ker) C' h2Ω,
        show ((A.map ι).toAffine.veluCurve ψ'.ker).a₄ = ι V.a₄ by
          rw [← hVmap, WeierstrassCurve.map_a₄], WeierstrassCurve.map_a₄] at h
      calc (C'.u : Ω) ^ 4 * ι B.a₄
          = (C'.u : Ω) ^ 4 * (((C'.u⁻¹ : Ωˣ) : Ω) ^ 4 * ι V.a₄) := by rw [← h]
        _ = ((C'.u : Ω) ^ 4 * ((C'.u⁻¹ : Ωˣ) : Ω) ^ 4) * ι V.a₄ := by ring
        _ = ι V.a₄ := by rw [hinv_pow 4, one_mul]
    have h6 : (C'.u : Ω) ^ 6 * ι B.a₆ = ι V.a₆ := by
      have h := congrArg WeierstrassCurve.a₆ hC'
      rw [WeierstrassCurve.variableChange_a₆_of_isShortNF
        ((A.map ι).toAffine.veluCurve ψ'.ker) C' h2Ω h3Ω,
        show ((A.map ι).toAffine.veluCurve ψ'.ker).a₆ = ι V.a₆ by
          rw [← hVmap, WeierstrassCurve.map_a₆], WeierstrassCurve.map_a₆] at h
      calc (C'.u : Ω) ^ 6 * ι B.a₆
          = (C'.u : Ω) ^ 6 * (((C'.u⁻¹ : Ωˣ) : Ω) ^ 6 * ι V.a₆) := by rw [← h]
        _ = ((C'.u : Ω) ^ 6 * ((C'.u⁻¹ : Ωˣ) : Ω) ^ 6) * ι V.a₆ := by ring
        _ = ι V.a₆ := by rw [hinv_pow 6, one_mul]
    have hu_range : (C'.u : Ω) ∈ Set.range ι := by
      have hB_nz : B.a₄ ≠ 0 ∨ B.a₆ ≠ 0 := by
        by_contra hboth; push Not at hboth
        exact B.isUnit_Δ.ne_zero (by simp [WeierstrassCurve.Δ, WeierstrassCurve.b₂,
          WeierstrassCurve.b₄, WeierstrassCurve.b₆, WeierstrassCurve.b₈, hboth.1, hboth.2])
      have hpow : ∀ {k : ℕ} {a b : K}, 0 < k → b ≠ 0 → (C'.u : Ω) ^ k * ι b = ι a →
          (C'.u : Ω) ∈ Set.range ι := fun {k a b} hk hb hEq => by
        refine mem_range_of_isRoot_map_of_isAlgClosed ι
          (P := Polynomial.X ^ k - Polynomial.C (a / b)) (Polynomial.X_pow_sub_C_ne_zero hk _) ?_
        simp only [Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_C,
          Polynomial.IsRoot, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X,
          Polynomial.eval_C, map_div₀]
        rwa [sub_eq_zero, eq_div_iff ((map_ne_zero_iff ι ι.injective).mpr hb)]
      rcases hB_nz with ha4 | ha6
      · exact hpow (by norm_num) ha4 h4
      · exact hpow (by norm_num) ha6 h6
    obtain ⟨u, hu⟩ := hu_range
    let uK : Kˣ := Units.mk0 u fun hu0 => C'.u.ne_zero (by rw [← hu, hu0, map_zero])
    let C : VariableChange K := ⟨uK, 0, 0, 0⟩
    have hu_inv : ι ((uK⁻¹ : Kˣ) : K) = (C'.u : Ω)⁻¹ := by
      rw [Units.val_inv_eq_inv_val, map_inv₀, show ι (uK : K) = (C'.u : Ω) from hu]
    have hC : C • V.toAffine = B.toAffine := by
      ext <;> apply ι.injective
      · simp [WeierstrassCurve.variableChange_a₁, C]
      · simp [WeierstrassCurve.variableChange_a₂, C]
      · simp [WeierstrassCurve.variableChange_a₃, C]
      · change ι (C • V).a₄ = ι B.a₄
        rw [WeierstrassCurve.variableChange_a₄]
        simp only [C, V.a₁_of_isShortNF, V.a₂_of_isShortNF, V.a₃_of_isShortNF,
          mul_zero, sub_zero, add_zero, zero_pow (by norm_num : 2 ≠ 0), map_mul, map_pow, hu_inv, ← h4]
        field_simp [C'.u.ne_zero]
      · change ι (C • V).a₆ = ι B.a₆
        rw [WeierstrassCurve.variableChange_a₆]
        simp only [C, V.a₁_of_isShortNF, V.a₂_of_isShortNF, V.a₃_of_isShortNF,
          mul_zero, zero_mul, sub_zero, add_zero, zero_pow (by norm_num : 2 ≠ 0),
          zero_pow (by norm_num : 3 ≠ 0), map_mul, map_pow, hu_inv, ← h6]
        field_simp [C'.u.ne_zero]
    let f : Hom A.toAffine B.toAffine :=
      Hom.ofIsogeny ((variableChangeIsogeny C hC).comp (veluIsogeny A.toAffine Φ))
    refine ⟨f, ?_⟩
    apply formalLinearCoeff_injective
    rw [formalLinearCoeff_map, hψ', ← hfac', ← Hom.ofIsogeny_comp_ofIsogeny, formalLinearCoeff_comp,
      formalLinearCoeff_variableChangeIsogeny, formalLinearCoeff_veluIsogeny, mul_one]
    have hf1 : formalLinearCoeff f = (uK : K) := by
      dsimp [f]; rw [← Hom.ofIsogeny_comp_ofIsogeny, formalLinearCoeff_comp,
        formalLinearCoeff_variableChangeIsogeny, formalLinearCoeff_veluIsogeny, mul_one]
    rw [hf1]; exact hu

/-- Base change of `Hom` between elliptic curves over an algebraically closed
characteristic-zero field is surjective onto any field extension. -/
lemma surjective_homMap_of_isAlgClosed (W₁ W₂ : WeierstrassCurve K) [W₁.IsElliptic] [W₂.IsElliptic] :
    Function.Surjective (fun f : Hom W₁.toAffine W₂.toAffine => f.map ι) := by
  have surj_short : ∀ {A B : WeierstrassCurve K} [A.IsElliptic] [B.IsElliptic]
      [A.IsShortNF] [B.IsShortNF],
      Function.Surjective (fun f : Hom A.toAffine B.toAffine => f.map ι) := by
    intro A B _ _ _ _ f'
    let ι₂ : Ω →+* AlgebraicClosure Ω := algebraMap Ω (AlgebraicClosure Ω)
    let ι' : K →+* AlgebraicClosure Ω := ι₂.comp ι
    have hA : (A.map ι).map ι₂ = A.map ι' := by ext <;> simp [ι']
    have hB : (B.map ι).map ι₂ = B.map ι' := by ext <;> simp [ι']
    obtain ⟨f, hf⟩ :=
      surjective_homMap_of_isAlgClosed_of_isShortNF_of_isSepClosed ι' _ _ (homCast hA hB (f'.map ι₂))
    refine ⟨f, ?_⟩
    have : CharZero Ω := _root_.charZero_of_injective_ringHom ι.injective
    apply formalLinearCoeff_injective
    apply ι₂.injective
    have hf' := congrArg formalLinearCoeff hf
    rw [formalLinearCoeff_map, formalLinearCoeff_homCast, formalLinearCoeff_map ι₂] at hf'
    dsimp only [ι'] at hf'
    rw [formalLinearCoeff_map ι]
    exact hf'
  obtain ⟨V₁, hV₁, C₁, rfl⟩ := exists_isShortNF_variableChange W₁
  obtain ⟨V₂, hV₂, C₂, rfl⟩ := exists_isShortNF_variableChange W₂
  intro f'
  have hC₁ : C₁ • W₁.toAffine = (C₁ • W₁).toAffine := rfl
  have hC₂ : C₂⁻¹ • (C₂ • W₂).toAffine = W₂.toAffine := by
    change (C₂⁻¹ • C₂ • W₂).toAffine = W₂.toAffine; rw [inv_smul_smul]
  let φ₁ := Hom.ofIsogeny (variableChangeIsogeny C₁ hC₁)
  let φ₂ := Hom.ofIsogeny (variableChangeIsogeny C₂⁻¹ hC₂)
  have hC₁i : (C₁⁻¹.map ι) • ((C₁ • W₁).map ι).toAffine = (W₁.map ι).toAffine := by
    change ((C₁⁻¹.map ι) • ((C₁ • W₁).map ι)).toAffine = (W₁.map ι).toAffine
    rw [VariableChange.map_inv, ← WeierstrassCurve.map_variableChange, inv_smul_smul]
  have hC₂i : (C₂.map ι) • (W₂.map ι).toAffine = ((C₂ • W₂).map ι).toAffine := by
    change ((C₂.map ι) • (W₂.map ι)).toAffine = ((C₂ • W₂).map ι).toAffine
    rw [← WeierstrassCurve.map_variableChange]
  let ψ₁ := Hom.ofIsogeny (variableChangeIsogeny (C₁⁻¹.map ι) hC₁i)
  let ψ₂ := Hom.ofIsogeny (variableChangeIsogeny (C₂.map ι) hC₂i)
  obtain ⟨g, hg⟩ := surj_short (ψ₂.comp (f'.comp ψ₁))
  refine ⟨φ₂.comp (g.comp φ₁), ?_⟩
  have : CharZero Ω := _root_.charZero_of_injective_ringHom ι.injective
  apply formalLinearCoeff_injective
  rw [formalLinearCoeff_map]
  have hg' := congrArg formalLinearCoeff hg
  rw [formalLinearCoeff_map] at hg'
  have hφ1 : formalLinearCoeff φ₁ = (C₁.u : K) := formalLinearCoeff_variableChangeIsogeny C₁ hC₁
  have hφ2 : formalLinearCoeff φ₂ = (C₂.u : K)⁻¹ := by
    simp [φ₂, VariableChange.inv_def, Units.val_inv_eq_inv_val]
  have hψ1 : formalLinearCoeff ψ₁ = (ι C₁.u)⁻¹ := by
    simp [ψ₁, VariableChange.inv_def, Units.val_inv_eq_inv_val]
  have hψ2 : formalLinearCoeff ψ₂ = ι C₂.u := by simp [ψ₂]
  simp only [formalLinearCoeff_comp] at hg' ⊢
  rw [hφ1, hφ2, map_mul, map_mul, map_inv₀]
  rw [hψ1, hψ2] at hg'
  have hc1 : ι (C₁.u : K) ≠ 0 := (map_ne_zero_iff ι ι.injective).mpr C₁.u.ne_zero
  have hc2 : ι (C₂.u : K) ≠ 0 := (map_ne_zero_iff ι ι.injective).mpr C₂.u.ne_zero
  calc (ι (C₂.u : K))⁻¹ * (ι (formalLinearCoeff g) * ι (C₁.u : K))
      = (ι (C₂.u : K))⁻¹ * ((ι (C₂.u : K) * (formalLinearCoeff f' * (ι (C₁.u : K))⁻¹)) *
          ι (C₁.u : K)) := by rw [hg']
    _ = formalLinearCoeff f' := by field_simp [hc1, hc2]

private noncomputable def endRingEquivMapOfIsAlgClosed (W : WeierstrassCurve K) [W.IsElliptic] :
    Hom W.toAffine W.toAffine ≃+* Hom (W.map ι).toAffine (W.map ι).toAffine :=
  RingEquiv.ofBijective (Hom.mapRingHom ι)
    ⟨fun f g h => Hom.map_injective ι (by simpa [Hom.mapRingHom_apply] using h),
      fun f' => by
        obtain ⟨f, hf⟩ := surjective_homMap_of_isAlgClosed ι W W f'
        exact ⟨f, by simpa [Hom.mapRingHom_apply] using hf⟩⟩

end AlgClosedMap

private noncomputable def endRingEquivOfVariableChange {F : Type*} [Field F] [CharZero F]
    {W₁ W₂ : WeierstrassCurve F} [W₁.IsElliptic] [W₂.IsElliptic]
    (C : VariableChange F) (hC : C • W₁.toAffine = W₂.toAffine) :
    Hom W₁.toAffine W₁.toAffine ≃+* Hom W₂.toAffine W₂.toAffine :=
  have hCinv : C⁻¹ • W₂.toAffine = W₁.toAffine := by rw [← hC, inv_smul_smul]
  let φ : Hom W₁.toAffine W₂.toAffine := Hom.ofIsogeny (variableChangeIsogeny C hC)
  let ψ : Hom W₂.toAffine W₁.toAffine := Hom.ofIsogeny (variableChangeIsogeny C⁻¹ hCinv)
  { toFun := fun f => φ.comp (f.comp ψ)
    invFun := fun g => ψ.comp (g.comp φ)
    left_inv := fun f => formalLinearCoeff_injective (by
      simp only [formalLinearCoeff_comp, φ, ψ, formalLinearCoeff_variableChangeIsogeny,
        VariableChange.inv_def, Units.val_inv_eq_inv_val]
      field_simp [C.u.ne_zero])
    right_inv := fun g => formalLinearCoeff_injective (by
      simp only [formalLinearCoeff_comp, φ, ψ, formalLinearCoeff_variableChangeIsogeny,
        VariableChange.inv_def, Units.val_inv_eq_inv_val]
      field_simp [C.u.ne_zero])
    map_mul' := fun f g => formalLinearCoeff_injective (by
      simp only [Hom.mul_def, formalLinearCoeff_comp, φ, ψ, formalLinearCoeff_variableChangeIsogeny,
        VariableChange.inv_def, Units.val_inv_eq_inv_val]
      field_simp [C.u.ne_zero])
    map_add' := fun f g => formalLinearCoeff_injective (by
      simp only [formalLinearCoeff_add, formalLinearCoeff_comp]; ring) }

/-- For a non-CM elliptic curve over `ℚ`, no Hilbert class polynomial vanishes at `W.j`. -/
lemma hilbertClassPolynomial_eval_ne_zero_of_isNonCM (W : WeierstrassCurve ℚ) [W.IsElliptic]
    (hNonCM : ¬ W.toAffine.HasGeometricCM) {n : ℕ} [NeZero n] :
    (TauCeti.BinaryQuadraticForm.hilbertClassPolynomial n).aeval (W.j : ℂ) ≠ 0 := by
  intro hroot
  change Polynomial.eval (W.j : ℂ) (TauCeti.BinaryQuadraticForm.hilbertClassPolynomial n) = 0 at hroot
  rw [← Polynomial.IsRoot.def,
    TauCeti.BinaryQuadraticForm.isRoot_hilbertClassPolynomial_iff] at hroot
  obtain ⟨q, hq⟩ := hroot
  induction q using Quotient.inductionOn with
  | h Q =>
    let τ : ℍ := TauCeti.BinaryQuadraticForm.root ⟨Q.1, Q.2.1⟩
    let L : PeriodPair := τ.periodPair
    have hj : L.weierstrassCurve.j = (W.baseChange ℂ).j := by
      have hq1 : (W.baseChange ℂ).j = (W.j : ℂ) := WeierstrassCurve.map_j W (algebraMap ℚ ℂ)
      rw [hq1, ← hq]
      change L.weierstrassCurve.j = TauCeti.BinaryQuadraticForm.singularModulus n (Quotient.mk'' Q)
      rw [TauCeti.BinaryQuadraticForm.singularModulus_mk,
        ← UpperHalfPlane.weierstrassCurve_j_periodPair τ]
    obtain ⟨C, hC⟩ := WeierstrassCurve.exists_variableChange_of_j_eq _ _ hj
    let α : ℂ := (Q.1.a : ℂ) * τ
    have hQeq : (Q.1.a : ℂ) * (τ : ℂ) ^ 2 + Q.1.b * τ + Q.1.c = 0 :=
      (TauCeti.BinaryQuadraticForm.eq_root_iff ⟨Q.1, Q.2.1⟩ τ).mp rfl
    have hα_mem : α ∈ endLattice L := fun z hz => by
      rcases PeriodPair.mem_lattice.mp hz with ⟨m, k, rfl⟩
      rw [UpperHalfPlane.periodPair_ω₁, UpperHalfPlane.periodPair_ω₂, mul_one, PeriodPair.mem_lattice]
      refine ⟨k * Q.1.a - m * Q.1.b, -m * Q.1.c, ?_⟩
      rw [UpperHalfPlane.periodPair_ω₁, UpperHalfPlane.periodPair_ω₂, mul_one]
      push_cast; linear_combination -(m : ℂ) * hQeq
    have hα_notInt : (⟨α, hα_mem⟩ : endLattice L) ∉ Set.range (Int.cast : ℤ → endLattice L) := by
      rintro ⟨k, hk⟩
      have him := congrArg (fun x : endLattice L => (x : ℂ).im) hk
      dsimp only at him
      rw [show ((k : endLattice L) : ℂ) = (k : ℂ) from rfl, Complex.intCast_im,
        show α.im = (Q.1.a : ℝ) * τ.im by simp [α, Complex.mul_im]] at him
      have ha_pos : (0 : ℝ) < Q.1.a := by
        exact_mod_cast (TauCeti.BinaryQuadraticForm.mem_posDef.mp Q.2.1).2
      exact (mul_pos ha_pos τ.im_pos).ne' him.symm
    let fL := (endRingEquivEndLattice L).symm ⟨α, hα_mem⟩
    let φC := variableChangeIsogeny C hC
    have hCinv : C⁻¹ • (W.baseChange ℂ).toAffine = L.weierstrassCurve.toAffine := by
      rw [← hC, inv_smul_smul]
    let ψC := variableChangeIsogeny C⁻¹ hCinv
    let fℂ : Hom (W.baseChange ℂ).toAffine (W.baseChange ℂ).toAffine :=
      (Hom.ofIsogeny φC).comp (fL.comp (Hom.ofIsogeny ψC))
    have hfL_coeff : formalLinearCoeff fL = α :=
      congrArg Subtype.val ((endRingEquivEndLattice L).apply_symm_apply ⟨α, hα_mem⟩)
    have hfℂ_notInt : fℂ ∉ Set.range (Int.cast : ℤ → _) := by
      rintro ⟨k, hk⟩
      have hcoeff : formalLinearCoeff fℂ = (k : ℂ) := by
        rw [← hk]; exact _root_.map_intCast (formalLinearCoeffRingHom (W.baseChange ℂ)) k
      have hfℂ_eq : formalLinearCoeff fℂ = formalLinearCoeff fL := by
        dsimp [fℂ]
        simp only [formalLinearCoeff_comp, φC, ψC, formalLinearCoeff_variableChangeIsogeny,
          VariableChange.inv_def, Units.val_inv_eq_inv_val]
        calc (C.u : ℂ) * (formalLinearCoeff fL * (C.u : ℂ)⁻¹)
            = ((C.u : ℂ) * (C.u : ℂ)⁻¹) * formalLinearCoeff fL := by ring
          _ = formalLinearCoeff fL := by rw [mul_inv_cancel₀ C.u.ne_zero, one_mul]
      rw [hfℂ_eq, hfL_coeff] at hcoeff
      exact hα_notInt ⟨k, Subtype.ext hcoeff.symm⟩
    let ι : SeparableClosure ℚ →+* ℂ := (IsAlgClosed.lift : SeparableClosure ℚ →ₐ[ℚ] ℂ).toRingHom
    have hbase : (W.baseChange (SeparableClosure ℚ)).map ι = W.baseChange ℂ := by ext <;> simp [ι]
    obtain ⟨f_bar, hf_bar⟩ := surjective_homMap_of_isAlgClosed ι
      (W.baseChange (SeparableClosure ℚ)) (W.baseChange (SeparableClosure ℚ))
      (homCast hbase.symm hbase.symm fℂ)
    apply hNonCM
    rw [WeierstrassCurve.hasGeometricCM_iff]
    refine ⟨f_bar, fun ⟨k, hk⟩ => hfℂ_notInt ⟨k, formalLinearCoeff_injective ?_⟩⟩
    have h1 : formalLinearCoeff fℂ = formalLinearCoeff (f_bar.map ι) := by
      dsimp only at hf_bar
      rw [hf_bar, formalLinearCoeff_homCast]
    have hk' : formalLinearCoeff f_bar = (k : SeparableClosure ℚ) := by
      rw [show f_bar = ((k : ℤ) : Hom (W.baseChange (SeparableClosure ℚ)).toAffine
        (W.baseChange (SeparableClosure ℚ)).toAffine) from hk.symm]
      exact _root_.map_intCast (formalLinearCoeffRingHom (W.baseChange (SeparableClosure ℚ))) k
    rw [h1, formalLinearCoeff_map, hk', map_intCast]
    exact _root_.map_intCast (formalLinearCoeffRingHom (W.baseChange ℂ)) k

/-- Every singular modulus `singularModulus n q` is an algebraic integer (`IsIntegral ℤ`). -/
private lemma isIntegral_singularModulus {n : ℕ} [NeZero n]
    (q : TauCeti.BinaryQuadraticForm.PosDefProperClass n) :
    ∃ (N : ℕ) (_ : NeZero N), ¬ IsSquare N ∧
      ((diagModularPolynomial N).map (Int.castRingHom ℂ)).IsRoot
        (TauCeti.BinaryQuadraticForm.singularModulus n q) ∧
      IsIntegral ℤ (TauCeti.BinaryQuadraticForm.singularModulus n q) := by
  induction q using Quotient.inductionOn with
  | h Q =>
    let τ : ℍ := TauCeti.BinaryQuadraticForm.root ⟨Q.1, Q.2.1⟩
    let k : ℤ := (n : ℤ) + |Q.1.b| + 4
    let x : ℤ := 1 + Q.1.a * k
    let A : Matrix (Fin 2) (Fin 2) ℤ := !![x - Q.1.b, -Q.1.c; Q.1.a, x]
    have ha_pos : 0 < Q.1.a := (TauCeti.BinaryQuadraticForm.mem_posDef.mp Q.2.1).2
    have hdisc : Q.1.b ^ 2 - 4 * Q.1.a * Q.1.c = -(n : ℤ) :=
      (TauCeti.BinaryQuadraticForm.mem_posDef.mp Q.2.1).1
    have hdet_eq : 4 * A.det = (2 * x - Q.1.b) ^ 2 + (n : ℤ) := by
      have hdetA : A.det = (x - Q.1.b) * x - (-Q.1.c) * Q.1.a := by simp [A, Matrix.det_fin_two_of]
      linear_combination 4 * hdetA - hdisc
    have hk_pos : (0 : ℤ) < k := by positivity
    have hx_ge : (n : ℤ) + |Q.1.b| + 5 ≤ x := by nlinarith
    have h2x_pos : (n : ℤ) + 9 ≤ 2 * x - Q.1.b := by
      linarith [hx_ge, le_abs_self Q.1.b, abs_nonneg Q.1.b, (Int.natCast_nonneg n : (0 : ℤ) ≤ n)]
    have hdet_pos : 0 < A.det := by
      have : (0 : ℤ) < n := Int.natCast_pos.mpr (NeZero.pos n)
      nlinarith [sq_nonneg (2 * x - Q.1.b)]
    set N : ℕ := A.det.natAbs
    have hN_pos : 0 < N := Int.natAbs_pos.mpr hdet_pos.ne'
    have hN_eq : (N : ℤ) = A.det := Int.natAbs_of_nonneg hdet_pos.le
    have hns : ¬ IsSquare N := by
      rintro ⟨m, hm⟩
      have hm_eq : (4 : ℤ) * (m : ℤ) ^ 2 = (2 * x - Q.1.b) ^ 2 + (n : ℤ) := by
        calc 4 * (m : ℤ) ^ 2 = 4 * (N : ℤ) := by rw [show N = m ^ 2 by rw [hm, sq]]; push_cast; ring
          _ = (2 * x - Q.1.b) ^ 2 + (n : ℤ) := by rw [hN_eq, hdet_eq]
      have hn_pos : (0 : ℤ) < n := Int.natCast_pos.mpr (NeZero.pos n)
      have hlo : (2 * x - Q.1.b) ^ 2 < (2 * (m : ℤ)) ^ 2 := by linarith
      have hhi : (2 * (m : ℤ)) ^ 2 < (2 * x - Q.1.b + 1) ^ 2 := by nlinarith
      have : 2 * x - Q.1.b < 2 * (m : ℤ) := by nlinarith
      have : 2 * (m : ℤ) < 2 * x - Q.1.b + 1 := by nlinarith
      omega
    have hPrim : TauCeti.IsPrimitive A := by
      rw [TauCeti.isPrimitive_def]
      refine ⟨{
        toFun := fun M => M 1 1 - k * M 1 0
        map_add' := fun M N => by simp only [Matrix.add_apply]; ring
        map_smul' := fun r M => by simp only [Matrix.smul_apply, smul_eq_mul, RingHom.id_apply]; ring },
        by simp [A, x]; ring⟩
    have : NeZero N := ⟨hN_pos.ne'⟩
    let FA : _root_.FixedDetMatrix (Fin 2) ℤ N := ⟨A, hN_eq.symm⟩
    have hsmul_τ : _root_.FixedDetMatrices.toGLReal (NeZero.ne (N : ℤ)) FA • τ = τ := by
      apply UpperHalfPlane.ext
      rw [UpperHalfPlane.coe_smul_of_det_pos]
      · simp only [UpperHalfPlane.num, UpperHalfPlane.denom]
        rw [coe_toGLReal_apply FA 0 0, coe_toGLReal_apply FA 0 1,
          coe_toGLReal_apply FA 1 0, coe_toGLReal_apply FA 1 1]
        have hQeq : (Q.1.a : ℂ) * (τ : ℂ) ^ 2 + Q.1.b * τ + Q.1.c = 0 :=
          (TauCeti.BinaryQuadraticForm.eq_root_iff ⟨Q.1, Q.2.1⟩ τ).mp rfl
        have hden_ne : (Q.1.a : ℂ) * (τ : ℂ) + (x : ℂ) ≠ 0 := fun h0 => by
          have him := congrArg Complex.im h0
          simp only [Complex.add_im, Complex.mul_im, Complex.intCast_re, Complex.intCast_im,
            zero_mul, add_zero, Complex.zero_im] at him
          exact (mul_ne_zero (Int.cast_ne_zero.mpr ha_pos.ne') τ.im_pos.ne') him
        change (((x - Q.1.b : ℤ) : ℂ) * (τ : ℂ) + ((-Q.1.c : ℤ) : ℂ)) /
          ((Q.1.a : ℂ) * (τ : ℂ) + (x : ℂ)) = (τ : ℂ)
        rw [div_eq_iff hden_ne]; push_cast; linear_combination -hQeq
      · rw [_root_.FixedDetMatrices.det_toGLReal]; exact_mod_cast hN_pos
    have hdiag : ((diagModularPolynomial N).map (Int.castRingHom ℂ)).IsRoot
        (TauCeti.BinaryQuadraticForm.singularModulus n (Quotient.mk _ Q)) := by
      rw [TauCeti.BinaryQuadraticForm.singularModulus_mk, Polynomial.IsRoot,
        eval_diagModularPolynomial, evalModular_modularPolynomial_eq_cyclicIsogenyPolynomial]
      have h := TauCeti.ModularForm.isRoot_cyclicIsogenyPolynomial (A := FA)
        TauCeti.ModularForm.j_smul_SL2Z hPrim τ
      rwa [hsmul_τ] at h
    have hint : IsIntegral ℤ (TauCeti.BinaryQuadraticForm.singularModulus n (Quotient.mk _ Q)) := by
      have hunit := isUnit_leadingCoeff_diagModularPolynomial_of_not_isSquare (N := N) hns
      refine ⟨Polynomial.C (diagModularPolynomial N).leadingCoeff * diagModularPolynomial N, ?_, ?_⟩
      · rw [Polynomial.Monic, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C]
        rcases Int.isUnit_iff.mp hunit with hc | hc <;> simp [hc]
      · simp only [Polynomial.eval₂_mul, Polynomial.eval₂_C]
        have hz : Polynomial.eval₂ (algebraMap ℤ ℂ)
            (TauCeti.BinaryQuadraticForm.singularModulus n (Quotient.mk _ Q))
            (diagModularPolynomial N) = 0 := by
          rw [show algebraMap ℤ ℂ = Int.castRingHom ℂ from rfl, Polynomial.eval₂_eq_eval_map]
          exact hdiag
        rw [hz, mul_zero]
    exact ⟨N, ⟨hN_pos.ne'⟩, hns, hdiag, hint⟩

/-- Characterization of `endLattice τ.periodPair` for a primitive positive-definite quadratic
form `Q`: every multiplier has the form `u + v * (Q.a * τ)` with `u, v : ℤ`. -/
private lemma mem_endLattice_periodPair_root_iff {n : ℕ} [NeZero n]
    (Q : ↥(TauCeti.BinaryQuadraticForm.posDef n ⊓ TauCeti.BinaryQuadraticForm.primitiveForms (-n)))
    (z : ℂ) :
    z ∈ endLattice (TauCeti.BinaryQuadraticForm.root ⟨Q.1, Q.2.1⟩).periodPair ↔
      ∃ u v : ℤ, z = (u : ℂ) + (v : ℂ) * ((Q.1.a : ℂ) *
        (TauCeti.BinaryQuadraticForm.root ⟨Q.1, Q.2.1⟩ : ℂ)) := by
  let τ := TauCeti.BinaryQuadraticForm.root ⟨Q.1, Q.2.1⟩
  have hQeq : (Q.1.a : ℂ) * (τ : ℂ) ^ 2 + Q.1.b * τ + Q.1.c = 0 :=
    (TauCeti.BinaryQuadraticForm.eq_root_iff ⟨Q.1, Q.2.1⟩ τ).mp rfl
  constructor
  · intro hz
    have hz1 : z ∈ τ.periodPair.lattice := by
      simpa using hz (1 : ℂ) (UpperHalfPlane.periodPair_ω₂ τ ▸ τ.periodPair.ω₂_mem_lattice)
    rcases PeriodPair.mem_lattice.mp hz1 with ⟨w, u, hwu⟩
    rw [UpperHalfPlane.periodPair_ω₁, UpperHalfPlane.periodPair_ω₂, mul_one] at hwu
    have hzτ : z * (τ : ℂ) ∈ τ.periodPair.lattice := by
      simpa [UpperHalfPlane.periodPair_ω₁] using hz τ.periodPair.ω₁ τ.periodPair.ω₁_mem_lattice
    rcases PeriodPair.mem_lattice.mp hzτ with ⟨r, s, hrs⟩
    rw [UpperHalfPlane.periodPair_ω₁, UpperHalfPlane.periodPair_ω₂, mul_one] at hrs
    have hmul := congrArg (fun x => (Q.1.a : ℂ) * x) hrs
    rw [show (Q.1.a : ℂ) * (z * (τ : ℂ)) =
        ((-w * Q.1.b + u * Q.1.a : ℤ) : ℂ) * τ + ((-w * Q.1.c : ℤ) : ℂ) by
      rw [← hwu]; push_cast; linear_combination w * hQeq] at hmul
    have h0 := int_combo_eq_zero_iff τ.periodPair (m := Q.1.a * r - (-w * Q.1.b + u * Q.1.a))
      (n := Q.1.a * s - (-w * Q.1.c)) (by
        rw [UpperHalfPlane.periodPair_ω₁, UpperHalfPlane.periodPair_ω₂]
        push_cast at hmul ⊢; linear_combination hmul)
    have hqb : Q.1.a ∣ w * Q.1.b := ⟨u - r, by linarith⟩
    have hqc : Q.1.a ∣ w * Q.1.c := ⟨-s, by linarith⟩
    have hprim : Q.1.IsPrimitive :=
      ((TauCeti.BinaryQuadraticForm.mem_primitiveForms (-n) Q.1).mp Q.2.2).2
    obtain ⟨x, y, zc, hxyz⟩ := hprim.exists_linearCombination_eq_one
    rcases hqb with ⟨kb, hkb⟩; rcases hqc with ⟨kc, hkc⟩
    have hwa : Q.1.a ∣ w := ⟨x * w + y * kb + zc * kc, by
      calc w = w * (x * Q.1.a + y * Q.1.b + zc * Q.1.c) := by rw [hxyz, mul_one]
        _ = x * (w * Q.1.a) + y * (Q.1.a * kb) + zc * (Q.1.a * kc) := by rw [← hkb, ← hkc]; ring
        _ = Q.1.a * (x * w + y * kb + zc * kc) := by ring⟩
    rcases hwa with ⟨v, rfl⟩
    exact ⟨u, v, by rw [← hwu]; push_cast; ring⟩
  · rintro ⟨u, v, rfl⟩ x hx
    rcases PeriodPair.mem_lattice.mp hx with ⟨m, k, rfl⟩
    rw [UpperHalfPlane.periodPair_ω₁, UpperHalfPlane.periodPair_ω₂, mul_one, PeriodPair.mem_lattice]
    refine ⟨u * m + v * Q.1.a * k - v * Q.1.b * m, u * k - v * Q.1.c * m, ?_⟩
    rw [UpperHalfPlane.periodPair_ω₁, UpperHalfPlane.periodPair_ω₂, mul_one]
    push_cast; linear_combination -(v * m : ℂ) * hQeq

/-- A ring isomorphism between the endomorphism lattices of two primitive positive-definite
quadratic forms forces their discriminants to be equal. -/
private lemma discrim_eq_of_endLattice_ringEquiv {n m : ℕ} [NeZero n] [NeZero m]
    (Q₀ : ↥(TauCeti.BinaryQuadraticForm.posDef n ⊓ TauCeti.BinaryQuadraticForm.primitiveForms (-n)))
    (Q₁ : ↥(TauCeti.BinaryQuadraticForm.posDef m ⊓ TauCeti.BinaryQuadraticForm.primitiveForms (-m)))
    (e : endLattice (TauCeti.BinaryQuadraticForm.root ⟨Q₀.1, Q₀.2.1⟩).periodPair ≃+*
         endLattice (TauCeti.BinaryQuadraticForm.root ⟨Q₁.1, Q₁.2.1⟩).periodPair) :
    n = m := by
  have half : ∀ {a₁ b₁ : ℕ} [NeZero a₁] [NeZero b₁]
      (P₀ : ↥(TauCeti.BinaryQuadraticForm.posDef a₁ ⊓ TauCeti.BinaryQuadraticForm.primitiveForms (-a₁)))
      (P₁ : ↥(TauCeti.BinaryQuadraticForm.posDef b₁ ⊓ TauCeti.BinaryQuadraticForm.primitiveForms (-b₁)))
      (φ : endLattice (TauCeti.BinaryQuadraticForm.root ⟨P₀.1, P₀.2.1⟩).periodPair ≃+*
           endLattice (TauCeti.BinaryQuadraticForm.root ⟨P₁.1, P₁.2.1⟩).periodPair),
      b₁ ∣ a₁ := fun {a₁ b₁} _ _ P₀ P₁ φ => by
    let τ₀ := TauCeti.BinaryQuadraticForm.root ⟨P₀.1, P₀.2.1⟩
    let τ₁ := TauCeti.BinaryQuadraticForm.root ⟨P₁.1, P₁.2.1⟩
    let ω₀ : ℂ := (P₀.1.a : ℂ) * τ₀
    have hω₀_mem : ω₀ ∈ endLattice τ₀.periodPair :=
      (mem_endLattice_periodPair_root_iff P₀ ω₀).mpr ⟨0, 1, by simp [ω₀, τ₀]⟩
    have hQ₀ : (P₀.1.a : ℂ) * (τ₀ : ℂ) ^ 2 + P₀.1.b * τ₀ + P₀.1.c = 0 :=
      (TauCeti.BinaryQuadraticForm.eq_root_iff ⟨P₀.1, P₀.2.1⟩ τ₀).mp rfl
    have hd₀ : P₀.1.b ^ 2 - 4 * P₀.1.a * P₀.1.c = -(a₁ : ℤ) :=
      (TauCeti.BinaryQuadraticForm.mem_posDef.mp P₀.2.1).1
    have hsq₀ : (⟨ω₀, hω₀_mem⟩ : endLattice τ₀.periodPair) ^ 2 +
        (P₀.1.b : endLattice τ₀.periodPair) * ⟨ω₀, hω₀_mem⟩ +
        ((P₀.1.a * P₀.1.c : ℤ) : endLattice τ₀.periodPair) = 0 := by
      ext1; dsimp [ω₀]; push_cast; linear_combination (P₀.1.a : ℂ) * hQ₀
    have hsqφ := congrArg φ hsq₀
    simp only [map_add, map_pow, map_mul, map_intCast, map_zero] at hsqφ
    obtain ⟨u, v, huv⟩ := (mem_endLattice_periodPair_root_iff P₁ (φ ⟨ω₀, hω₀_mem⟩ : ℂ)).mp
      (φ ⟨ω₀, hω₀_mem⟩).2
    have hQ₁ : (P₁.1.a : ℂ) * (τ₁ : ℂ) ^ 2 + P₁.1.b * τ₁ + P₁.1.c = 0 :=
      (TauCeti.BinaryQuadraticForm.eq_root_iff ⟨P₁.1, P₁.2.1⟩ τ₁).mp rfl
    have hd₁ : P₁.1.b ^ 2 - 4 * P₁.1.a * P₁.1.c = -(b₁ : ℤ) :=
      (TauCeti.BinaryQuadraticForm.mem_posDef.mp P₁.2.1).1
    let ω₁ : ℂ := (P₁.1.a : ℂ) * τ₁
    have him₁ : (2 * ω₁ + (P₁.1.b : ℂ)) ^ 2 = -((b₁ : ℤ) : ℂ) := by
      dsimp [ω₁]
      linear_combination 4 * (P₁.1.a : ℂ) * hQ₁ + (by exact_mod_cast hd₁ :
        ((P₁.1.b : ℂ) ^ 2 - 4 * P₁.1.a * P₁.1.c = -((b₁ : ℤ) : ℂ)))
    have himφ : (2 * (φ ⟨ω₀, hω₀_mem⟩ : ℂ) + (P₀.1.b : ℂ)) ^ 2 = -((a₁ : ℤ) : ℂ) := by
      have hsqℂ := congrArg Subtype.val hsqφ
      push_cast at hsqℂ
      linear_combination 4 * hsqℂ + (by exact_mod_cast hd₀ :
        ((P₀.1.b : ℂ) ^ 2 - 4 * P₀.1.a * P₀.1.c = -((a₁ : ℤ) : ℂ)))
    let s : ℤ := 2 * u + P₀.1.b - v * P₁.1.b
    let η : ℂ := 2 * ω₁ + (P₁.1.b : ℂ)
    rw [show 2 * (φ ⟨ω₀, hω₀_mem⟩ : ℂ) + (P₀.1.b : ℂ) = (s : ℂ) + (v : ℂ) * η by
      rw [huv]; dsimp [s, η, ω₁]; push_cast; ring] at himφ
    have hlin_η : (2 * (s : ℂ) * (v : ℂ)) * η +
        ((s ^ 2 - v ^ 2 * (b₁ : ℤ) + (a₁ : ℤ) : ℤ) : ℂ) = 0 := by
      push_cast; linear_combination himφ - (v : ℂ) ^ 2 * him₁
    have hη_im : η.im ≠ 0 := by
      have ha₁_pos : (0 : ℝ) < P₁.1.a := by
        exact_mod_cast (TauCeti.BinaryQuadraticForm.mem_posDef.mp P₁.2.1).2
      rw [show η.im = 2 * (P₁.1.a : ℝ) * τ₁.im by simp [η, ω₁, Complex.mul_im]; ring]
      exact mul_ne_zero (mul_ne_zero two_ne_zero ha₁_pos.ne') τ₁.im_pos.ne'
    have him0 : ((2 * s * v : ℤ) : ℝ) * η.im = 0 := by
      have h := congrArg Complex.im hlin_η
      simp only [Complex.add_im, Complex.mul_im, Complex.mul_re, Complex.intCast_re,
        Complex.intCast_im, Complex.re_ofNat, Complex.im_ofNat, mul_zero, zero_mul, sub_zero,
        add_zero, Complex.zero_im] at h
      push_cast at h ⊢; linarith
    have hsv0 : 2 * s * v = 0 := by exact_mod_cast (mul_eq_zero.mp him0).resolve_right hη_im
    have hv0 : v ≠ 0 := fun hvz => by
      rw [hvz] at huv
      have hω_eq : (⟨ω₀, hω₀_mem⟩ : endLattice τ₀.periodPair) = (u : endLattice τ₀.periodPair) :=
        φ.injective (Subtype.ext (by simp [show (φ ⟨ω₀, hω₀_mem⟩ : ℂ) = (u : ℂ) by simpa using huv]))
      have him := congrArg (fun x : endLattice τ₀.periodPair => (x : ℂ).im) hω_eq
      simp only at him
      have ha₀_pos : (0 : ℝ) < P₀.1.a := by
        exact_mod_cast (TauCeti.BinaryQuadraticForm.mem_posDef.mp P₀.2.1).2
      rw [show ω₀.im = (P₀.1.a : ℝ) * τ₀.im by simp [ω₀, Complex.mul_im]] at him
      exact (mul_ne_zero ha₀_pos.ne' τ₀.im_pos.ne') him
    have hs0 : s = 0 := by rcases mul_eq_zero.mp hsv0 with h | hv; omega; exact absurd hv hv0
    rw [hs0] at himφ
    have hfin : -((v : ℂ) ^ 2 * ((b₁ : ℤ) : ℂ)) = -((a₁ : ℤ) : ℂ) := by
      calc -((v : ℂ) ^ 2 * ((b₁ : ℤ) : ℂ))
          = ((v : ℂ) * η) ^ 2 := by rw [mul_pow, him₁]; ring
        _ = (((0 : ℤ) : ℂ) + (v : ℂ) * η) ^ 2 := by simp
        _ = -((a₁ : ℤ) : ℂ) := himφ
    have hfinℤ : (v ^ 2 * (b₁ : ℤ) : ℤ) = (a₁ : ℤ) := by exact_mod_cast neg_inj.mp hfin
    exact ⟨v.natAbs ^ 2, by exact_mod_cast (by rw [← hfinℤ, Int.natAbs_sq]; ring :
      (a₁ : ℤ) = b₁ * v.natAbs ^ 2)⟩
  exact Nat.dvd_antisymm (half Q₁ Q₀ e.symm) (half Q₀ Q₁ e)

/-- The Hilbert class polynomial `hilbertClassPolynomial n : ℂ[X]` descends to a monic
integer polynomial `H : ℤ[X]`. -/
lemma exists_intPoly_hilbertClassPolynomial {n : ℕ} [NeZero n] :
    ∃ H : ℤ[X], H.Monic ∧
      H.map (Int.castRingHom ℂ) = TauCeti.BinaryQuadraticForm.hilbertClassPolynomial n := by
  let K := AlgebraicClosure ℚ
  let ι : K →+* ℂ := (IsAlgClosed.lift : K →ₐ[ℚ] ℂ).toRingHom
  have hlift : ∀ q : TauCeti.BinaryQuadraticForm.PosDefProperClass n,
      ∃ r : K, ι r = TauCeti.BinaryQuadraticForm.singularModulus n q := fun q => by
    obtain ⟨N, hN_nz, hns, hdiag, _⟩ := isIntegral_singularModulus q
    have : NeZero N := hN_nz
    have hnz : (diagModularPolynomial N).map (algebraMap ℤ K) ≠ 0 := fun h0 => by
      have h0ℂ : (diagModularPolynomial N).map (Int.castRingHom ℂ) = 0 := by
        rw [show Int.castRingHom ℂ = ι.comp (algebraMap ℤ K) from by (ext; simp),
          ← Polynomial.map_map, h0, Polynomial.map_zero]
      have hlc0 := congrArg Polynomial.leadingCoeff h0ℂ
      rw [Polynomial.leadingCoeff_zero,
        Polynomial.leadingCoeff_map_of_injective Int.cast_injective] at hlc0
      exact (isUnit_leadingCoeff_diagModularPolynomial_of_not_isSquare (N := N) hns).ne_zero
        (Int.cast_injective (α := ℂ) (by rwa [Int.cast_zero]))
    have hrootℂ : (((diagModularPolynomial N).map (algebraMap ℤ K)).map ι).IsRoot
        (TauCeti.BinaryQuadraticForm.singularModulus n q) := by
      rwa [Polynomial.map_map, show ι.comp (algebraMap ℤ K) = Int.castRingHom ℂ from by ext; simp]
    exact mem_range_of_isRoot_map_of_isAlgClosed ι hnz hrootℂ
  choose r hr using hlift
  have hr_inj : Function.Injective r := fun q₁ q₂ h =>
    TauCeti.BinaryQuadraticForm.singularModulus_injective (by rw [← hr q₁, ← hr q₂, h])
  let _ : Fintype (TauCeti.BinaryQuadraticForm.PosDefProperClass n) := Fintype.ofFinite _
  let H_K : K[X] := ∏ q : TauCeti.BinaryQuadraticForm.PosDefProperClass n,
    (Polynomial.X - Polynomial.C (r q))
  have hH_K_map : H_K.map ι = TauCeti.BinaryQuadraticForm.hilbertClassPolynomial n := by
    rw [TauCeti.BinaryQuadraticForm.hilbertClassPolynomial_eq_prod]
    simp only [H_K, Polynomial.map_prod, Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C]
    exact Finset.prod_congr rfl fun q _ => by rw [hr q]
  have hgal : ∀ (σ : K ≃ₐ[ℚ] K) (q : TauCeti.BinaryQuadraticForm.PosDefProperClass n),
      ∃ q' : TauCeti.BinaryQuadraticForm.PosDefProperClass n, σ (r q) = r q' := by
    intro σ q
    obtain ⟨N, hN_nz, hns, hdiag, _⟩ := isIntegral_singularModulus q
    have : NeZero N := hN_nz
    have hroot_r : ((diagModularPolynomial N).map (algebraMap ℤ K)).IsRoot (r q) := by
      rw [Polynomial.IsRoot, Polynomial.eval_map]
      apply ι.injective
      rw [Polynomial.hom_eval₂,
        show ι.comp (algebraMap ℤ K) = Int.castRingHom ℂ from by (ext; simp),
        Polynomial.eval₂_eq_eval_map, hr q, map_zero]
      exact hdiag
    have hroot_σ : ((diagModularPolynomial N).map (algebraMap ℤ K)).IsRoot (σ (r q)) := by
      rw [Polynomial.IsRoot, Polynomial.eval_map]
      have h1 := congrArg (σ : K →+* K) (by
        simpa [Polynomial.IsRoot, Polynomial.eval_map] using hroot_r :
        Polynomial.eval₂ (algebraMap ℤ K) (r q) (diagModularPolynomial N) = 0)
      rw [Polynomial.hom_eval₂, map_zero] at h1
      convert h1 using 2
      · ext; simp
      · rfl
    have hroot_ℂ : ((diagModularPolynomial N).map (Int.castRingHom ℂ)).IsRoot (ι (σ (r q))) := by
      rw [Polynomial.IsRoot, Polynomial.eval_map,
        show Int.castRingHom ℂ = ι.comp (algebraMap ℤ K) from by (ext; simp),
        ← Polynomial.hom_eval₂,
        show Polynomial.eval₂ (algebraMap ℤ K) (σ (r q)) (diagModularPolynomial N) = 0 by
          simpa [Polynomial.IsRoot, Polynomial.eval_map] using hroot_σ, map_zero]
    obtain ⟨m, hm_nz, _, _, _, hm_root⟩ :=
      exists_isRoot_hilbertClassPolynomial_of_isRoot_diagModularPolynomial hns hroot_ℂ
    rw [TauCeti.BinaryQuadraticForm.isRoot_hilbertClassPolynomial_iff] at hm_root
    obtain ⟨q₁, hq₁⟩ := hm_root
    have hm_eq_n : n = m := by
      induction q using Quotient.inductionOn with
      | h Q₀ =>
        induction q₁ using Quotient.inductionOn with
        | h Q₁ =>
          let L₀ := (TauCeti.BinaryQuadraticForm.root ⟨Q₀.1, Q₀.2.1⟩).periodPair
          let L₁ := (TauCeti.BinaryQuadraticForm.root ⟨Q₁.1, Q₁.2.1⟩).periodPair
          let W₀ := WeierstrassCurve.ofJ (r (Quotient.mk _ Q₀))
          let W₁ := W₀.map σ.toRingHom
          have hj₀ : L₀.weierstrassCurve.j = (W₀.map ι).j := by
            rw [WeierstrassCurve.map_j, WeierstrassCurve.ofJ_j, hr,
              TauCeti.BinaryQuadraticForm.singularModulus_mk,
              UpperHalfPlane.weierstrassCurve_j_periodPair]
          have hj₁ : L₁.weierstrassCurve.j = (W₁.map ι).j := by
            rw [WeierstrassCurve.map_j,
              show W₁.j = σ (r (Quotient.mk _ Q₀)) by
                simp [W₁, W₀, WeierstrassCurve.map_j, WeierstrassCurve.ofJ_j],
              ← hq₁, TauCeti.BinaryQuadraticForm.singularModulus_mk,
              UpperHalfPlane.weierstrassCurve_j_periodPair]
          obtain ⟨C₀, hC₀⟩ := WeierstrassCurve.exists_variableChange_of_j_eq _ _ hj₀
          obtain ⟨C₁, hC₁⟩ := WeierstrassCurve.exists_variableChange_of_j_eq _ _ hj₁
          exact discrim_eq_of_endLattice_ringEquiv Q₀ Q₁
            (((((((endRingEquivEndLattice L₀).symm.trans
              (endRingEquivOfVariableChange C₀ (congrArg WeierstrassCurve.toAffine hC₀))).trans
              (endRingEquivMapOfIsAlgClosed ι W₀).symm).trans
              (endRingEquivMapOfIsAlgClosed σ.toRingHom W₀)).trans
              (endRingEquivMapOfIsAlgClosed ι W₁)).trans
              (endRingEquivOfVariableChange C₁ (congrArg WeierstrassCurve.toAffine hC₁)).symm).trans
              (endRingEquivEndLattice L₁))
    subst hm_eq_n
    exact ⟨q₁, ι.injective (by rw [hr q₁, ← hq₁])⟩
  have hH_K_fixed : ∀ (σ : K ≃ₐ[ℚ] K) (i : ℕ), σ (H_K.coeff i) = H_K.coeff i := fun σ i => by
    choose f hf using hgal σ
    let π := Equiv.ofBijective f (Finite.injective_iff_bijective.mp fun q₁ q₂ h =>
      hr_inj (σ.injective (by rw [hf q₁, hf q₂, h])))
    have hprod_eq : H_K.map σ.toRingHom = H_K := by
      dsimp [H_K]; rw [Polynomial.map_prod]
      simp only [Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C]
      calc ∏ q, (Polynomial.X - Polynomial.C (σ (r q)))
          = ∏ q, (Polynomial.X - Polynomial.C (r (π q))) :=
              Finset.prod_congr rfl fun q _ => by rw [show r (π q) = σ (r q) from (hf q).symm]
        _ = ∏ q, (Polynomial.X - Polynomial.C (r q)) :=
              π.prod_comp (fun q => Polynomial.X - Polynomial.C (r q))
    simpa [Polynomial.coeff_map] using congrArg (fun P : K[X] => P.coeff i) hprod_eq
  obtain ⟨H_ℚ, hH_ℚ_map⟩ := exists_poly_map_eq_of_coeff_mem_range (algebraMap ℚ K) H_K fun i =>
    (InfiniteGalois.mem_range_algebraMap_iff_fixed (H_K.coeff i)).mpr (hH_K_fixed · i)
  have hH_ℂ_map : H_ℚ.map (algebraMap ℚ ℂ) = TauCeti.BinaryQuadraticForm.hilbertClassPolynomial n := by
    rw [← hH_K_map, ← hH_ℚ_map, Polynomial.map_map]; congr 1; ext; simp
  obtain ⟨H, hH_map⟩ := exists_poly_map_eq_of_coeff_mem_range (algebraMap ℤ ℚ) H_ℚ fun i => by
    apply IsIntegrallyClosed.isIntegral_iff.mp
    have hintℂ : IsIntegral ℤ ((TauCeti.BinaryQuadraticForm.hilbertClassPolynomial n).coeff i) := by
      refine Polynomial.isIntegral_coeff_of_factors _ ?_ ?_ (fun x hx => ?_) i
      · rw [(TauCeti.BinaryQuadraticForm.monic_hilbertClassPolynomial n).leadingCoeff]
        exact isIntegral_one
      · rw [TauCeti.BinaryQuadraticForm.hilbertClassPolynomial_eq_prod]
        exact Polynomial.Splits.prod fun _ _ => Polynomial.Splits.X_sub_C _
      · rw [TauCeti.BinaryQuadraticForm.isRoot_hilbertClassPolynomial_iff] at hx
        obtain ⟨q, rfl⟩ := hx
        obtain ⟨_, _, _, _, hint⟩ := isIntegral_singularModulus q
        exact hint
    rw [← hH_ℂ_map, Polynomial.coeff_map] at hintℂ
    obtain ⟨p, hp_monic, hp_eval⟩ := hintℂ
    exact ⟨p, hp_monic, (algebraMap ℚ ℂ).injective (by
      rw [map_zero, Polynomial.hom_eval₂]; convert hp_eval using 2; ext; simp)⟩
  have hH_map_eq : H.map (Int.castRingHom ℂ) = TauCeti.BinaryQuadraticForm.hilbertClassPolynomial n := by
    rw [← hH_ℂ_map, ← hH_map, Polynomial.map_map]
    congr 1
  refine ⟨H, ?_, hH_map_eq⟩
  rw [Polynomial.Monic]
  apply Int.cast_injective (α := ℂ)
  rw [Int.cast_one,
    ← show (H.map (Int.castRingHom ℂ)).leadingCoeff = (H.leadingCoeff : ℂ) from
      Polynomial.leadingCoeff_map_of_injective Int.cast_injective H,
    hH_map_eq, (TauCeti.BinaryQuadraticForm.monic_hilbertClassPolynomial n).leadingCoeff]

end ComplexCM

end Kummer.Schoof
