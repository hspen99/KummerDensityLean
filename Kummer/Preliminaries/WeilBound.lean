/-
Copyright (c) 2026 Kummer Formalisation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Kummer.Preliminaries.PlaceCounts
public import Kummer.Preliminaries.WeilReciprocity
public import Kummer.Preliminaries.ZetaFunction
public import Kummer.Preliminaries.Stepanov
public import Kummer.Preliminaries.RelativeWeil

/-!
# Umbrella module for the Hasse–Weil bound and relative Weil bound

Re-exports `PlaceCounts`, `WeilReciprocity`, `ZetaFunction`, `Stepanov`, and `RelativeWeil`,
and combines them to state and prove:
- `Kummer.hasse_weil_bound`: the Hasse–Weil bound for any geometrically integral function
  field `F / Fq` over a finite field.
- `Kummer.relative_weil_bound`: the relative Weil bound
  `|#Y(Fq) - #C(Fq)| ≤ 2 (g_Y - g_C) √q` for any unramified abelian Galois extension `Y / C`
  over a finite exact constant field `Fq`.
-/

@[expose] public section

namespace Kummer

/-- **F.K. Schmidt's theorem**: re-exported in `namespace Kummer` from
`Kummer.Preliminaries.exists_divisor_degree_eq_one`. -/
theorem exists_divisor_degree_eq_one
    (Fq F : Type*) [Field Fq] [Finite Fq] [Field F] [Algebra Fq F]
    (hF : TauCeti.IsFunctionField Fq F) (hex : IsIntegrallyClosedIn Fq F) :
    ∃ D : TauCeti.Divisor Fq F, TauCeti.Divisor.degree D = 1 :=
  Kummer.Preliminaries.exists_divisor_degree_eq_one Fq F hF hex

/-- **Hasse–Weil bound** for any algebraic function field `F / Fq` with exact finite constant
field `Fq`: `|#F(Fq) - (q + 1)| ≤ 2 g_F √q`. -/
theorem hasse_weil_bound
    {Fq F : Type*} [Field Fq] [Finite Fq] [Field F] [Algebra Fq F]
    (hF : TauCeti.IsFunctionField Fq F) (hex : IsIntegrallyClosedIn Fq F) :
    |(cardDegOnePlaces Fq F : ℝ) - (Nat.card Fq + 1)| ≤
      2 * (TauCeti.genus Fq F : ℝ) * Real.sqrt (Nat.card Fq) := by
  obtain ⟨d₀, hd₀, C, hbound⟩ := stepanov_bombieri_subseq_bound hF hex
  exact Kummer.Preliminaries.hasse_weil_of_subseq_bound hF hex hd₀ C hbound

/-- **Relative Weil bound** for any unramified abelian Galois extension `Y / C` of algebraic
function fields with exact finite constant field `Fq`:
`|#Y(Fq) - #C(Fq)| ≤ 2 (g_Y - g_C) √q`. -/
theorem relative_weil_bound
    {Fq C Y : Type*} [Field Fq] [Finite Fq] [Field C] [Field Y]
    [Algebra Fq C] [Algebra Fq Y] [Algebra C Y] [IsScalarTower Fq C Y]
    (hC_ff : TauCeti.IsFunctionField Fq C) (hY_ff : TauCeti.IsFunctionField Fq Y)
    (hexC : IsIntegrallyClosedIn Fq C) (hexY : IsIntegrallyClosedIn Fq Y)
    [FiniteDimensional C Y] [IsGalois C Y]
    (hab : ∀ σ τ : Y ≃ₐ[C] Y, σ * τ = τ * σ)
    (hunram : TauCeti.Divisor.different Fq Y hC_ff = 0) :
    |(cardDegOnePlaces Fq Y : ℝ) - (cardDegOnePlaces Fq C : ℝ)| ≤
      2 * ((TauCeti.genus Fq Y : ℝ) - (TauCeti.genus Fq C : ℝ)) * Real.sqrt (Nat.card Fq) := by
  obtain ⟨M, β, hM, hdiff⟩ :=
    relative_zeta_place_sum_diff hC_ff hY_ff hexC hexY hab hunram
  obtain ⟨dC, hdC, CC, hboundC⟩ := stepanov_bombieri_subseq_bound hC_ff hexC
  obtain ⟨dY, hdY, CY, hboundY⟩ := stepanov_bombieri_subseq_bound hY_ff hexY
  obtain ⟨α_C, _, hC⟩ :=
    Kummer.Preliminaries.zeta_roots_with_functional_bound hC_ff hexC hdC CC hboundC
  obtain ⟨α_Y, hnormY, hY⟩ :=
    Kummer.Preliminaries.zeta_roots_with_functional_bound hY_ff hexY hdY CY hboundY
  exact relative_bound_of_zeta_roots hC_ff hY_ff hexC hexY hM hdiff hnormY hY hC

end Kummer
