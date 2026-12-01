import ZInQKernel.Contrib.OneProof.Ms3Interface.FrobTrace
import ZInQKernel.Contrib.OneProof.Ms7HK.Frobenius

/-!
# `EichlerShimuraReduction` from Hasse III and Katz–Mazur 2.3.1

The leaf `EichlerShimuraReduction` asks, for every `E / ℚ`, every odd prime `r` at which the
model is good, every arithmetic Frobenius `h ∈ G_ℚ` at `r` and the place `v` of `ℚ` over `r`, that
`tr(ρ_T(h) | T₂E) = r + 1 - #Ẽ(κ_v)`, with `Ẽ` the reduction of the minimal model at `v`.

This file reduces it to the two inputs of `Ms7HK.Frobenius`, the print `HasseFrobeniusQuadratic`
and `KatzMazurEtale` (now PROVED, `Ms7HK.katzMazurEtale` in `Ms7HK.TwoTorsion`), and two named glue
statements, which are not printed in either source:

* `TateSpecializationFrob`: `ρ_T(h)` on `T₂E` is conjugate, by a `ℤ₂`-linear isomorphism, to the
  Frobenius `π` on `T₂Ẽ` (Galois-equivariant specialization of the `2`-power torsion, together
  with the identification of `h` with `π` on the reduction);
* `FrobNonScalarPrime`: `π` is not a scalar on `T₂Ẽ` when `#κ` is prime, which is the case at
  `κ_v ≅ 𝔽_r`.

Main result: **`eichlerShimuraReduction_of_hasse_km`** (PROVED).
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms7HK

open NumberField IsDedekindDomain
open ZInQ.Manuscript.RC.PrintsArith (GalQ TateMod tateRep)

/-- The residue field `κ_v` of the completion of `ℚ` at a finite place `v`. -/
abbrev resField (v : HeightOneSpectrum (𝓞 ℚ)) : Type :=
  IsLocalRing.ResidueField (v.adicCompletionIntegers ℚ)

/-- The residue field at a finite place of `ℚ` is finite. -/
theorem resField_finite (v : HeightOneSpectrum (𝓞 ℚ)) : Finite (resField v) :=
  Nat.finite_of_card_ne_zero (by
    rw [ZInQ.Manuscript.MsAppELengths.natCard_residueField_adicCompletionIntegers]
    exact (Rat.HeightOneSpectrum.primesEquiv v).2.ne_zero)

/-- The reduction `Ẽ_v` of the minimal model of `E` over `ℚ_v`, the curve whose points the leaf
counts. -/
abbrev redCurve (E : WeierstrassCurve ℚ) (v : HeightOneSpectrum (𝓞 ℚ)) :
    WeierstrassCurve (resField v) :=
  ((ZInQ.Contrib.OneProof.Ms3Interface.placeBaseChange E v).minimal
    (v.adicCompletionIntegers ℚ)).reduction (v.adicCompletionIntegers ℚ)

/-- **Specialization of the `2`-adic Tate module with Frobenius** (GLUE; not printed in Hasse III
or Katz–Mazur 2.3.1). At an odd prime `r` at which the model `E` is good, an arithmetic Frobenius
`h` at `r` and the place `v` over `r`, there is a `ℤ₂`-linear isomorphism
`e : T₂E ≃ T₂Ẽ_v` with `e ∘ ρ_T(h) = π ∘ e`, `π` the `r`-power Frobenius of `T₂Ẽ_v`. Classically:
`E[2ⁿ](ℚ̄) ≅ Ẽ[2ⁿ](𝔽̄_r)` by reduction at the prime of `ℤ̄` defining `h` (Katz–Mazur 2.3.1 and
Hensel), equivariantly for the decomposition group, `h` acting on the residue field as
`x ↦ x ^ r`. -/
def TateSpecializationFrob : Prop :=
  ∀ (E : WeierstrassCurve ℚ) (r : ℕ), r.Prime → r ≠ 2 →
    ZInQ.Manuscript.RC.Nonvanishing.GoodAt E r → ∀ h : GalQ,
      ZInQ.Contrib.ChebFD.C10.IsFrobAt h r → ∀ v : HeightOneSpectrum (𝓞 ℚ),
        ((r : ℕ) : 𝓞 ℚ) ∈ v.asIdeal →
          haveI := resField_finite v
          haveI : Fintype (resField v) := Fintype.ofFinite _
          ∃ e : TateMod E 2 ≃ₗ[ℤ_[2]] T2Red (resField v) (redCurve E v),
            ∀ x, e (tateRep E 2 h x) = frobT (resField v) (redCurve E v) (e x)

/-- The reduction of the minimal model at the place over an odd good prime is elliptic. -/
theorem redCurve_isElliptic {E : WeierstrassCurve ℚ} {r : ℕ} (hr : r.Prime)
    (hg : ZInQ.Manuscript.RC.Nonvanishing.GoodAt E r) (v : HeightOneSpectrum (𝓞 ℚ))
    (hv : ((r : ℕ) : 𝓞 ℚ) ∈ v.asIdeal) : (redCurve E v).IsElliptic :=
  (WeierstrassCurve.hasGoodReduction_iff_isElliptic_reduction _).mp
    (ZInQ.Contrib.OneProof.Ms3Interface.minimal_hasGoodReduction_of_goodAt hr v hv hg)

/-- The residue field at the place over an odd prime `r` has characteristic different from `2`. -/
theorem resField_ringChar_ne_two {r : ℕ} (hr : r.Prime) (hr2 : r ≠ 2)
    {v : HeightOneSpectrum (𝓞 ℚ)} (hv : ((r : ℕ) : 𝓞 ℚ) ∈ v.asIdeal) [Fintype (resField v)] :
    ringChar (resField v) ≠ 2 := by
  intro h2
  obtain ⟨n, -, hn⟩ := FiniteField.card (resField v) (ringChar (resField v))
  have hcard : Fintype.card (resField v) = r := by
    rw [Fintype.card_eq_nat_card]
    exact ZInQ.Manuscript.MsAppELengths.natCard_residueField_adicCompletionIntegers_of_mem hr hv
  rw [hcard, h2] at hn
  have h2r : 2 ∣ r := hn ▸ dvd_pow_self 2 n.ne_zero
  exact hr2 ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hr).mp h2r).symm

/-- **`EichlerShimuraReduction` from Hasse III, Katz–Mazur 2.3.1 and the two glue statements.**
By `TateSpecializationFrob`, `ρ_T(h)` is conjugate to `π` on `T₂Ẽ_v`, so the traces agree
(`LinearMap.trace_conj'`); by `trace_det_frobT` (Hasse's relation, rank `2`, `π` not a scalar
over the prime field `κ_v`), `tr π = q + 1 - #Ẽ_v(κ_v)` with `q = #κ_v = r`. PROVED. -/
theorem eichlerShimuraReduction_of_hasse_km (hH : HasseFrobeniusQuadratic)
    (hK : KatzMazurEtale) (hS : TateSpecializationFrob) (hNS : FrobNonScalarPrime) :
    ZInQ.Contrib.OneProof.Ms3Interface.EichlerShimuraReduction := by
  intro E r hr hr2 hg h hF v hv
  have := resField_finite v
  let _ : Fintype (resField v) := Fintype.ofFinite _
  have := redCurve_isElliptic hr hg v hv
  obtain ⟨e, he⟩ := hS E r hr hr2 hg h hF v hv
  have hconj : e.conj (tateRep E 2 h) = frobT (resField v) (redCurve E v) := by
    ext y
    simp only [LinearEquiv.conj_apply, LinearMap.comp_apply, LinearEquiv.coe_coe]
    rw [he, LinearEquiv.apply_symm_apply]
  have hcard : Fintype.card (resField v) = r := by
    rw [Fintype.card_eq_nat_card]
    exact ZInQ.Manuscript.MsAppELengths.natCard_residueField_adicCompletionIntegers_of_mem hr hv
  have htr := (trace_det_frobT hH hK hNS (hcard ▸ hr) (resField_ringChar_ne_two hr hr2 hv)
    (redCurve E v)).1
  rw [← LinearMap.trace_conj' (tateRep E 2 h) e, hconj, htr, traceTarget, hcard]

end ZInQ.Contrib.OneProof.Ms7HK
