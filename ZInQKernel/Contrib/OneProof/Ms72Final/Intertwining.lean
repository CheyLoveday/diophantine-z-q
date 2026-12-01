import ZInQKernel.Contrib.OneProof.Ms7HK.TateRepInterface
import ZInQKernel.Contrib.Chebotarev.FrobPlace

/-!
# The Tate-representation residual in intertwining form

`Ms7HK.TateRepInterface` asks, for every `E/ℚ` with `Δ ≠ 0`, a `ℤ₂`-linear isomorphism
`e : TateMod E 2 ≃ T₂(E(ℚ̄))` (with `ℚ̄ = AlgebraicClosure ℚ`) such that every `h` acts through
some automorphism `σ_h` of `ℚ̄`, and `σ_h` stabilizes a place over `r` and acts there as
`x ↦ x^r` whenever `IsFrobAt h r`. The Frobenius half holds for `σ_h := h` itself
(`FrobPlace.frobClause`, PROVED from the place construction of the Chebotarev glue). What remains
is the intertwining with `σ_h := h`:

* **`TateRepIntertwining`** (the residual): `∃ e`, `∀ h`, `e ∘ tateRep E 2 h = T₂(h) ∘ e`.
  `GalQ`, `TateMod` and `tateRep` enter exactly as in `TateRepInterface`; `h : GalQ` is read as
  an automorphism of `AlgebraicClosure ℚ` through `C10.GQ`, as `IsFrobAt h r` already does there.
* `tateRepInterface_of_intertwining` (PROVED): `σ_h := h`, Frobenius half by `frobClause h`.
* `eichlerShimuraReduction_of_intertwining`, `frobeniusTateTracePrint_of_intertwining` (PROVED):
  the two leaves from `HasseFrobeniusQuadratic`, `TateRepIntertwining` and `FrobNonScalarPrime`.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms72Final

open WeierstrassCurve WeierstrassCurve.Affine TauCeti
open ZInQ.Manuscript.RC.PrintsArith (GalQ TateMod tateRep)

attribute [local instance] Classical.propDecidable

/-- **The Tate-representation intertwining** (residual). For every `E/ℚ` with `Δ ≠ 0` there is
a `ℤ₂`-linear isomorphism `e : TateMod E 2 ≃ T₂(E(ℚ̄))`, `ℚ̄ = AlgebraicClosure ℚ`, with
`e ∘ tateRep E 2 h = T₂(h) ∘ e` for every `h`, where `T₂(h)` is the action of `h`, read as an
automorphism of `ℚ̄`, on the points. -/
def TateRepIntertwining : Prop :=
  ∀ E : WeierstrassCurve ℚ, E.Δ ≠ 0 →
    ∃ e : TateMod E 2 ≃ₗ[ℤ_[2]]
        TateModule 2 (E.toAffine.baseChange (AlgebraicClosure ℚ)).Point,
      ∀ (h : GalQ) x, e (tateRep E 2 h x) = TateModule.mapLinearMap
        (Point.map (W' := E.toAffine)
          ((h : ZInQ.Contrib.ChebFD.C10.GQ) : AlgebraicClosure ℚ →ₐ[ℚ] AlgebraicClosure ℚ))
          (e x)

/-- **`TateRepInterface` from the intertwining** (PROVED): take `σ_h := h`; the Frobenius half is
`FrobPlace.frobClause h`. -/
theorem tateRepInterface_of_intertwining (hT : TateRepIntertwining) :
    Ms7HK.TateRepInterface := by
  intro E hΔ
  obtain ⟨e, he⟩ := hT E hΔ
  exact ⟨e, fun h => ⟨(h : ZInQ.Contrib.ChebFD.C10.GQ), fun x => he h x,
    ZInQ.Contrib.ChebFD.FrobPlace.frobClause (h : ZInQ.Contrib.ChebFD.C10.GQ)⟩⟩

/-- **`EichlerShimuraReduction` from Hasse III, the intertwining and `FrobNonScalarPrime`**
(PROVED). -/
theorem eichlerShimuraReduction_of_intertwining (hH : Ms7HK.HasseFrobeniusQuadratic)
    (hT : TateRepIntertwining) (hNS : Ms7HK.FrobNonScalarPrime) :
    ZInQ.Contrib.OneProof.Ms3Interface.EichlerShimuraReduction :=
  Ms7HK.eichlerShimuraReduction_of_interface hH (tateRepInterface_of_intertwining hT) hNS

/-- **`FrobeniusTateTracePrint` from Hasse III, the intertwining and `FrobNonScalarPrime`**
(PROVED). -/
theorem frobeniusTateTracePrint_of_intertwining (hH : Ms7HK.HasseFrobeniusQuadratic)
    (hT : TateRepIntertwining) (hNS : Ms7HK.FrobNonScalarPrime) :
    ZInQ.Contrib.OneProof.Ms2Calibration.Blocks.FrobeniusTateTracePrint :=
  Ms7HK.frobeniusTateTracePrint_of_interface hH (tateRepInterface_of_intertwining hT) hNS

end ZInQ.Contrib.OneProof.Ms72Final
