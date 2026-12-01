import ZInQKernel.Contrib.OneProof.RC.Even.ExpStarLocalTwoNative
import ZInQKernel.Contrib.OneProof.RC.Even.ExpStarV2Native

/-! # The local data at `2` on `V₂(E)` (`loc2V2`)

`loc2Native` instantiated at the lattice `T₂(E) ⊂ V₂(E)` (`iotaE`, with its semilinearity, continuity,
equivariance, injectivity and `V₂(E) = ⋃ₙ 2⁻ⁿ ι(T₂(E))` from `ExpStarV2Native`). The remaining inputs are the
identification `β` of the six-term limit with `H¹_cont(G_{ℚ₂}, T₂(E))`, the input `hK` of the dual exponential,
a coordinate on `Fil⁰ D_dR(V₂(E))` with zero kernel, and the `g`-form of Bloch–Kato p. 352 on these objects. -/

noncomputable section

namespace ZInQ.Manuscript.RC.Even.ExpStar

open CategoryTheory Abelian ZInQ.Contrib.EtaleFieldGalois ZInQ.Contrib.HochschildSerre
  ZInQ.Contrib.TopDegreeDescent ZInQ.Contrib.GaloisPT

attribute [local instance] hasExt_gp2 omegaDecEq FinSys.md

section V2

variable {E : WeierstrassCurve ℚ}
  (hfin : ∀ n, Finite (Ext.{0} (trivialZDisc (Gp 2)) (torsMod E (MonoidHom.id (Gp 2)) isOpenStab2 n) 1))
  (β : (sysΩ2 E hfin).L ≃ₗ[ℤ_[2]] ZInQ.Contrib.PAdicHodge.H1Z (T2E E))
  {ψ : ZInQ.Contrib.PAdicHodge.GK 2 ⊥ →* Multiplicative ℚ_[2]}
  (hK : ZInQ.Contrib.PAdicHodge.KatoFormulaInput ψ (V2E E))
  (coord : ZInQ.Contrib.PAdicHodge.Fil (V2E E) 0 →ₗ[ℚ_[2]] ℚ_[2])

variable (E) in
/-- **`H¹(G_{ℚ₂}, T₂(E)) → H¹(G_{ℚ₂}, V₂(E))`**, induced by `ι`. -/
def ratV2 [E.IsElliptic] : ZInQ.Contrib.PAdicHodge.H1Z (T2E E) →+ ZInQ.Contrib.PAdicHodge.H1 (V2E E) :=
  ZInQ.Contrib.PAdicHodge.rat (iotaE E) (iotaE_smul E) (continuous_iotaE E) (iotaE_equivariant E)

/-- **`loc2` on `V₂(E)`** (definitions; `hB` PROVED; `hP352` the `g`-form of Bloch–Kato p. 352 on these
objects). -/
def loc2V2 {hE : E.IsElliptic} (hcoord : LinearMap.ker coord = ⊥)
    (hP352 : ∀ y, y ∈ KΩ2 E hfin ↔ ratV2 E (β y) ∈ ZInQ.Contrib.PAdicHodge.H1g (V2E E)) :
    EllLocalTwoII5 E hE :=
  loc2Native (T := T2E E) (V := V2E E) hfin (iotaE E) (iotaE_smul E) (continuous_iotaE E)
    (iotaE_equivariant E) (iotaE_injective E) (iotaE_span E) β hK coord hcoord hP352

theorem loc2V2_dexpΩ {hE : E.IsElliptic} (hcoord : LinearMap.ker coord = ⊥)
    (hP352 : ∀ y, y ∈ KΩ2 E hfin ↔ ratV2 E (β y) ∈ ZInQ.Contrib.PAdicHodge.H1g (V2E E))
    (y : (sysΩ2 E hfin).L) :
    (loc2V2 (hE := hE) hfin β hK coord hcoord hP352).dexpΩ y =
      coord (ZInQ.Contrib.PAdicHodge.expStar (V2E E) hK (ratV2 E (β y))) := rfl

end V2

end ZInQ.Manuscript.RC.Even.ExpStar
