import ZInQKernel.Contrib.OneProof.KatoQbarBridge
import ZInQKernel.Contrib.OneProof.RC.Even.ExpStarV2Native
import ZInQKernel.Contrib.OneProof.RC.Even.EllTateClosureBridge

/-!
# `T₂E` over `katoGTOmega` versus `T₂E` over `algebraicClosure ℚ ℚ̄₂`

The change of algebraic closure along `katoQbarEquiv : katoGTOmega ≃ₐ[ℚ] algebraicClosure ℚ ℚ̄₂`
(induced by `katoLEEmb`):

* `tateBridge E : ellTate E katoGTOmega ≃ₗ[ℤ₂] T2Carrier E` (= `ellTateEquiv E katoQbarEquiv`),
  continuous in both directions;
* `tateBridge_equivariant`: for `g ∈ G_{ℚ₂}`, it carries `ρ_E(katoLCIota g)` to `tateRho E g`;
* `tateBridge_proj`: its level-`n` component is `E[2ⁿ](katoGTOmega) ≃ E[2ⁿ](ℚ̄)`, the point map of
  `katoQbarEquiv` (`ellTorsionEquiv`, `coe_ellTorsionEquiv`, `ellPointsEquiv_apply`);
* `exists_tateBridge`: the statement form.

The decidable equality on `ℚ̄₂` is the one `T2Carrier` uses (`decEqQ2bar`, as a local instance, as
in the file defining `T2Carrier`).
-/

noncomputable section

namespace ZInQ.Manuscript.RC.Even.ExpStar

open ZInQ.Manuscript.RC.Even ZInQ.Manuscript.RC.KatoSupport ZInQ.Contrib.PAdicHodge
  ZInQ.Contrib.G9.PkgI4

attribute [local instance] decEqQ2bar

variable (E : WeierstrassCurve ℚ)

/-- `T₂E(katoGTOmega) ≃ₗ[ℤ₂] T₂E(algebraicClosure ℚ ℚ̄₂)`. -/
def tateBridge : ellTate E katoGTOmega ≃ₗ[ℤ_[2]] T2Carrier E :=
  ellTateEquiv E katoQbarEquiv

theorem tateBridge_apply (t : ellTate E katoGTOmega) :
    tateBridge E t = ellTateEquiv E katoQbarEquiv t :=
  rfl

theorem continuous_tateBridge : Continuous (tateBridge E) :=
  continuous_ellTateEquiv E katoQbarEquiv

theorem continuous_tateBridge_symm : Continuous (tateBridge E).symm :=
  continuous_ellTateEquiv_symm E katoQbarEquiv

/-- **Equivariance** (PROVED): `tateBridge (ρ_E(katoLCIota g) t) = tateRho g (tateBridge t)`. -/
theorem tateBridge_equivariant (g : GK 2 ⊥) (t : ellTate E katoGTOmega) :
    tateBridge E (ellTateRep E katoGTOmega (katoLCIota (g : GQp 2)) t) =
      tateRho E g (tateBridge E t) := by
  rw [tateRho_apply]
  exact ellTateEquiv_ellTateRep (fun x => galRestrictQbar_katoQbarEquiv (g : GQp 2) x) t

/-- **Levels** (PROVED): the level-`n` component of `tateBridge t` is `ellTorsionEquiv` of that of
`t`. -/
theorem tateBridge_proj (n : ℕ) (t : ellTate E katoGTOmega) :
    ellTateProj E _ n (tateBridge E t) =
      ellTorsionEquiv E katoQbarEquiv n (ellTateProj E katoGTOmega n t) :=
  ellTateProj_ellTateEquiv E katoQbarEquiv n t

/-- **The bridge, statement form** (PROVED). -/
theorem exists_tateBridge :
    ∃ e : ellTate E katoGTOmega ≃ₗ[ℤ_[2]] T2Carrier E,
      Continuous e ∧ Continuous e.symm ∧
        ∀ (g : GK 2 ⊥) (t : ellTate E katoGTOmega),
          e (ellTateRep E katoGTOmega (katoLCIota (g : GQp 2)) t) = tateRho E g (e t) :=
  ⟨tateBridge E, continuous_tateBridge E, continuous_tateBridge_symm E, tateBridge_equivariant E⟩

end ZInQ.Manuscript.RC.Even.ExpStar
