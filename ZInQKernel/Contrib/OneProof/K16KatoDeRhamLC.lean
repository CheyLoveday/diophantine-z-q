import ZInQKernel.Contrib.OneProof.K16KatoDeRhamPin
import ZInQKernel.Contrib.OneProof.RC.Even.KatoTateBridge
import ZInQKernel.Contrib.OneProof.RC.Even.ExpStarV2Leaves
import ZInQKernel.Contrib.OneProof.K16KatoHK

/-!
# `V(f)(1)` is de Rham, from the L-C leaf `V2DeRhamLeaf E′`

The chain of equivariant `ℚ₂`-linear isomorphisms of `TopRep ℚ₂ (GK 2 ⊥)`:

  `katoVf1 L ≃ katoVf1Twist L 1 1` (identity) `≃ katoTateTwV E′ 1` (the pin, `ℚ₂ ⊗ katoTateIncl`)
  `≃ V2E E′` (`ℚ₂ ⊗` lane (a)'s `tateBridge E′`, the change of algebraic closure along `katoQbarEquiv`).

* `katoTateTwVV2Equiv`, `katoTateTwVV2Equiv_equivariant` (PROVED, from `tateBridge_equivariant`).
* **`katoVf1_isDeRham_of_leaf`** (PROVED): `V2DeRhamLeaf E′ → IsDeRham (katoVf1 L)`, for every lattice `L`.
-/

noncomputable section

namespace ZInQ.Manuscript.RC.KatoSupport

open ZInQ.Contrib.PAdicHodge ZInQ.Contrib.K16KatoModular ZInQ.Manuscript.RC.Even.ExpStar
open ZInQ.Manuscript.RC.Even ZInQ.Contrib.G9.PkgI4
open scoped TensorProduct

attribute [local instance] KatoNewformRep.acg KatoNewformRep.modQ KatoNewformRep.modZ
  KatoNewformRep.tower KatoNewformRep.fin

variable {E' : WeierstrassCurve ℚ} [E'.IsElliptic] {W : KatoNewformRep E'}

/-- `ℚ₂ ⊗ T₂E′(katoGTOmega) ≃ V₂(E′)` (`ℚ₂ ⊗ tateBridge`), on the trivial twist. -/
def katoTateTwVV2Equiv (E' : WeierstrassCurve ℚ) :
    katoTateTwV E' ((1 : (ZMod 1)ˣ →* ℤˣ).comp (katoCycD 1)) ≃ₗ[ℚ_[2]] V2E E' :=
  LinearEquiv.baseChange ℤ_[2] ℚ_[2] _ _ (tateBridge E')

theorem katoTateTwVV2Equiv_equivariant (E' : WeierstrassCurve ℚ) :
    ∀ g x, katoTateTwVV2Equiv E' ((katoTateTwV E' ((1 : (ZMod 1)ˣ →* ℤˣ).comp (katoCycD 1))).ρ g x) =
      (V2E E').ρ g (katoTateTwVV2Equiv E' x) := by
  intro g x
  obtain ⟨x, rfl⟩ := (katoTateTwVCarrier E' ((1 : (ZMod 1)ˣ →* ℤˣ).comp (katoCycD 1))).symm.surjective x
  induction x using TensorProduct.inductionOn with
  | tmul q t =>
    change q ⊗ₜ tateBridge E' (katoRTTwistRep E' ((1 : (ZMod 1)ˣ →* ℤˣ).comp (katoCycD 1))
      (katoLCIota (katoRGofGK g)) t) = (tateRho E' g).baseChange ℚ_[2] (q ⊗ₜ tateBridge E' t)
    rw [LinearMap.baseChange_tmul]
    have h1 : katoRTTwistRep E' ((1 : (ZMod 1)ˣ →* ℤˣ).comp (katoCycD 1)) (katoLCIota (katoRGofGK g)) t =
        ellTateRep E' katoGTOmega (katoLCIota (g : GQp 2)) t := by
      simp only [katoRTTwistRep, MonoidHom.coe_mk, OneHom.coe_mk, MonoidHom.comp_apply, MonoidHom.one_apply,
        Units.val_one, Int.cast_one, one_smul, LinearEquiv.coe_coe]
      rfl
    rw [h1]
    exact congrArg (fun z => q ⊗ₜ[ℤ_[2]] z) (tateBridge_equivariant E' g t)
  | add x y hx hy => simp only [map_add, hx, hy]

attribute [local instance] finiteDimensional_V2E katoVf1_finiteDimensional

/-- **`V(f)(1)` is de Rham** (PROVED from the L-C leaf). -/
theorem katoVf1_isDeRham_of_leaf (L : KatoLattice W) (hLC : V2DeRhamLeaf E') : IsDeRham (katoVf1 L) := by
  have : FiniteDimensional ℚ_[2] (katoVf1Twist L 1 1) := katoVf1_finiteDimensional L
  have : FiniteDimensional ℚ_[2] (katoTateTwV E' ((1 : (ZMod 1)ˣ →* ℤˣ).comp (katoCycD 1))) :=
    LinearEquiv.finiteDimensional (katoTateTwVV2Equiv E').symm
  rw [katoIsDeRham_iff_of_equiv (katoVf1TwistOneEquiv L 1) (katoVf1TwistOneEquiv_equivariant L 1),
    katoIsDeRham_iff_of_equiv (katoVf1TwistTateEquiv L (katoLatIdx L) (katoLatIdx_spec L) 1 1)
      (katoVf1TwistTatePin_equivariant L (katoLatIdx L) (katoLatIdx_spec L) 1 1),
    katoIsDeRham_iff_of_equiv (katoTateTwVV2Equiv E') (katoTateTwVV2Equiv_equivariant E')]
  exact hLC

end ZInQ.Manuscript.RC.KatoSupport
