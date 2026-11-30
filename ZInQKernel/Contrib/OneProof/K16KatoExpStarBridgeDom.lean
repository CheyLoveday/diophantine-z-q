import ZInQKernel.Contrib.OneProof.K16KatoExpStarBridge
import ZInQKernel.Contrib.OneProof.KatoEtaleKatoLocalContRat

/-!
# The bridge's domain side from C2's S5

`katoExpStarBridgeOfCod Z ψ hK cod cod_act` builds a `KatoExpStarBridge Z ψ` whose level-`m` representation is C2's
`katoH1locNatV Z.L m` (`ℚ₂ ⊗_{ℤ₂} katoShapT Z.L.L m`, the induced representation), whose action is C2's
`katoShapMulGQ` (`ℚ₂ ⊗ (id ⊗ [g])`) and whose domain identification is C2's `katoH1locNatLCont` with `katoLocAct_cont`
(S1–S3, S5, Tate (2.2)). The remaining inputs are P1's `KatoFormulaInput` on that representation and the target
identification `cod` with its intertwining (lane (a)'s `filZeroTensorEquiv`, lane (c)'s Artin factor and `cmpF`).

* `katoExpStarEquivariant_of_cod` (PROVED): O1 for any node whose `expStarF` is the resulting bridge's.
-/

noncomputable section

namespace ZInQ.Manuscript.RC.KatoSupport

open ZInQ.Contrib.PAdicHodge ZInQ.Contrib.K16KatoModular

attribute [local instance] KatoNewformRep.acg KatoNewformRep.modQ KatoNewformRep.modZ
  KatoNewformRep.tower KatoNewformRep.fin

variable {E' : WeierstrassCurve ℚ} [E'.IsElliptic] {W : KatoNewformRep E'} {M : ℕ} [NeZero M]
  {Pd : KatoPeriodDatum W}

/-- **The bridge from C2's domain side and a target identification.** -/
def katoExpStarBridgeOfCod (Z : KatoZetaDataLoc W M Pd) (ψ : GK 2 ⊥ →* Multiplicative ℚ_[2])
    (hK : ∀ m : ℕ, KatoFormulaInput ψ (katoH1locNatV Z.L (Nat.toPNat' m)))
    (cod : ∀ m : ℕ, Fil (katoH1locNatV Z.L (Nat.toPNat' m)) 0 ≃ₗ[ℚ_[2]]
      TensorProduct ℚ ℚ_[2] (TensorProduct ℚ Pd.Sf (CyclotomicField m ℚ)))
    (cod_act : ∀ (m : ℕ) [NeZero m] (g : (ZMod m)ˣ) (y : Fil (katoH1locNatV Z.L (Nat.toPNat' m)) 0),
      cod m (DdR.mapFil0 (katoShapMulGQ Z.L (Nat.toPNat' m) (katoUnitsCast m g))
        (katoShapMulGQ_equivariant Z.L (Nat.toPNat' m) (katoUnitsCast m g)) y) =
        katoCycAct Pd.Sf m g (cod m y)) :
    KatoExpStarBridge Z ψ where
  Vm m := katoH1locNatV Z.L (Nat.toPNat' m)
  hK := hK
  act m _ g := katoShapMulGQ Z.L (Nat.toPNat' m) (katoUnitsCast m g)
  act_equiv m _ g := katoShapMulGQ_equivariant Z.L (Nat.toPNat' m) (katoUnitsCast m g)
  act_cont m _ g := katoShapMulGQ_continuous Z.L (Nat.toPNat' m) (katoUnitsCast m g)
  dom m := katoH1locNatLCont Z.L (Nat.toPNat' m)
  dom_act m _ g x := katoLocAct_cont Z.L (Nat.toPNat' m) (katoUnitsCast m g) x
  cod := cod
  cod_act := cod_act

/-- **O1 from C2's domain side and a target identification** (PROVED). -/
theorem katoExpStarEquivariant_of_cod (Z : KatoZetaDataLoc W M Pd) (ψ : GK 2 ⊥ →* Multiplicative ℚ_[2])
    (hK : ∀ m : ℕ, KatoFormulaInput ψ (katoH1locNatV Z.L (Nat.toPNat' m)))
    (cod : ∀ m : ℕ, Fil (katoH1locNatV Z.L (Nat.toPNat' m)) 0 ≃ₗ[ℚ_[2]]
      TensorProduct ℚ ℚ_[2] (TensorProduct ℚ Pd.Sf (CyclotomicField m ℚ)))
    (cod_act : ∀ (m : ℕ) [NeZero m] (g : (ZMod m)ˣ) (y : Fil (katoH1locNatV Z.L (Nat.toPNat' m)) 0),
      cod m (DdR.mapFil0 (katoShapMulGQ Z.L (Nat.toPNat' m) (katoUnitsCast m g))
        (katoShapMulGQ_equivariant Z.L (Nat.toPNat' m) (katoUnitsCast m g)) y) =
        katoCycAct Pd.Sf m g (cod m y))
    (hZ : ∀ m, Z.expStarF m = (katoExpStarBridgeOfCod Z ψ hK cod cod_act).expStarF m) :
    KatoExpStarEquivariant Z :=
  katoExpStarEquivariant_of_bridge _ hZ

end ZInQ.Manuscript.RC.KatoSupport
