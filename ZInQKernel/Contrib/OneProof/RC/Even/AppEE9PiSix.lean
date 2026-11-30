import ZInQKernel.Contrib.OneProof.RC.Even.AppEE9PiLevel

/-! # The twist leg of σ₀ through `posToCohomology`

`posToCohomology` commutes with the root-`s` twist identification `towTwPosHomologyIso` (the coefficient map
`towTwTwistEquiv`), by lane (c)'s `posTr_posToCohomology_coeffZ`.
-/

noncomputable section

open CategoryTheory ZInQ.Manuscript.RC.Even ZInQ.Contrib.GaloisPT ZInQ.Contrib.CloudB3RC53
  ZInQ.Contrib.HochschildSerre ZInQ.Contrib.MilneII29Printed

namespace ZInQ.Manuscript.RC.Even.AppE

attribute [local instance 2000] ksDecEq

attribute [local instance] TowTw.instAddCommGroup TowTw.instTopologicalSpace TowTw.instDistribMulAction
  instAddCommGroupDiscModCarrier instTopologicalSpaceDiscModCarrier instDiscreteTopologyDiscModCarrier
  instDistribMulActionDiscModCarrier ellT.instAddCommGroup ellT.instDistribMulAction
  TowTw.instDiscreteTopology

variable (ℓ : ℕ) {N : ℕ} (fam : BinaryFamily N) (hℓ : ℓ ≠ 0)
  [(Ecurve ℓ).IsElliptic] (hM : MilneEC2Prop81C (Ecurve ℓ) (k16S (ellFamilyM ℓ fam)))
  (W : WeierstrassCurve ℤ) (hW : W.map (Int.castRingHom ℚ) = Ecurve ℓ)
  (hgood : ∀ p : ℕ, p.Prime → p ∉ k16S (ellFamilyM ℓ fam) → padicValRat p (Ecurve ℓ).Δ = 0)
  (x : Fin fam.b → ZMod 2) (s : Qbar) (hs : s ^ 2 = (((fam.h x : ℤ) : ℚ) : Qbar)) (hs0 : s ≠ 0)

/-- PROVED: **`posToCohomology` after the twist identification** is `H¹` of the twist after `posToCohomology`. -/
theorem posToCohomology_towTwPosHomologyIso [(ellE ℓ (fam.h x)).IsElliptic] (k : ℕ)
    (z : (posComplex (TauCeti.ofDiscreteModule ℤ (GS (k16S (ellFamilyM ℓ fam)))
        (TowTw (ellTowerData ℓ fam hℓ hM W hW hgood) (towChiX (ellTowerData ℓ fam hℓ hM W hW hgood) x) k))
      (HrealS (k16S (ellFamilyM ℓ fam)))).homology ((1 : ℕ) : ℤ)) :
    (posToCohomology ((discModToTopRep (GS (k16S (ellFamilyM ℓ fam)))).obj
        (towerA (k16S (ellFamilyM ℓ fam)) (ellE ℓ (fam.h x)) (k + 1))) (HrealS (k16S (ellFamilyM ℓ fam))) 1).hom
        ((towTwPosHomologyIso ℓ fam hℓ hM W hW hgood x s hs hs0 k ((1 : ℕ) : ℤ)).hom z) =
      ((forget₂ (TopModuleCat ℤ) (ModuleCat ℤ)).map (ContinuousCohomology.map
        (ContinuousMonoidHom.id (GS (k16S (ellFamilyM ℓ fam))))
        (TauCeti.ofDiscreteModuleIso (towTwTwistEquiv ℓ fam hℓ hM W hW hgood x s hs hs0 k)
          (towTwTwistEquiv_smul ℓ fam hℓ hM W hW hgood x s hs hs0 k)).hom 1)).hom
        ((posToCohomology (TauCeti.ofDiscreteModule ℤ (GS (k16S (ellFamilyM ℓ fam)))
          (TowTw (ellTowerData ℓ fam hℓ hM W hW hgood) (towChiX (ellTowerData ℓ fam hℓ hM W hW hgood) x) k))
          (HrealS (k16S (ellFamilyM ℓ fam))) 1).hom z) :=
  congrArg (fun φ => φ.hom z) (posTr_posToCohomology_naturality
    (TauCeti.ofDiscreteModuleIso (towTwTwistEquiv ℓ fam hℓ hM W hW hgood x s hs hs0 k)
      (towTwTwistEquiv_smul ℓ fam hℓ hM W hW hgood x s hs hs0 k)).hom (HrealS (k16S (ellFamilyM ℓ fam))) 1)

end ZInQ.Manuscript.RC.Even.AppE
