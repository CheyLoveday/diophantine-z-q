import ZInQKernel.Contrib.OneProof.RC.EvenMoving.Assembly
import ZInQKernel.Contrib.OneProof.Ms7Mx.G6.C.RC_EvenExpansion_Assembly

/-! Edition C copy of `ZInQKernel.Contrib.OneProof.RC.EvenMoving.Assembly` (generated): its declarations over the central
normalization, over the restated one (suffix `NC`), with the edition's patch records. -/

attribute [local instance] ZInQ.Manuscript.RC.EvenBudget.SourceAtPlaceNC.instField

noncomputable section
namespace ZInQ.Manuscript.RC.EvenMoving

open AddressGenuine AuxInputs BlocksPerU CongruenceSubgroup EvenBudget EvenExpansion
open Matrix.SpecialLinearGroup ModularForm O12 PrintsAnalytic ThetaCoeff UpperHalfPlane Wiring
open ZInQ.Manuscript.RC.Even ZInQ.Manuscript.RC.Odd
open ZInQ.Contrib.CloudB3RC53
open Filter Asymptotics
open scoped MatrixGroups Manifold BigOperators ModularForm Topology
variable {ℓ : ℕ} {W : WData ℓ} {L : CentralNormalizationNC (Ecurve ℓ)}
variable {τ : SqClass (conductor W.S)} {P : EvenSourceNC W L τ}
/-- No moving transformation assumption remains for the actual moving series. -/
theorem evenMovingSieveNC (P : EvenSourceNC W L τ) (hS : SupportSpec W) (U : Finset ℕ)
    (hU : ∀ p ∈ U, (evenTypes W.S hS.1).Good p) :
    EvenMovingSieveLawNC P U := by
  apply moving_of_stepNC P hS U hU
  intro M p hp hodd h4 _ χ g hg
  exact movingStep hp hodd h4 χ (P.phaseData.η p) hg

/-- The fixed weight-two assembly needs only the separate unary transformation
for its analytic inputs. The conclusion retains the intrinsic block characters. -/
theorem evenWeightTwo_from_unaryNC (hS : SupportSpec W) (i : Fin 2) (U : Finset ℕ)
    (hU : ∀ p ∈ U, (evenTypes W.S hS.1).Good p)
    (hodd : P.phaseData.η (-1 : ZMod P.phaseData.N) * (-1 : ℂ) ^ i.val = -1)
    (hUnary : ∀ j ∈ subscripts U, EvenUnaryStageLawNC P hS i j) :
    ∃ (χB : DirichletCharacter ℂ (movingLevelNC P U))
      (χJ : ∀ j : ↥(subscripts U), DirichletCharacter ℂ (maskedLevelNC P * j.val))
      (fB : WeightTwo (movingLevelNC P U))
      (fJ : ∀ j : ↥(subscripts U), WeightTwo (maskedLevelNC P * j.val))
      (f : WeightTwo (movingLevelNC P U)),
      f = assembleFormNC P U fB fJ ∧
      IsMovingCharacterNC P U χB ∧ (∀ j, IsUnaryCharacterNC P i j.val (χJ j)) ∧
      fB ∈ modFormCharSpace 2 χB.toUnitHom ∧
      (∀ j, fJ j ∈ modFormCharSpace 2 (χJ j).toUnitHom) ∧
      (∀ j, includeUnaryNC P U j (fJ j) ∈ modFormCharSpace 2
        ((χJ j).toUnitHom.comp (ZMod.unitsMap (unaryLevel_dvdNC P U j)))) ∧
      (∀ n, (qExpansion 1 fB).coeff n =
        timesTheta (TL (fun p => P.phaseData.η p) U.toList P.sievedCoeff) n) ∧
      (∀ j n, (qExpansion 1 (fJ j)).coeff n =
        timesTheta (unaryCoeff (evenTypes W.S hS.1).Good (fun p => P.phaseData.η p) i j.val) n) ∧
      ∀ n, (qExpansion 1 f).coeff n =
        timesTheta (halfDivided (evenTypes W.S hS.1).Good
          (fun p => P.phaseData.η p) P.sievedCoeff P.δ i U.toList) n :=
  evenWeightTwoNC hS i U hU (evenMovingSieveNC P hS U hU) hodd hUnary

end ZInQ.Manuscript.RC.EvenMoving
