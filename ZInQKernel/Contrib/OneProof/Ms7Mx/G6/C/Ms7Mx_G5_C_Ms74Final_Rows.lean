import ZInQKernel.Contrib.OneProof.Ms7Mx.G5.C.Ms74Final_Rows
import ZInQKernel.Contrib.OneProof.Ms7Mx.G6.C.Ms74Final_Rows
import ZInQKernel.Contrib.OneProof.Ms7Mx.G6.C.Ms7Mx_G5_C_Ms74Final_Inputs

/-! Edition C copy of `ZInQKernel.Contrib.OneProof.Ms7Mx.G5.C.Ms74Final_Rows` (generated): its declarations over the central
normalization, over the restated one (suffix `NC`), with the edition's patch records. -/

attribute [local instance] ZInQ.Manuscript.RC.O7Assemble.stageEllipticNC
attribute [local instance] ZInQ.Manuscript.RC.O7Assemble.stagePrimeNC

attribute [local instance] ZInQ.Manuscript.RC.EvenAuxFaithful.ScopedSourceNC.nf
attribute [local instance] ZInQ.Manuscript.RC.EvenBudget.SourceAtPlaceNC.instField
attribute [local instance] ZInQ.Manuscript.RC.EvenDensity.MsEvenModel.MsCoordDataNC.algO
attribute [local instance] ZInQ.Manuscript.RC.EvenDensity.MsEvenModel.MsCoordDataNC.czK
attribute [local instance] ZInQ.Manuscript.RC.EvenDensity.MsEvenModel.MsCoordDataNC.instK
attribute [local instance] ZInQ.Manuscript.RC.EvenDensity.MsEvenModel.MsCoordDataNC.instO
attribute [local instance] ZInQ.Manuscript.RC.EvenDensity.MsEvenModel.MsCoordDataNC.smulO
attribute [local instance] ZInQ.Manuscript.RC.EvenDensity.MsEvenModel.MsCoordDataNC.t2K
attribute [local instance] ZInQ.Manuscript.RC.EvenDensity.MsEvenModel.MsCoordDataNC.topK
attribute [local instance] ZInQ.Manuscript.RC.EvenDensity.MsEvenModel.MsCoordDataNC.topO
attribute [local instance] ZInQ.Manuscript.RC.EvenDensity.MsEvenModel.MsCoordDataNC.trK
attribute [local instance] ZInQ.Manuscript.RC.EvenDensity.MsEvenModel.MsCoordDataNC.trO
attribute [local instance] ZInQ.Manuscript.RC.Ms2Constituents.KSplit.HalfIntegralBlocksNC.neN
attribute [local instance] ZInQ.Manuscript.RC.Ms2Constituents.KSplit.HalfIntegralBlocksNC.neN₁
attribute [local instance] ZInQ.Manuscript.RC.ThetaBound.ThetaSideFaithfulNC.alg
attribute [local instance] ZInQ.Manuscript.RC.ThetaBound.ThetaSideFaithfulNC.ring
attribute [local instance] ZInQ.Manuscript.RC.Wiring.OddModelsNC.ringO

noncomputable section
open AlgebraicGeometry CategoryTheory Limits WeierstrassCurve CartesianMonoidalCategory
open WeierstrassCurve.ModelTorsion WeierstrassCurve.ModelLevels
open scoped NumberField WeierstrassCurve Classical
  MonoidalCategory CategoryTheory.Obj CategoryTheory.MonObj
open ZInQ.Contrib.CloudB3RC53 ZInQ.Contrib.CloudB3RC53.CST ZInQ.Contrib.CloudB3RC53.GenusOdd
open ZInQ.Manuscript ZInQ.Manuscript.RC ZInQ.Manuscript.RC.Wiring ZInQ.Manuscript.RC.Stages
  ZInQ.Manuscript.RC.Visibility ZInQ.Manuscript.RC.PrintsArith ZInQ.Manuscript.SelmerTwoPower
open ZInQ.Manuscript.RC.Ms2ThetaRows
open PMWire PMGeometry PreparedParam ThetaBound MsThetaCM O7Actual O7Assemble O7Orbits O7Residual
  ThetaClose AtkinPin PicardFibers Eichler Adelic ThetaJoin
open ZInQ.Manuscript.RC.GoodReduction (generic)
open ZInQ.Contrib.OneProof.Ms2Final
namespace ZInQ.Contrib.OneProof.Ms74Final

/-- **The theta-side leaves at a given tame exclusion, detection at the Hecke pair** (data): the
fields of `Ms3Interface.Ms3ThetaRowLeaves`, with `detect` asked only at the two sides of the Hecke
identity of each packet. -/
structure ThetaRowLeaves74NBNC (P : ZInQ.Contrib.OneProof.Ms7Mx.BCNB.PrintsNB) (hM : ZInQ.Contrib.OneProof.Ms7Mx.BCNB.ModularNewformOdd) {ℓ : ℕ}
    (hadm : Adm ℓ) {W : WData ℓ} (I : GenusOddInstanceNC W) {L : ℕ} (s : StageKummer.SetupNC I L)
    [NeZero (CST.newformLevel (Ecurve ℓ))] [NeZero (StageKummer.level ℓ)]
    [((EcurveZ ℓ)⁄ℚ).IsElliptic]
    (hr : ∃ c : ℚ, (c : ℂ) = I.κ) (sel : ∀ D, W.prepared D → (I.selG D).isSome)
    (tame : TameExclusionNC s) : Type 1 where
  /-- the printed leaves at each stage -/
  stage : ∀ i, StageLeavesAtNC s tame i
  /-- detection by complex points at the Hecke pair of each packet -/
  detect : HeckeRowsDetectNC s hr tame stage
  /-- the multiplier kills the cusp translation at every row -/
  kills : ∀ i, (rowsNC s hr tame stage i).KillsTranslation L
  /-- the selected-row inputs, with the diagram core, at every admissible row -/
  refs : ∀ i D (hD : W.admissible i D),
    RowReferenceCoreNC I s (consumerNewformNBNC I hM) hr (scaleπNC I hr) (scaleQNC I hr) (scale_anNC I hr)
      (levelPos (ℓ := ℓ)) (hcopAtNBNC s P hM hadm) (discAtNC s) (hmAtNC I)
      (fun i => (stage i).jetchevKane) (fun i => (stage i).operatorComparison)
      (rowsNC s hr tame stage)
      (relations74NC s hr tame stage (w5g_goodOffNB hM hadm) detect) sel i D hD

/-- **The leaves `ThetaLeavesECNBNC` from the narrowed rowsNC** (definition; as
`Ms2ThetaRows.ThetaRowLeaves.toThetaLeavesEC`, the relations `relations74NC`). -/
def ThetaRowLeaves74NBNC.toThetaLeavesEC {P : ZInQ.Contrib.OneProof.Ms7Mx.BCNB.PrintsNB} {hM : ZInQ.Contrib.OneProof.Ms7Mx.BCNB.ModularNewformOdd}
    {ℓ : ℕ} {hadm : Adm ℓ} {W : WData ℓ} {I : GenusOddInstanceNC W} {L : ℕ}
    {s : StageKummer.SetupNC I L} [NeZero (CST.newformLevel (Ecurve ℓ))]
    [NeZero (StageKummer.level ℓ)] [((EcurveZ ℓ)⁄ℚ).IsElliptic] {hr : ∃ c : ℚ, (c : ℂ) = I.κ}
    {sel : ∀ D, W.prepared D → (I.selG D).isSome} {tame : TameExclusionNC s}
    (R : ThetaRowLeaves74NBNC P hM hadm I s hr sel tame)
    (elkik : ElkikPrint.ManinDrinfeldTorsion (StageKummer.level ℓ)
      (J0Cusps.algebraicCuspClass (StageKummer.level ℓ))) :
    ThetaLeavesECNBNC P hM hadm I s hr sel where
  X i := modelFibre (R.stage i).hecke
  J i := (R.stage i).jetchevKane
  O i := (R.stage i).operatorComparison
  R i := LocalIntegers (s.q.stage i).p
  G := rowsNC s hr tame R.stage
  relations := relations74NC s hr tame R.stage (w5g_goodOffNB hM hadm) R.detect
  elkik := elkik
  kills := R.kills
  refs := R.refs

open ZInQ.Contrib.OneProof.MsFinalGlue (ThetaSetupNC)
variable (P : ZInQ.Contrib.OneProof.Ms7Mx.BCNB.PrintsNB) (hM : ZInQ.Contrib.OneProof.Ms7Mx.BCNB.ModularNewformOdd) {ℓ : ℕ} (hadm : Adm ℓ) {W : WData ℓ}
/-- **The odd-side leaves with the scale, the selection and the tame exclusion supplied,
detection at the Hecke pair** (data): the fields of `Ms3Interface.Ms3OddRowLeaves`, with the rowsNC
`ThetaRowLeaves74NBNC`. -/
structure OddRowLeaves74NBNC (Θ : ThetaSetupNC W) (hr : ∃ c : ℚ, (c : ℂ) = Θ.I.κ)
    (sel : ∀ D, W.prepared D → (Θ.I.selG D).isSome)
    (tame : @TameExclusionNC ℓ W Θ.I Θ.L Θ.s (neZero_levelNB P hadm)) : Type 1 where
  /-- the theta-side leaves with constructed rowsNC and Hecke packets -/
  R : @ThetaRowLeaves74NBNC P hM ℓ hadm W Θ.I Θ.L Θ.s (neZero_newformLevelNB P hadm)
    (neZero_levelNB P hadm) (isElliptic_EcurveZ hadm.1) hr sel tame
  /-- the multiplier `Θ.L` kills the native torsion -/
  hL : MultiplierKillsNativeTorsion (Ecurve ℓ) Θ.I.f Θ.I.Lat Θ.I.κ W.hstar Θ.L

variable {P hM hadm}
/-- **`Odd2LeavesNBNC` from the narrowed rowsNC** (definition): `ThetaLeavesENBNC` by
`ThetaRowLeaves74NBNC.toThetaLeavesEC` and `ThetaLeavesECNBNC.toThetaLeavesE`, Elkik's theorem at the level
supplied. -/
def OddRowLeaves74NBNC.toOdd2Leaves {Θ : ThetaSetupNC W} {hr : ∃ c : ℚ, (c : ℂ) = Θ.I.κ}
    {sel : ∀ D, W.prepared D → (Θ.I.selG D).isSome}
    {tame : @TameExclusionNC ℓ W Θ.I Θ.L Θ.s (neZero_levelNB P hadm)}
    (X : OddRowLeaves74NBNC P hM hadm Θ hr sel tame)
    (elkik : ∀ (N : ℕ) [NeZero N], ElkikPrint.ManinDrinfeldTorsion N
      (J0Cusps.algebraicCuspClass N)) :
    Odd2LeavesNBNC P hM hadm Θ where
  hr := hr
  sel := sel
  Λ := @MsThetaCM.ThetaLeavesECNBNC.toThetaLeavesE P hM ℓ hadm W Θ.I Θ.L Θ.s
    (neZero_newformLevelNB P hadm) (neZero_levelNB P hadm) (isElliptic_EcurveZ hadm.1) hr sel
    (@ThetaRowLeaves74NBNC.toThetaLeavesEC P hM ℓ hadm W Θ.I Θ.L Θ.s
      (neZero_newformLevelNB P hadm) (neZero_levelNB P hadm) (isElliptic_EcurveZ hadm.1) hr
      sel tame X.R (@elkik (StageKummer.level ℓ) (neZero_levelNB P hadm)))
  hL := X.hL

end ZInQ.Contrib.OneProof.Ms74Final
