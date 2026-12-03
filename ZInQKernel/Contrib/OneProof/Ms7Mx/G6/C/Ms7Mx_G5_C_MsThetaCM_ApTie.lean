import ZInQKernel.Contrib.OneProof.Ms7Mx.G5.C.MsThetaCM_ApTie
import ZInQKernel.Contrib.OneProof.Ms7Mx.G6.C.Ms7Mx_G5_C_ThetaSide_Arithmetic

/-! Edition C copy of `ZInQKernel.Contrib.OneProof.Ms7Mx.G5.C.MsThetaCM_ApTie` (generated): its declarations over the central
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
open AlgebraicGeometry CategoryTheory WeierstrassCurve
open scoped NumberField WeierstrassCurve Classical
  MonoidalCategory CategoryTheory.Obj CategoryTheory.MonObj
open ZInQ.Contrib.CloudB3RC53 ZInQ.Contrib.CloudB3RC53.CST ZInQ.Contrib.CloudB3RC53.GenusOdd
open ZInQ.Manuscript ZInQ.Manuscript.RC ZInQ.Manuscript.RC.Wiring ZInQ.Manuscript.RC.Stages
  ZInQ.Manuscript.RC.Visibility ZInQ.Manuscript.RC.PrintsArith ZInQ.Manuscript.SelmerTwoPower
namespace ZInQ.Manuscript.RC.MsThetaCM

open PMWire PreparedParam O7Actual O7Assemble O7Orbits O7Residual PMGeometry ThetaClose
  AtkinPin ThetaBound
open ZInQ.Manuscript.RC.GoodReduction (generic)
open FreeAbelianGroup (of lift)
/-- **The theta-side leaves with the Hecke eigenvalue of `E_ℓ`**: as `ThetaLeavesNBNC`, but with no
eigenvalue field; the Hecke packets of the rows are stated at `a_q(E_ℓ)`, the eigenvalue of the
manuscript's display (Proposition F.2, p. 112). -/
structure ThetaLeavesENBNC (P : ZInQ.Contrib.OneProof.Ms7Mx.BCNB.PrintsNB) (hM : ZInQ.Contrib.OneProof.Ms7Mx.BCNB.ModularNewformOdd) {ℓ : ℕ} (hℓ : ZInQ.Contrib.CloudB3RC53.Adm ℓ)
    {W : WData ℓ} (I : GenusOddInstanceNC W) {L : ℕ} (s : StageKummer.SetupNC I L)
    [NeZero (CST.newformLevel (Ecurve ℓ))] [NeZero (StageKummer.level ℓ)]
    [((EcurveZ ℓ)⁄ℚ).IsElliptic]
    (hr : ∃ c : ℚ, (c : ℂ) = I.κ) (sel : ∀ D, W.prepared D → (I.selG D).isSome) : Type 1 where
  /-- The coarse special fibres. -/
  X : ℕ → PMAdelic.CoarseFibre
  /-- Jetchev–Kane at every stage prime. -/
  J : ∀ i, PMAdelic.JetchevKane (s.q.stage i).p (StageKummer.stage_mod_fourNC s i)
    (StageKummer.level ℓ) (levelPos (ℓ := ℓ)) (hcopAtNBNC s P hM hℓ i) (X i)
  /-- The operator comparison over `J` at every stage prime (Hecke, Atkin–Lehner, Frobenius). -/
  O : ∀ i, PMAdelic.OperatorComparison (s.q.stage i).p (StageKummer.stage_mod_fourNC s i)
    (StageKummer.level ℓ) (levelPos (ℓ := ℓ)) (hcopAtNBNC s P hM hℓ i) (X i) (J i)
  /-- The base rings of the integral rows. -/
  R : ℕ → Type
  [ring : ∀ i, CommRing (R i)]
  [alg : ∀ i, Algebra (R i) ℚ]
  /-- The good integral rows over the rational parametrization at the scale of `I`. -/
  G : ∀ i, GoodRow (R i) (s.q.stage i).p (StageKummer.level ℓ)
    (ResidueAt (StageKummer.placeNC s i)) (ReducedEquation (EcurveZ ℓ) (s.q.stage i).p)
    (X i) (fixedMap (C := EcurveZ ℓ) (scaleπNC I hr) (scaleQNC I hr))
  /-- The Hecke packets of the rows, with the eigenvalue `a_q(E_ℓ)`. -/
  relations : ∀ i, (G i).Relations (aqE ℓ)
  /-- Elkik's theorem at the level. -/
  elkik : ElkikPrint.ManinDrinfeldTorsion (StageKummer.level ℓ)
    (J0Cusps.algebraicCuspClass (StageKummer.level ℓ))
  /-- The multiplier kills the cusp translation at every row. -/
  kills : ∀ i, (G i).KillsTranslation L
  /-- The selected-row inputs at every admissible row. -/
  refs : ∀ i D (hD : W.admissible i D),
    RowReferenceNC I s (consumerNewformNBNC I hM) hr (scaleπNC I hr) (scaleQNC I hr) (scale_anNC I hr)
      (levelPos (ℓ := ℓ)) (hcopAtNBNC s P hM hℓ) (discAtNC s) (hmAtNC I) J O G relations sel i D hD

attribute [local instance] ThetaLeavesENBNC.ring ThetaLeavesENBNC.alg
namespace ThetaLeavesENBNC

variable {P : ZInQ.Contrib.OneProof.Ms7Mx.BCNB.PrintsNB} {hM : ZInQ.Contrib.OneProof.Ms7Mx.BCNB.ModularNewformOdd} {ℓ : ℕ} {hℓ : ZInQ.Contrib.CloudB3RC53.Adm ℓ}
  {W : WData ℓ} {I : GenusOddInstanceNC W} {L : ℕ} {s : StageKummer.SetupNC I L}
  [NeZero (CST.newformLevel (Ecurve ℓ))] [NeZero (StageKummer.level ℓ)]
  [((EcurveZ ℓ)⁄ℚ).IsElliptic]
  {hr : ∃ c : ℚ, (c : ℂ) = I.κ} {sel : ∀ D, W.prepared D → (I.selG D).isSome}
  (Λ : ThetaLeavesENBNC P hM hℓ I s hr sel)
/-- The refined leaves give the theta-side leaves with `ap := a_q(E_ℓ)` (definition). -/
def toThetaLeaves : ThetaLeavesNBNC P hM hℓ I s hr sel where
  ap := aqE ℓ
  X := Λ.X
  J := Λ.J
  O := Λ.O
  R := Λ.R
  G := Λ.G
  relations := Λ.relations
  elkik := Λ.elkik
  kills := Λ.kills
  refs := Λ.refs

end ThetaLeavesENBNC

end ZInQ.Manuscript.RC.MsThetaCM
