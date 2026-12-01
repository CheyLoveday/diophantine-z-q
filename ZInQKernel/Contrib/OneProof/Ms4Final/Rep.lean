import ZInQKernel.Contrib.OneProof.Ms4Final.Heegner.BaseZero
import ZInQKernel.Contrib.OneProof.Ms3StageMaps.Adapters

/-!
# The base-zero inputs: one fixed orientation, and the repaired central fibre from the stage maps

Manuscript `diophantine_zq.tex`, Lemma `ex:arith-base-zero` (tex 4330–4376), Lemma 8.8 (the
stage comparisons and the `λ`-inverse, tex 3895–3986, 5315–5353), tex 2914–2936 (one choice of CM
points with the fixed orientations at `N`).

Three pieces treat the base-zero inputs:

* the coherence lane (`Ms3Coherence`): the oriented anchor, `E2AnchorPin`, the printed orientation
  leaf `GrossHeegnerOrbitOrientation` and the coherence at an oriented stage
  (`e2TraceCoherence_of_oriented`);
* the fixed-orientation construction (`Ms4Final.Heegner`): the orientation class taken by
  `U`-many retained stages, the specified point `majPoint` (the conductor-one trace of the stage
  data at that class), the coherence there (`majStage_coherent`) and the base-zero leaf
  `W6hBaseZeroInputsO.toLeaf` with no stage coherence input and no orientation pin;
* the stage-map lane (`Ms3StageMaps`): `w6hRepPin_of_stage` produces the repaired data `rep`
  and its pin `pin` (PROVED) from `KummerPerfect`, `StageMapsInput` and `StageInverseInput`.

`BaseZeroInputs4` combines them: the fields of `BaseZeroInputsO` with `rep` and `pin` replaced by
the three stage inputs, and `hjay` stated at the produced `rep`.

* `BaseZeroInputs4` (definition, data); **`BaseZeroInputs4.toO`** (definition: the adapter to
  `BaseZeroInputsO`).

Kinds: definitions.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms4Final

open Matrix Filter NumberField IsDedekindDomain
open ZInQ.Manuscript ZInQ.Manuscript.RC ZInQ.Manuscript.RC.Wiring ZInQ.Manuscript.RC.Uniform
  ZInQ.Manuscript.RC.Rings ZInQ.Manuscript.RC.BaseZeroLimit ZInQ.Manuscript.RC.BaseZeroAssembly
  ZInQ.Manuscript.RC.BaseZeroLeaf ZInQ.Manuscript.RC.CalPoint
  ZInQ.Manuscript.SelmerTwoPower ZInQ.Contrib.CloudB3RC53 ZInQ.Contrib.OneProof.GenuineSelmerB
  ZInQ.Contrib.OneProof.GenuineSelmerW ZInQ.Contrib.OneProof.CommonCoordinateLeaf
  ZInQ.Manuscript.RC.SelmerComplex ZInQ.Manuscript.RC.PrintsArith
  ZInQ.Contrib.OneProof.MsHeegnerStages ZInQ.Contrib.CloudB3RC53.Torsion
  ZInQ.Contrib.CloudB3E2.NormCochain ZInQ.Contrib.CloudB3RC53.CommonCoordinate
  ZInQ.Contrib.CloudB3RC53.PairedFunctional
open ZInQ.Manuscript.RC.Limits (ulimVec ulimMat MilneADT_I_2_8)
open ZInQ.Manuscript.RC.CoefModules (FullTorsion)
open ZInQ.Contrib.OneProof.Ms2Heegner
open ZInQ.Contrib.OneProof.Ms2CentralFibre (BaseZeroRepair BaseZeroPin baseZeroRealization)
open ZInQ.Contrib.OneProof.Ms2Final (W6hInputsRep)
open ZInQ.Manuscript.RC.CoefModules
open ZInQ.Manuscript.RC.HeegnerAlgebra (Acoef)
open ZInQ.Contrib.OneProof.Ms3Interface (E2AnchorPin)
open ZInQ.Contrib.OneProof.Ms3StageMaps (KummerPerfect StageMapsInput StageInverseInput
  w6hRepPin_of_stage)
open Classical
open scoped PowerSeries.WithPiTopology

attribute [local instance] ptSAction acoefTop acoefTop_discrete stageIsoA TopRep.distribMulAction
  TopRep.smulCommClass groupRingTop

variable {ℓ : ℕ} [(Ecurve ℓ).IsElliptic] {W : WData ℓ}

/-- **The base-zero inputs at the fixed orientation with the repaired central fibre from the
stage maps** (tex 4330–4376, 3895–3986, 2914–2936, 5315–5353): the fields of `BaseZeroInputsO`
with `rep`, `pin` replaced by `KummerPerfect` (`kp`), `StageMapsInput` (`sm`) and
`StageInverseInput` (`si`), and `hjay` stated at the produced repaired data. Kind: definition
(data). -/
structure BaseZeroInputs4 (pkg : GenuineSelmerPackageK W) {Co Ce : ℤ} {F : Family}
    (hF : W.toRCData.FinalFamilyAt Co Ce F) (hcomp : CompanionFactSeven W.toRCData)
    (hM : InputsOverCompanion pkg hF) : Type 1 where
  /-- the common modular parametrization data of the stage inputs -/
  cp : CSTParam (Ecurve ℓ)
  /-- the common complex embedding of the stage inputs -/
  emb : Qbar →ₐ[ℚ] ℂ
  /-- the common identification of the algebraic closures -/
  κ : Qbar ≃ₐ[ℚ] AlgebraicClosure pkg.C.K
  /-- the stage inputs use `d = r_{t+1}` and `(cp, emb, κ)` (tex 2914–2921) -/
  stagePin : E2AnchorPin pkg hF cp emb κ
  /-- PRINT (UNREAD): Gross, *Heegner points on X₀(N)*, 1984, §1–§3 -/
  gross : GrossHeegnerOrbitOrientation pkg.C.K (Ecurve ℓ) cp emb κ
  /-- the support of the Kummer complex (tex 4005–4018) -/
  S : Set (HeightOneSpectrum (𝓞 pkg.C.K))
  /-- full `2`-power torsion over `K_S` -/
  hFull : ∀ n : ℕ, FullTorsion pkg.C.K S (curveOver ℓ pkg.C.K) (2 ^ n)
  /-- global division towers in `E(K_S)` -/
  hdiv : GlobalDivisionTowers S (curveOver ℓ pkg.C.K)
  /-- S1: the perfectness of `C_K` and its cohomology shape (tex 5261–5262, 5285–5312) -/
  kp : haveI := isElliptic_curveOver ‹(Ecurve ℓ).IsElliptic› pkg.C.K
    KummerPerfect S (curveOver ℓ pkg.C.K) hFull
  /-- S2: the stage comparisons `ιₛ` at the retained stages (tex 3933–3938, 3951–3968,
  5315–5335) -/
  sm : haveI := isElliptic_curveOver ‹(Ecurve ℓ).IsElliptic› pkg.C.K
    StageMapsInput (pkg.toGenuineSelmerPackage.at_ hF 0).Q pkg.C.K S hFull
  /-- S2: the `λₛ`-homotopy inverses of the genuine composites (tex 5315–5353) -/
  si : haveI := isElliptic_curveOver ‹(Ecurve ℓ).IsElliptic› pkg.C.K
    StageInverseInput kp sm
  /-- `dim H⁰(K₀) = 0` -/
  dim0 : Module.finrank ℚ_[2] ((kummerK0 ‹_› pkg.C.K S hFull).homology 0) = 0
  /-- `dim H¹(K₀) = 1` -/
  dim1 : Module.finrank ℚ_[2] ((kummerK0 ‹_› pkg.C.K S hFull).homology 1) = 1
  /-- `dim H²(K₀) = 1` -/
  dim2 : Module.finrank ℚ_[2] ((kummerK0 ‹_› pkg.C.K S hFull).homology 2) = 1
  /-- `dim H³(K₀) = 0` -/
  dim3 : Module.finrank ℚ_[2] ((kummerK0 ‹_› pkg.C.K S hFull).homology 3) = 0
  /-- the limit Kummer coordinates of the stages of the fixed orientation are a central cycle of
  class `e₁(c_K(P))` for the realization of the produced repaired data (tex 3961–3968) -/
  hjay : ∃ hc : toQ (ulimVec (pkg.fam Co Ce F hF).U (majStages hcomp hM stagePin gross).jay) ∈
      LinearMap.ker (centralFibreOf (pkg.toGenuineSelmerPackage.at_ hF 0).Q).d1.mulVecLin,
    (Submodule.Quotient.mk ⟨_, hc⟩ :
        matH1 (centralFibreOf (pkg.toGenuineSelmerPackage.at_ hF 0).Q)) =
      (baseZeroRealization (pkg.toGenuineSelmerPackage.at_ hF 0).Q ‹_› pkg.C.K S hFull
        (w6hRepPin_of_stage pkg hF S hFull kp sm si).1).e1
        (ratKummer ‹_› pkg.C.K S hFull hdiv (majPoint hcomp stagePin))

variable {pkg : GenuineSelmerPackageK W} {Co Ce : ℤ} {F : Family}
  {hF : W.toRCData.FinalFamilyAt Co Ce F} {hcomp : CompanionFactSeven W.toRCData}
  {hM : InputsOverCompanion pkg hF}

/-- **The adapter to `BaseZeroInputsO`** (definition): `rep` and `pin` from
`w6hRepPin_of_stage` (the pin PROVED), the other fields copied. -/
def BaseZeroInputs4.toO (M : BaseZeroInputs4 pkg hF hcomp hM) :
    BaseZeroInputsO pkg hF hcomp hM where
  cp := M.cp
  emb := M.emb
  κ := M.κ
  stagePin := M.stagePin
  gross := M.gross
  S := M.S
  hFull := M.hFull
  hdiv := M.hdiv
  rep := (w6hRepPin_of_stage pkg hF M.S M.hFull M.kp M.sm M.si).1
  pin := (w6hRepPin_of_stage pkg hF M.S M.hFull M.kp M.sm M.si).2
  dim0 := M.dim0
  dim1 := M.dim1
  dim2 := M.dim2
  dim3 := M.dim3
  hjay := M.hjay

end ZInQ.Contrib.OneProof.Ms4Final
