import ZInQKernel.Contrib.OneProof.Ms2Final.Odd
import ZInQKernel.Contrib.OneProof.Ms2Final.W5GoodOff

/-!
# The odd-side leaves with constructed theta rows and Hecke packets

Manuscript `diophantine_zq.tex`, Proposition F.2–F.3 (pp. 112–124).

`Odd2Leaves` (in `Ms2Final.Odd`) asks for the theta-side leaves `ThetaLeavesE` at the stage setup.
The theta-rows lane builds them from `ThetaRowLeaves` (the coarse fibres, the Jetchev–Kane
comparison, the integral rows and their Hecke packets constructed; the Hecke identity of every
packet PROVED) through `ThetaRowLeaves.toThetaLeavesEC` and `ThetaLeavesEC.toThetaLeavesE`.

* `Ms2ThetaRowLeavesG`: the fields of `ThetaRowLeaves` without `goodOff`, which is PROVED from
  modularity (`w5g_goodOff`); `Ms2ThetaRowLeavesG.toThetaRowLeaves` (definition);
* `Ms2OddRowLeaves`: `Odd2Leaves` with `Ms2ThetaRowLeavesG` in place of `ThetaLeavesE`;
* `Ms2OddRowLeaves.toOdd2Leaves` (definition).

Kinds: definitions.
-/

noncomputable section

open AlgebraicGeometry CategoryTheory WeierstrassCurve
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

namespace ZInQ.Contrib.OneProof.Ms2Final

/-- **The theta-side leaves with constructed rows, good reduction off the level PROVED**: the
fields of `ThetaRowLeaves` except `goodOff`, which is `w5g_goodOff` (from the modular newform and
admissibility). Kind: definition (data). -/
structure Ms2ThetaRowLeavesG (P : Prints) (hM : PrintsAnalytic.ModularNewform) {ℓ : ℕ}
    (hadm : Adm ℓ) {W : WData ℓ} (I : GenusOddInstance W) {L : ℕ} (s : StageKummer.Setup I L)
    [NeZero (CST.newformLevel (Ecurve ℓ))] [NeZero (StageKummer.level ℓ)]
    [((EcurveZ ℓ)⁄ℚ).IsElliptic]
    (hr : ∃ c : ℚ, (c : ℂ) = I.κ) (sel : ∀ D, W.prepared D → (I.selG D).isSome) : Type 1 where
  /-- the hypothesis of the pinned model: the stages avoid the primes of `N φ(N)` -/
  tame : TameExclusion s
  /-- the printed leaves at each stage -/
  stage : ∀ i, StageLeavesAt s tame i
  /-- detection by complex points on the generic chart of each packet -/
  detect : ∀ i q (hq : q.Prime) (hg : ¬ q ∣ StageKummer.level ℓ * (s.q.stage i).p) x
    (hx : x ∈ (modelFibre (stage i).hecke).ss),
    ComplexPointsDetect ((generic _ ℚ).obj ((stage i).hecke.packet q hq hg x hx).B)
      (rows s hr tame stage i).genericE
  /-- Elkik's theorem at the level -/
  elkik : ElkikPrint.ManinDrinfeldTorsion (StageKummer.level ℓ)
    (J0Cusps.algebraicCuspClass (StageKummer.level ℓ))
  /-- the multiplier kills the cusp translation at every row -/
  kills : ∀ i, (rows s hr tame stage i).KillsTranslation L
  /-- the selected-row inputs, with the diagram core, at every admissible row -/
  refs : ∀ i D (hD : W.admissible i D),
    RowReferenceCore I s (consumerNewform I hM) hr (scaleπ I hr) (scaleQ I hr) (scale_an I hr)
      (levelPos (ℓ := ℓ)) (hcopAt s P hM hadm.1) (discAt s) (hmAt I)
      (fun i => (stage i).jetchevKane) (fun i => (stage i).operatorComparison)
      (rows s hr tame stage)
      (relations s hr tame stage (w5g_goodOff hM hadm) detect) sel i D hD

/-- **`ThetaRowLeaves` with `goodOff` PROVED** (definition). -/
def Ms2ThetaRowLeavesG.toThetaRowLeaves {P : Prints} {hM : PrintsAnalytic.ModularNewform}
    {ℓ : ℕ} {hadm : Adm ℓ} {W : WData ℓ} {I : GenusOddInstance W} {L : ℕ}
    {s : StageKummer.Setup I L} [NeZero (CST.newformLevel (Ecurve ℓ))]
    [NeZero (StageKummer.level ℓ)] [((EcurveZ ℓ)⁄ℚ).IsElliptic] {hr : ∃ c : ℚ, (c : ℂ) = I.κ}
    {sel : ∀ D, W.prepared D → (I.selG D).isSome}
    (G : Ms2ThetaRowLeavesG P hM hadm I s hr sel) : ThetaRowLeaves P hM hadm.1 I s hr sel where
  tame := G.tame
  stage := G.stage
  goodOff := w5g_goodOff hM hadm
  detect := G.detect
  elkik := G.elkik
  kills := G.kills
  refs := G.refs

open ZInQ.Contrib.OneProof.MsFinalGlue (ThetaSetup)

variable (P : Prints) (hM : PrintsAnalytic.ModularNewform) {ℓ : ℕ} (hadm : Adm ℓ) {W : WData ℓ}

/-- **The odd-side leaves with constructed rows**: the fields of `Odd2Leaves`, with the
theta-side leaves given by `ThetaRowLeaves` at the setup. Kind: definition (data). -/
structure Ms2OddRowLeaves (Θ : ThetaSetup W) : Type 1 where
  /-- the scale of `Θ.I` is rational -/
  hr : ∃ c : ℚ, (c : ℂ) = Θ.I.κ
  /-- the genus selection has a value at every prepared parameter -/
  sel : ∀ D, W.prepared D → (Θ.I.selG D).isSome
  /-- the theta-side leaves with constructed rows and Hecke packets -/
  R : @Ms2ThetaRowLeavesG P hM ℓ hadm W Θ.I Θ.L Θ.s (neZero_newformLevel P hadm.1)
    (neZero_level P hadm.1) (isElliptic_EcurveZ hadm.1) hr sel
  /-- the multiplier `Θ.L` kills the native torsion -/
  hL : MultiplierKillsNativeTorsion (Ecurve ℓ) Θ.I.f Θ.I.Lat Θ.I.κ W.hstar Θ.L

variable {P hM hadm}

/-- **`Odd2Leaves` from the constructed rows** (definition): `ThetaLeavesE` by
`ThetaRowLeaves.toThetaLeavesEC` and `ThetaLeavesEC.toThetaLeavesE`. -/
def Ms2OddRowLeaves.toOdd2Leaves {Θ : ThetaSetup W} (X : Ms2OddRowLeaves P hM hadm Θ) :
    Odd2Leaves P hM hadm.1 Θ where
  hr := X.hr
  sel := X.sel
  Λ := @MsThetaCM.ThetaLeavesEC.toThetaLeavesE P hM ℓ hadm.1 W Θ.I Θ.L Θ.s
    (neZero_newformLevel P hadm.1) (neZero_level P hadm.1) (isElliptic_EcurveZ hadm.1) X.hr X.sel
    (@Ms2ThetaRows.ThetaRowLeaves.toThetaLeavesEC P hM ℓ hadm.1 W Θ.I Θ.L Θ.s
      (neZero_newformLevel P hadm.1) (neZero_level P hadm.1) (isElliptic_EcurveZ hadm.1) X.hr
      X.sel (@Ms2ThetaRowLeavesG.toThetaRowLeaves P hM ℓ hadm W Θ.I Θ.L Θ.s
        (neZero_newformLevel P hadm.1) (neZero_level P hadm.1) (isElliptic_EcurveZ hadm.1) X.hr
        X.sel X.R))
  hL := X.hL

end ZInQ.Contrib.OneProof.Ms2Final
