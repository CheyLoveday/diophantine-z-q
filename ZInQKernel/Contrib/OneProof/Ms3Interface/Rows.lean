import ZInQKernel.Contrib.OneProof.Ms2Final.OddRows

/-!
# The theta-side leaves with the tame exclusion, the scale and the selection supplied

Manuscript `diophantine_zq.tex`, Proposition F.2–F.3 (pp. 112–124).

`Ms2OddRowLeaves` asks, at a stage setup `Θ`, for the rational scale `hr` and the row-total
selection `sel` of `Θ.I`, the tame exclusion `R.tame` of the pinned model and Elkik's theorem
`R.elkik` at the level. When the setup is pinned (`Ms3Interface.SetupPins3`) the first three are
PROVED (`hr3`, `sel3`, `tame3`), and Elkik's theorem is a field of the genus leaves. Here the
remaining fields are stated at given proofs of those four statements.

* `Ms3ThetaRowLeaves`: the fields of `Ms2ThetaRowLeavesG` other than `tame` and `elkik`, at a given
  tame exclusion;
* `Ms3OddRowLeaves`: the fields of `Ms2OddRowLeaves` other than `hr`, `sel` and the two above;
* `Ms3OddRowLeaves.toMs2` (definition): back to `Ms2OddRowLeaves`.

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
open ZInQ.Contrib.OneProof.Ms2Final

namespace ZInQ.Contrib.OneProof.Ms3Interface

/-- **The theta-side leaves at a given tame exclusion**: the fields of `Ms2ThetaRowLeavesG` other
than `tame` (given) and `elkik` (a field of the genus leaves). Kind: definition (data). -/
structure Ms3ThetaRowLeaves (P : Prints) (hM : PrintsAnalytic.ModularNewform) {ℓ : ℕ}
    (hadm : Adm ℓ) {W : WData ℓ} (I : GenusOddInstance W) {L : ℕ} (s : StageKummer.Setup I L)
    [NeZero (CST.newformLevel (Ecurve ℓ))] [NeZero (StageKummer.level ℓ)]
    [((EcurveZ ℓ)⁄ℚ).IsElliptic]
    (hr : ∃ c : ℚ, (c : ℂ) = I.κ) (sel : ∀ D, W.prepared D → (I.selG D).isSome)
    (tame : TameExclusion s) : Type 1 where
  /-- the printed leaves at each stage -/
  stage : ∀ i, StageLeavesAt s tame i
  /-- detection by complex points on the generic chart of each packet -/
  detect : ∀ i q (hq : q.Prime) (hg : ¬ q ∣ StageKummer.level ℓ * (s.q.stage i).p) x
    (hx : x ∈ (modelFibre (stage i).hecke).ss),
    ComplexPointsDetect ((generic _ ℚ).obj ((stage i).hecke.packet q hq hg x hx).B)
      (rows s hr tame stage i).genericE
  /-- the multiplier kills the cusp translation at every row -/
  kills : ∀ i, (rows s hr tame stage i).KillsTranslation L
  /-- the selected-row inputs, with the diagram core, at every admissible row -/
  refs : ∀ i D (hD : W.admissible i D),
    RowReferenceCore I s (consumerNewform I hM) hr (scaleπ I hr) (scaleQ I hr) (scale_an I hr)
      (levelPos (ℓ := ℓ)) (hcopAt s P hM hadm.1) (discAt s) (hmAt I)
      (fun i => (stage i).jetchevKane) (fun i => (stage i).operatorComparison)
      (rows s hr tame stage)
      (relations s hr tame stage (w5g_goodOff hM hadm) detect) sel i D hD

/-- **`Ms2ThetaRowLeavesG` from the leaves at the tame exclusion and Elkik's theorem**
(definition). -/
def Ms3ThetaRowLeaves.toG {P : Prints} {hM : PrintsAnalytic.ModularNewform} {ℓ : ℕ}
    {hadm : Adm ℓ} {W : WData ℓ} {I : GenusOddInstance W} {L : ℕ} {s : StageKummer.Setup I L}
    [NeZero (CST.newformLevel (Ecurve ℓ))] [NeZero (StageKummer.level ℓ)]
    [((EcurveZ ℓ)⁄ℚ).IsElliptic] {hr : ∃ c : ℚ, (c : ℂ) = I.κ}
    {sel : ∀ D, W.prepared D → (I.selG D).isSome} {tame : TameExclusion s}
    (R : Ms3ThetaRowLeaves P hM hadm I s hr sel tame)
    (elkik : ElkikPrint.ManinDrinfeldTorsion (StageKummer.level ℓ)
      (J0Cusps.algebraicCuspClass (StageKummer.level ℓ))) :
    Ms2ThetaRowLeavesG P hM hadm I s hr sel where
  tame := tame
  stage := R.stage
  detect := R.detect
  elkik := elkik
  kills := R.kills
  refs := R.refs

open ZInQ.Contrib.OneProof.MsFinalGlue (ThetaSetup)

variable (P : Prints) (hM : PrintsAnalytic.ModularNewform) {ℓ : ℕ} (hadm : Adm ℓ) {W : WData ℓ}

/-- **The odd-side leaves with the scale, the selection, the tame exclusion and Elkik's theorem
supplied**: the fields of `Ms2OddRowLeaves` other than those four. Kind: definition (data). -/
structure Ms3OddRowLeaves (Θ : ThetaSetup W) (hr : ∃ c : ℚ, (c : ℂ) = Θ.I.κ)
    (sel : ∀ D, W.prepared D → (Θ.I.selG D).isSome)
    (tame : @TameExclusion ℓ W Θ.I Θ.L Θ.s (neZero_level P hadm.1)) : Type 1 where
  /-- the theta-side leaves with constructed rows and Hecke packets -/
  R : @Ms3ThetaRowLeaves P hM ℓ hadm W Θ.I Θ.L Θ.s (neZero_newformLevel P hadm.1)
    (neZero_level P hadm.1) (isElliptic_EcurveZ hadm.1) hr sel tame
  /-- the multiplier `Θ.L` kills the native torsion -/
  hL : MultiplierKillsNativeTorsion (Ecurve ℓ) Θ.I.f Θ.I.Lat Θ.I.κ W.hstar Θ.L

variable {P hM hadm}

/-- **`Ms2OddRowLeaves` from `Ms3OddRowLeaves`** (definition), Elkik's theorem at the level
supplied. -/
def Ms3OddRowLeaves.toMs2 {Θ : ThetaSetup W} {hr : ∃ c : ℚ, (c : ℂ) = Θ.I.κ}
    {sel : ∀ D, W.prepared D → (Θ.I.selG D).isSome}
    {tame : @TameExclusion ℓ W Θ.I Θ.L Θ.s (neZero_level P hadm.1)}
    (X : Ms3OddRowLeaves P hM hadm Θ hr sel tame)
    (elkik : ∀ (N : ℕ) [NeZero N], ElkikPrint.ManinDrinfeldTorsion N
      (J0Cusps.algebraicCuspClass N)) :
    Ms2OddRowLeaves P hM hadm Θ where
  hr := hr
  sel := sel
  R := @Ms3ThetaRowLeaves.toG P hM ℓ hadm W Θ.I Θ.L Θ.s (neZero_newformLevel P hadm.1)
    (neZero_level P hadm.1) (isElliptic_EcurveZ hadm.1) hr sel tame X.R
    (@elkik (StageKummer.level ℓ) (neZero_level P hadm.1))
  hL := X.hL

end ZInQ.Contrib.OneProof.Ms3Interface
