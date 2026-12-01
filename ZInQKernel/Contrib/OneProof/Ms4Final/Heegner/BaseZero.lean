import ZInQKernel.Contrib.OneProof.Ms4Final.Heegner.Majority
import ZInQKernel.Contrib.OneProof.Ms4Final.Heegner.StagesOn

/-!
# Base zero at the fixed orientation: the base-zero leaf with no stage coherence input

Manuscript `diophantine_zq.tex`, Lemma `ex:arith-base-zero` (tex 4330–4376), (4.5) in the fibre
`t = 0` (tex 3895–3925), tex 2914–2936 (one choice of CM points with the fixed orientations at
`N`) and tex 4401–4406.

`Ms2Final.W6hInputsRep` takes the stage coherence `hcoh` against the anchored stages of a second
datum (`printDatum`, chosen apart from the stage data), which is why the orientation pin was
needed. Here the specified point is the conductor-one trace of the stage data themselves at the
orientation taken by `U`-many stages (`Ms4Final.majPoint`), the fibre stages are built at those
stages, where the coherence is PROVED (`majStage_coherent`), and the leaf `BaseZeroLeafGS pkg`
consumed by the generic post leaves is produced directly, for any package.

* `majJ`, `majFibreSucc`, `majFibre`, `majFibre_S` (definitions, PROVED): the fibre inputs of
  (4.5) at the stages of the fixed orientation (`fibreStageInputsOfE2`, the Kummer cycle of
  `jCycleOf`, `L = 1`);
* `majStages` (definition): the stage data of (4.5) (`stagesOfFibresOn`);
* `BaseZeroInputsO pkg hF hcomp hM` (data): the inputs: the common `(cp, emb, κ)` and the pin
  `E2AnchorPin`, the printed orientation leaf, the Kummer support, the repaired data `rep` with
  its pin, the dimensions, and the class statement `hjay` at `majStages`;
* **`BaseZeroInputsO.toModel`** (definition): `BaseZeroModelGS pkg hF`;
* `W6hBaseZeroInputsO`, **`W6hBaseZeroInputsO.toLeaf`** (PROVED): `BaseZeroLeafGS pkg`.

Kinds: definitions, data and PROVED.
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
open ZInQ.Contrib.OneProof.Ms2CentralFibre (BaseZeroRepair BaseZeroPin baseZeroRealization
  tiedLift tiedLift_cycle tiedLift_inj tiedLift_represent)
open ZInQ.Contrib.OneProof.MsLemma88 (centralKummerDims_of_realization)
open ZInQ.Contrib.OneProof.Ms3Interface (E2AnchorPin)
open ZInQ.Manuscript.RC.CoefModules
open ZInQ.Manuscript.RC.HeegnerAlgebra (Acoef)
open Classical
open scoped PowerSeries.WithPiTopology

attribute [local instance] ptSAction acoefTop acoefTop_discrete stageIsoA TopRep.distribMulAction
  TopRep.smulCommClass groupRingTop

variable {ℓ : ℕ} [(Ecurve ℓ).IsElliptic] {W : WData ℓ}

section Stages

variable {pkg : GenuineSelmerPackageK W} {Co Ce : ℤ} {F : Family}
  {hF : W.toRCData.FinalFamilyAt Co Ce F} {cp : CSTParam (Ecurve ℓ)} {emb : Qbar →ₐ[ℚ] ℂ}
  {κ : Qbar ≃ₐ[ℚ] AlgebraicClosure pkg.C.K}

/-- **The stage inputs at a stage of the fixed orientation** (tex 3912–3916): the coherence
`majStage_coherent` and the Kummer cycle `jCycleOf` of the specified point
(`StageJInputs.ofCycle`). Definition. -/
def majJ (hcomp : CompanionFactSeven W.toRCData) (hM : InputsOverCompanion pkg hF)
    (pin : E2AnchorPin pkg hF cp emb κ)
    (gross : GrossHeegnerOrbitOrientation pkg.C.K (Ecurve ℓ) cp emb κ) (t : ℕ)
    (hs : t + 1 ∈ majSet hcomp pin) :
    StageJInputs (pkg.toGenuineSelmerPackage.at_ hF 0).I
      (pkg.toGenuineSelmerPackage.at_ hF 0).Q.pre (majStage hcomp hM pin (t + 1)) t hs.1 :=
  StageJInputs.ofCycle (pkg.toGenuineSelmerPackage.at_ hF 0).I
    (pkg.toGenuineSelmerPackage.at_ hF 0).Q.pre (majStage hcomp hM pin (t + 1)) t hs.1
    (majStage_coherent hcomp hM pin gross hs)
    (jCycleOf F.h_zero (pkg.toGenuineSelmerPackage.at_ hF 0).I hs.1 (majPoint hcomp pin))

/-- **The fibre inputs of (4.5) at a stage `t + 1` of the fixed orientation** (tex 3912–3919,
2857–2880): `fibreStageInputsOfE2` with `h_0 = 1`, the stage `majStage`, the local facts PROVED
and the stage inputs `majJ`. Definition. -/
def majFibreSucc (hcomp : CompanionFactSeven W.toRCData) (hM : InputsOverCompanion pkg hF)
    (pin : E2AnchorPin pkg hF cp emb κ)
    (gross : GrossHeegnerOrbitOrientation pkg.C.K (Ecurve ℓ) cp emb κ) (t : ℕ)
    (hs : t + 1 ∈ majSet hcomp pin) :
    FibreStageInputs (majPoint hcomp pin) 1 (pkg.toGenuineSelmerPackage.at_ hF 0).Q.pre hs.1 :=
  fibreStageInputsOfE2 F.h_zero (pkg.toGenuineSelmerPackage.at_ hF 0).I
    (pkg.toGenuineSelmerPackage.at_ hF 0).Q.pre hs.1 (majStage hcomp hM pin (t + 1))
    (majJ hcomp hM pin gross t hs).hcoh
    (FibreStageInputs.honto_proved (pkg.toGenuineSelmerPackage.at_ hF 0).Q.pre hs.1)
    (FibreStageInputs.hinj_proved (pkg.toGenuineSelmerPackage.at_ hF 0).Q.pre hs.1)
    (majJ hcomp hM pin gross t hs).jG (majJ hcomp hM pin gross t hs).jU
    (majJ hcomp hM pin gross t hs).jL (majJ hcomp hM pin gross t hs).hjG
    (majJ hcomp hM pin gross t hs).hjU (majJ hcomp hM pin gross t hs).hj
    (majJ hcomp hM pin gross t hs).hjcls (majJ hcomp hM pin gross t hs).jay
    (majJ hcomp hM pin gross t hs).hjay

/-- **The fibre inputs of (4.5) at the stages of the fixed orientation** (definition): at `t + 1`
by `majFibreSucc`; the stage `0` is not retained. -/
def majFibre (hcomp : CompanionFactSeven W.toRCData) (hM : InputsOverCompanion pkg hF)
    (pin : E2AnchorPin pkg hF cp emb κ)
    (gross : GrossHeegnerOrbitOrientation pkg.C.K (Ecurve ℓ) cp emb κ) :
    ∀ s (hs : s ∈ majSet hcomp pin), FibreStageInputs (majPoint hcomp pin) 1
      (pkg.toGenuineSelmerPackage.at_ hF 0).Q.pre (majSet_subset hcomp pin hs)
  | 0, hs => (lt_irrefl 0 ((pkg.toGenuineSelmerPackage.at_ hF 0).Q.pre.hpos 0 hs.1)).elim
  | t + 1, hs => majFibreSucc hcomp hM pin gross t hs

/-- Their split-norm stages are `majStage` (PROVED). -/
theorem majFibre_S (hcomp : CompanionFactSeven W.toRCData) (hM : InputsOverCompanion pkg hF)
    (pin : E2AnchorPin pkg hF cp emb κ)
    (gross : GrossHeegnerOrbitOrientation pkg.C.K (Ecurve ℓ) cp emb κ) :
    ∀ s (hs : s ∈ majSet hcomp pin), (majFibre hcomp hM pin gross s hs).S =
      majStage hcomp hM pin s
  | 0, hs => (lt_irrefl 0 ((pkg.toGenuineSelmerPackage.at_ hF 0).Q.pre.hpos 0 hs.1)).elim
  | _ + 1, _ => rfl

/-- **The stage data of (4.5) at the fixed orientation** (tex 3912–3921, 4401–4406):
`stagesOfFibresOn` at the stages of the fixed orientation, with `L = 1`. Definition. -/
def majStages (hcomp : CompanionFactSeven W.toRCData) (hM : InputsOverCompanion pkg hF)
    (pin : E2AnchorPin pkg hF cp emb κ)
    (gross : GrossHeegnerOrbitOrientation pkg.C.K (Ecurve ℓ) cp emb κ) :
    PackageStages45 (pkg.toGenuineSelmerPackage.at_ hF 0).Q.pre.mats (pkg.fam Co Ce F hF).U
      (majPoint hcomp pin) :=
  stagesOfFibresOn (pkg.toGenuineSelmerPackage.at_ hF 0).Q.pre (pkg.fam Co Ce F hF).U
    (majSet_subset hcomp pin) (majSet_eventually hcomp pin) 1 one_ne_zero
    (majStage hcomp hM pin) (majFibre hcomp hM pin gross) (majFibre_S hcomp hM pin gross)

end Stages

/-- **The base-zero inputs at the fixed orientation** (tex 4330–4376, 3895–3986, 2914–2936,
5315–5335): the fields of `Ms2Final.W6hInputsRep` other than `print` and `hcoh`, with the pin
`stagePin` of the stage inputs to a common `(cp, emb, κ)` and `d = r_{t+1}`, the printed
orientation leaf `gross`, and `hjay` stated at the stages `majStages` and the specified point
`majPoint`. Kind: definition (data). -/
structure BaseZeroInputsO (pkg : GenuineSelmerPackageK W) {Co Ce : ℤ} {F : Family}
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
  /-- PRINT (UNREAD): Gross, *Heegner points on X₀(N)*, 1984, §1–§3 — Heegner points of
  discriminant `D_K` with a fixed orientation at `N` form one `Gal(H_1/K)`-orbit -/
  gross : GrossHeegnerOrbitOrientation pkg.C.K (Ecurve ℓ) cp emb κ
  /-- the support of the Kummer complex (tex 4005–4018) -/
  S : Set (HeightOneSpectrum (𝓞 pkg.C.K))
  /-- full `2`-power torsion over `K_S` -/
  hFull : ∀ n : ℕ, FullTorsion pkg.C.K S (curveOver ℓ pkg.C.K) (2 ^ n)
  /-- global division towers in `E(K_S)` -/
  hdiv : GlobalDivisionTowers S (curveOver ℓ pkg.C.K)
  /-- the repaired data: a finite free model of `C_K` and the retained stagewise comparisons -/
  rep : BaseZeroRepair (pkg.toGenuineSelmerPackage.at_ hF 0).Q ‹_› pkg.C.K S hFull
  /-- the comparisons are the genuine stage composites -/
  pin : BaseZeroPin (pkg.toGenuineSelmerPackage.at_ hF 0).Q ‹_› pkg.C.K S hFull rep
  /-- `dim H⁰(K₀) = 0` -/
  dim0 : Module.finrank ℚ_[2] ((kummerK0 ‹_› pkg.C.K S hFull).homology 0) = 0
  /-- `dim H¹(K₀) = 1` -/
  dim1 : Module.finrank ℚ_[2] ((kummerK0 ‹_› pkg.C.K S hFull).homology 1) = 1
  /-- `dim H²(K₀) = 1` -/
  dim2 : Module.finrank ℚ_[2] ((kummerK0 ‹_› pkg.C.K S hFull).homology 2) = 1
  /-- `dim H³(K₀) = 0` -/
  dim3 : Module.finrank ℚ_[2] ((kummerK0 ‹_› pkg.C.K S hFull).homology 3) = 0
  /-- the limit Kummer coordinates of the stages of the fixed orientation are a central cycle of
  class `e₁(c_K(P))` for the repaired realization (tex 3961–3968) -/
  hjay : ∃ hc : toQ (ulimVec (pkg.fam Co Ce F hF).U (majStages hcomp hM stagePin gross).jay) ∈
      LinearMap.ker (centralFibreOf (pkg.toGenuineSelmerPackage.at_ hF 0).Q).d1.mulVecLin,
    (Submodule.Quotient.mk ⟨_, hc⟩ :
        matH1 (centralFibreOf (pkg.toGenuineSelmerPackage.at_ hF 0).Q)) =
      (baseZeroRealization (pkg.toGenuineSelmerPackage.at_ hF 0).Q ‹_› pkg.C.K S hFull rep).e1
        (ratKummer ‹_› pkg.C.K S hFull hdiv (majPoint hcomp stagePin))

variable {pkg : GenuineSelmerPackageK W} {Co Ce : ℤ} {F : Family}
  {hF : W.toRCData.FinalFamilyAt Co Ce F} {hcomp : CompanionFactSeven W.toRCData}
  {hM : InputsOverCompanion pkg hF}

/-- **The base-zero model from the inputs at the fixed orientation** (definition): the specified
point `majPoint`, its conductor-one Heegner data from its anchor (`heegnerDataSqrt_of_staged`, the
splitting of the primes of `2N` from the companion conjuncts), the central comparison and `ι`
from the repaired realization (as `W6hInputsRep.toN10K`), the stages `majStages`, and `hkappa`
from `hjay`. -/
def BaseZeroInputsO.toModel (M : BaseZeroInputsO pkg hF hcomp hM) : BaseZeroModelGS pkg hF where
  P := majPoint hcomp M.stagePin
  heegner := heegnerDataSqrt_of_staged ‹_› (majAnchor hcomp M.stagePin)
    (pkg.toGenuineSelmerPackage.at_ hF 0).P.hr (pkg.toGenuineSelmerPackage.at_ hF 0).P.hgen
    (retainedI pkg hF).hk0 (retainedI pkg hF).hksq (retainedI pkg hF).hk4 (retainedI pkg hF).hk3
    (fun _ hq hqN => pkg_splitsIn_twoN pkg hF hcomp hq (Dvd.dvd.mul_left hqN 2))
    (pkg_splitsIn_twoN pkg hF hcomp Nat.prime_two (dvd_mul_right 2 _))
  S := M.S
  hFull := M.hFull
  hdiv := M.hdiv
  central := centralKummerDims_of_realization M.dim0 M.dim1 M.dim2 M.dim3
    (baseZeroRealization (pkg.toGenuineSelmerPackage.at_ hF 0).Q ‹_› pkg.C.K M.S M.hFull M.rep)
  iota := tiedLift _
    (baseZeroRealization (pkg.toGenuineSelmerPackage.at_ hF 0).Q ‹_› pkg.C.K M.S M.hFull M.rep).e1
  hcyc := tiedLift_cycle _
    (baseZeroRealization (pkg.toGenuineSelmerPackage.at_ hF 0).Q ‹_› pkg.C.K M.S M.hFull M.rep).e1
  hiota := tiedLift_inj _
    (baseZeroRealization (pkg.toGenuineSelmerPackage.at_ hF 0).Q ‹_› pkg.C.K M.S M.hFull M.rep).e1
  stages := majStages hcomp hM M.stagePin M.gross
  hkappa := by
    obtain ⟨hc, hcls⟩ := M.hjay
    exact tiedLift_represent _ (baseZeroRealization (pkg.toGenuineSelmerPackage.at_ hF 0).Q ‹_›
      pkg.C.K M.S M.hFull M.rep).e1 _ _ hc hcls

/-- **The base-zero inputs at the fixed orientation over a pinned package** (tex 4330–4376):
`InputsOverCompanion` at every final family and the inputs `BaseZeroInputsO` at every final
family under the rank hypotheses. Kind: definition (data). -/
structure W6hBaseZeroInputsO (pkg : GenuineSelmerPackageK W)
    (hcomp : CompanionFactSeven W.toRCData) : Type 1 where
  /-- the package's moving character is over the companion (tex 2720, 2920–2921, 3677) -/
  inputsOver : ∀ Co Ce : ℤ, ∀ F : Family, ∀ hF : W.toRCData.FinalFamilyAt Co Ce F,
    InputsOverCompanion pkg hF
  /-- the inputs at the fixed orientation at every final family -/
  rep : SelmerCorankOneOverK ℓ W.toRCData.kfin → AnalyticRank (Etw ℓ W.toRCData.kfin) 0 →
    ∀ Co Ce : ℤ, ∀ F : Family, ∀ hF : W.toRCData.FinalFamilyAt Co Ce F,
      Nonempty (BaseZeroInputsO pkg hF hcomp (inputsOver Co Ce F hF))

/-- **The base-zero leaf at the fixed orientation** (PROVED): `BaseZeroLeafGS pkg`, the leaf
`base_zero` of the generic post leaves, with no stage coherence input and no orientation pin. -/
theorem W6hBaseZeroInputsO.toLeaf {pkg : GenuineSelmerPackageK W}
    {hcomp : CompanionFactSeven W.toRCData} (B : W6hBaseZeroInputsO pkg hcomp) :
    BaseZeroLeafGS pkg := fun hSel hk Co Ce F hF =>
  (B.rep hSel hk Co Ce F hF).map BaseZeroInputsO.toModel

end ZInQ.Contrib.OneProof.Ms4Final
