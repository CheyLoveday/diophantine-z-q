import ZInQKernel.Contrib.OneProof.Ms2Heegner.BaseZeroFinal
import ZInQKernel.Contrib.OneProof.Ms2Heegner.FibreLocalFacts

/-!
# Base zero after N10 with the two local facts of (4.5) proved

Manuscript `diophantine_zq.tex`, tex 3912–3918: "The equality in global cohomology lifts to the
Selmer cone because the local degree-zero maps are onto and the degree-one maps inject."

The fibre inputs `FibreStageInputs` of one retained stage carry the two local facts `honto`,
`hinj` as fields. Both are PROVED for every staged presentation and every stage
(`FibreStageInputs.honto_proved`, `FibreStageInputs.hinj_proved`). Here they are removed from the
inputs:

* `FibreStageInputsL Pt L Q hs` (data): the fields of `FibreStageInputs` without `honto`, `hinj`;
* `FibreStageInputsL.toFull` (definition): the fibre inputs with the two local facts proved;
* `BaseZeroInputsN10G pkg hF hcomp hM` (data): `BaseZeroInputsN10F` with fibre inputs
  `FibreStageInputsL`;
* **`baseZeroLeafGS_of_N10G`** (PROVED): the leaf `BaseZeroLeafGS pkg` of the final theorem.

Kinds: definitions and PROVED.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms2Heegner

open Matrix Filter NumberField IsDedekindDomain
open ZInQ.Manuscript ZInQ.Manuscript.RC ZInQ.Manuscript.RC.Wiring ZInQ.Manuscript.RC.Uniform
  ZInQ.Manuscript.RC.Rings ZInQ.Manuscript.RC.BaseZeroLimit ZInQ.Manuscript.RC.BaseZeroAssembly
  ZInQ.Manuscript.RC.BaseZeroLeaf ZInQ.Manuscript.RC.CalPoint ZInQ.Contrib.CloudB3RC53.Torsion
  ZInQ.Manuscript.SelmerTwoPower ZInQ.Contrib.CloudB3RC53 ZInQ.Contrib.OneProof.GenuineSelmerB
  ZInQ.Contrib.OneProof.GenuineSelmerW ZInQ.Contrib.OneProof.CommonCoordinateLeaf
  ZInQ.Manuscript.RC.SelmerComplex ZInQ.Manuscript.RC.PrintsArith
  ZInQ.Contrib.CloudB3E2.NormCochain ZInQ.Contrib.OneProof.MsHeegnerStages
open ZInQ.Manuscript.RC.Limits (ulimVec ulimMat MilneADT_I_2_8)
open ZInQ.Manuscript.RC.Local (IwasawaGenerators GenuineCochainsInjective)
open ZInQ.Manuscript.RC.CoefModules (FullTorsion)
open Classical
open scoped PowerSeries.WithPiTopology

section Fibre

open ZInQ.Contrib.CloudB3RC53.CommonCoordinate ZInQ.Contrib.CloudB3RC53.PairedFunctional

variable {ℓ : ℕ} [(Ecurve ℓ).IsElliptic] {C : TateCoef (Ecurve ℓ)} {D : RCData ℓ}
  {Fam : Family} {x : Addr Fam.b} {Ψ : FamilyMovingCharacter C.K ℓ Fam.Q}
  {P : StagedPresentation C D Fam x Ψ} [∀ s, DecidableEq (Places C.K (P.S₀ s))]
  {h28 : MilneADT_I_2_8} {hI : IwasawaGenerators} {hInj : GenuineCochainsInjective}
  {G : Set ℕ} {HC : ∀ s, s ∈ G → StageClassesAtS P s}

/-- **The fibre inputs of one retained stage of (4.5) without the two local facts** (tex
3912–3919): the fields of `FibreStageInputs` other than `honto`, `hinj`. Kind: definition
(data). -/
structure FibreStageInputsL {Gp : Type} [AddCommGroup Gp] (Pt : Gp) (L : ℤ)
    (Q : StageChainsS P h28 hI hInj G HC) {s : ℕ} (hs : s ∈ G) : Type 1 where
  /-- the split-norm stage at the moving prime of the stage -/
  S : SplitNormStage Pt
  /-- global cohomology in degree one -/
  H1 : Type
  [aH1 : AddCommGroup H1]
  /-- the class map -/
  cls : (stageFibreData P s).G.X 1 →+ H1
  /-- a cocycle with zero class is a coboundary -/
  hexact : ∀ c : (stageFibreData P s).G.X 1, (stageFibreData P s).G.d 1 2 rfl c = 0 →
    cls c = 0 → ∃ g : (stageFibreData P s).G.X 0, (stageFibreData P s).G.d 0 1 rfl g = c
  /-- the global Kummer map -/
  δ : Gp →+ H1
  zG : (stageFibreData P s).G.X 1
  jG : (stageFibreData P s).G.X 1
  zU : (stageFibreData P s).U.X 1
  jU : (stageFibreData P s).U.X 1
  zL : (stageFibreData P s).L.X 0
  jL : (stageFibreData P s).L.X 0
  hzG : (stageFibreData P s).G.d 1 2 rfl zG = 0
  hjG : (stageFibreData P s).G.d 1 2 rfl jG = 0
  hzU : (stageFibreData P s).U.d 1 2 rfl zU = 0
  hjU : (stageFibreData P s).U.d 1 2 rfl jU = 0
  hz : (stageFibreData P s).res.f 1 1 rfl zG - (stageFibreData P s).ι.f 1 1 rfl zU =
    (stageFibreData P s).L.d 0 1 rfl zL
  hj : (stageFibreData P s).res.f 1 1 rfl jG - (stageFibreData P s).ι.f 1 1 rfl jU =
    (stageFibreData P s).L.d 0 1 rfl jL
  /-- the class of `z_s(0)` is the Kummer class of the `L`-multiplied weighted point -/
  hzcls : cls zG = δ (L • S.W)
  /-- the class of `j_s(b₁)` is the Kummer class of the specified point -/
  hjcls : cls jG = δ Pt
  /-- the class cycle is the fibre image of the package's retained primitive class -/
  hzpin : (letI := (fib0 s).toAlgebra
    selBcEquiv (Rz s) (stageSelData P s) 1 (CMState.fibre0 (Q.gs s hs).st0).z) =
      ((zG, zU, zL) : selT (stageFibreData P s) 1)
  /-- lifted model coordinates of the Kummer cycle -/
  jay : Fin (Fintype.card (cD1 Q.m0 Q.m1 0)) → ℤ_[2]
  /-- they are the model coordinates of the Kummer cycle -/
  hjay : ∀ k, (CMState.fibre0 (Q.gs s hs).st0).R.p.f 1 1 rfl
    ((letI := (fib0 s).toAlgebra
      (selBcEquiv (Rz s) (stageSelData P s) 1).symm) ((jG, jU, jL) : selT (stageFibreData P s) 1))
      ((Fintype.equivFin (cD1 Q.m0 Q.m1 0)).symm k) =
    Ideal.Quotient.mk (twoAdicStage s) (jay k)

attribute [instance] FibreStageInputsL.aH1

/-- **The fibre inputs with the two local facts PROVED** (definition). -/
def FibreStageInputsL.toFull {Gp : Type} [AddCommGroup Gp] {Pt : Gp} {L : ℤ}
    {Q : StageChainsS P h28 hI hInj G HC} {s : ℕ} {hs : s ∈ G} (I : FibreStageInputsL Pt L Q hs) :
    FibreStageInputs Pt L Q hs where
  S := I.S
  honto := FibreStageInputs.honto_proved Q hs
  hinj := FibreStageInputs.hinj_proved Q hs
  H1 := I.H1
  cls := I.cls
  hexact := I.hexact
  δ := I.δ
  zG := I.zG
  jG := I.jG
  zU := I.zU
  jU := I.jU
  zL := I.zL
  jL := I.jL
  hzG := I.hzG
  hjG := I.hjG
  hzU := I.hzU
  hjU := I.hjU
  hz := I.hz
  hj := I.hj
  hzcls := I.hzcls
  hjcls := I.hjcls
  hzpin := I.hzpin
  jay := I.jay
  hjay := I.hjay

end Fibre

variable {ℓ : ℕ} [(Ecurve ℓ).IsElliptic] {W : WData ℓ}

/-- **The inputs of base zero after N10, with the two local facts proved** (tex 4330–4376,
3912–3918): `BaseZeroInputsN10F` with fibre inputs `FibreStageInputsL`. Kind: definition
(data). -/
structure BaseZeroInputsN10G (pkg : GenuineSelmerPackageK W) {Co Ce : ℤ} {F : Family}
    (hF : W.toRCData.FinalFamilyAt Co Ce F) (hcomp : CompanionFactSeven W.toRCData)
    (hM : InputsOverCompanion pkg hF) : Type 1 where
  cp : CSTParam (Ecurve ℓ)
  emb : Qbar →ₐ[ℚ] ℂ
  κ : Qbar ≃ₐ[ℚ] AlgebraicClosure pkg.C.K
  print : CCLThm2_15AppliedWithUnits (Ecurve ℓ) pkg.C.K (FullAnchor (Ecurve ℓ) pkg.C.K cp emb κ)
  S : Set (HeightOneSpectrum (𝓞 pkg.C.K))
  hFull : ∀ n : ℕ, FullTorsion pkg.C.K S (curveOver ℓ pkg.C.K) (2 ^ n)
  hdiv : GlobalDivisionTowers S (curveOver ℓ pkg.C.K)
  central : CentralKummerDims (centralFibreOf (pkg.toGenuineSelmerPackage.at_ hF 0).Q)
    (kummerK0 ‹_› pkg.C.K S hFull)
  iota : kummerH1Q ‹_› pkg.C.K S hFull →ₗ[ℚ_[2]]
    (cD1 (pkg.toGenuineSelmerPackage.at_ hF 0).Q.pre.m0
      (pkg.toGenuineSelmerPackage.at_ hF 0).Q.pre.m1 0 → ℚ_[2])
  hcyc : ∀ x, (centralFibreOf (pkg.toGenuineSelmerPackage.at_ hF 0).Q).d1 *ᵥ iota x = 0
  hiota : ∀ x, (∃ w, iota x = (centralFibreOf (pkg.toGenuineSelmerPackage.at_ hF 0).Q).d0 *ᵥ w) →
    x = 0
  L : ℤ
  hL : L ≠ 0
  /-- the fibre inputs of (4.5) at the retained stages, without the local facts -/
  fibre : ∀ s (hs : s ∈ (pkg.toGenuineSelmerPackage.at_ hF 0).Gs),
    FibreStageInputsL (anchorBasePoint (printDatum_anchor print (pkg_unitFactor_eq_one pkg hF))) L
      (pkg.toGenuineSelmerPackage.at_ hF 0).Q.pre hs
  hS : ∀ s (hs : s ∈ (pkg.toGenuineSelmerPackage.at_ hF 0).Gs),
    (fibre s hs).S = anchorStage (pkg.fam Co Ce F hF).Ψ print (pkg_unitFactor_eq_one pkg hF)
      (pkg_hr6 hcomp hM) (pkg_hrs hcomp hM) s
  hkappa : ∃ w : Fin (pkg.toGenuineSelmerPackage.at_ hF 0).Q.pre.m0 → ℚ_[2],
    toQ (ulimVec (pkg.fam Co Ce F hF).U
      (PackageStages45.ofStageFibres (pkg.toGenuineSelmerPackage.at_ hF 0).Q.pre
        (pkg.fam Co Ce F hF).U (pkg.toGenuineSelmerPackage.at_ hF 0).Q.hG L hL
        (anchorStage (pkg.fam Co Ce F hF).Ψ print (pkg_unitFactor_eq_one pkg hF)
          (pkg_hr6 hcomp hM) (pkg_hrs hcomp hM)) (fun s hs => (fibre s hs).toFull) hS).jay) =
      iota (ratKummer ‹_› pkg.C.K S hFull hdiv
        (anchorBasePoint (printDatum_anchor print (pkg_unitFactor_eq_one pkg hF)))) +
        (centralFibreOf (pkg.toGenuineSelmerPackage.at_ hF 0).Q).d0 *ᵥ w

/-- The inputs with the local facts proved (definition). -/
def BaseZeroInputsN10G.toF {pkg : GenuineSelmerPackageK W} {Co Ce : ℤ} {F : Family}
    {hF : W.toRCData.FinalFamilyAt Co Ce F} {hcomp : CompanionFactSeven W.toRCData}
    {hM : InputsOverCompanion pkg hF} (M : BaseZeroInputsN10G pkg hF hcomp hM) :
    BaseZeroInputsN10F pkg hF hcomp hM where
  cp := M.cp
  emb := M.emb
  κ := M.κ
  print := M.print
  S := M.S
  hFull := M.hFull
  hdiv := M.hdiv
  central := M.central
  iota := M.iota
  hcyc := M.hcyc
  hiota := M.hiota
  L := M.L
  hL := M.hL
  fibre s hs := (M.fibre s hs).toFull
  hS := M.hS
  hkappa := M.hkappa

/-- **The base-zero leaf of the final theorem, with the local facts of (4.5) proved** (PROVED). -/
theorem baseZeroLeafGS_of_N10G {pkg : GenuineSelmerPackageK W}
    (hcomp : CompanionFactSeven W.toRCData)
    (hM : ∀ Co Ce : ℤ, ∀ F : Family, ∀ hF : W.toRCData.FinalFamilyAt Co Ce F,
      InputsOverCompanion pkg hF)
    (h : SelmerCorankOneOverK ℓ W.toRCData.kfin → AnalyticRank (Etw ℓ W.toRCData.kfin) 0 →
      ∀ Co Ce : ℤ, ∀ F : Family, ∀ hF : W.toRCData.FinalFamilyAt Co Ce F,
        Nonempty (BaseZeroInputsN10G pkg hF hcomp (hM Co Ce F hF))) :
    BaseZeroLeafGS pkg :=
  baseZeroLeafGS_of_N10F hcomp hM fun hSel hk Co Ce F hF =>
    (h hSel hk Co Ce F hF).map BaseZeroInputsN10G.toF

end ZInQ.Contrib.OneProof.Ms2Heegner
