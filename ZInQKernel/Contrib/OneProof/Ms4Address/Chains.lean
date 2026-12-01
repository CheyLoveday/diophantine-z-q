import ZInQKernel.Contrib.OneProof.Ms2Final.Final

/-!
# The stage chains of a staged presentation from the step data of the text

Manuscript `diophantine_zq.tex`, Lemma `ex:arith-common-coordinate` (tex 4142–4194, in particular
4153 and 4157–4172: the classes `z`, the closed functionals `λ`, the retained switch data and the
point factor `e_q`) and Lemma `ex:limits-inner-limit` (tex 4385–4451).

`StageChainsS` asks at every retained stage for genuine chain data `gs` together with the leaf's
Frobenius data `hfrob`. On the staged presentation both are produced here: `gs` is `stagedSteps`
(the Frobenius discharge of the presentation) and `hfrob` is `stagedSteps_stageFrobAt`. What
remains is exactly the step data of the text at each retained stage:

* `StageChainInputs` (data): the model ranks `m₀, m₁, m₂` (fixed along the retained stages;
  tex 4401–4406), the model of `C_∅` with its class (`st0`), the relaxed classes and closed
  functionals (`zR`, `lamR`), lane RC30's retention at each switch (`R`), and the text's pins: the
  classes are the classes of the provider (`hz0`, `hzR`), the retention's factor is the point
  factor `e_q` (`he`), and the functionals are the retention's paired functionals (`hR`, `hP`;
  tex 4171–4172: `λ_R ∘ i = e_q λ_P`);
* **`StageChainInputs.toChains`** (definition): the stage chains `StageChainsS`, with `gs` from
  `stagedSteps` and `hfrob` PROVED (`stagedSteps_stageFrobAt`).

The tree has no producer of the step data (no constructor of `StepRetention` other than its
own `mk`); `StageChainInputs` isolates it. Kinds: definitions, PROVED.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms4Address

open NumberField IsDedekindDomain
open Matrix Filter ZInQ.Manuscript ZInQ.Manuscript.RC ZInQ.Manuscript.RC.Central
  ZInQ.Manuscript.RC.Uniform ZInQ.Contrib.CloudB3RC53 ZInQ.Contrib.CloudB3RC53.CommonCoordinate
open ZInQ.Manuscript.RC.Wiring
open ZInQ.Manuscript.RC.Limits (stageIdeal SplitInclusion MilneADT_I_2_8)
open ZInQ.Contrib.CloudB3RC53.PairedFunctional
open ZInQ.Manuscript.RC.SelmerComplex ZInQ.Contrib.CloudB3RC53.UnramifiedComplex
  ZInQ.Contrib.CloudB3RC53.RankCounts
open ZInQ.Manuscript.RC.CoefModules ZInQ.Manuscript.RC.LambdaCoef
open ZInQ.Manuscript.RC.HeegnerAlgebra (Acoef)
open ZInQ.Manuscript.RC.Local (IwasawaGenerators GenuineCochainsInjective)
open scoped PowerSeries.WithPiTopology

attribute [local instance] TopRep.distribMulAction TopRep.smulCommClass

variable {ℓ : ℕ} [(Ecurve ℓ).IsElliptic] {C : TateCoef (Ecurve ℓ)} {D : RCData ℓ}
  {Fam : Family} {x : Addr Fam.b} {Ψ : FamilyMovingCharacter C.K ℓ Fam.Q}
  (P : StagedPresentation C D Fam x Ψ) [∀ s, DecidableEq (Places C.K (P.S₀ s))]

/-- **The step data of the text at the retained stages** (tex 4153, 4157–4172, 4401–4406), with
the pins of `StageChainsS`, stated over the chains of `stagedSteps`. Definition (data). -/
structure StageChainInputs (h28 : MilneADT_I_2_8) (hI : IwasawaGenerators)
    (hInj : GenuineCochainsInjective) (G : Set ℕ) (HC : ∀ s, s ∈ G → StageClassesAtS P s) :
    Type 1 where
  /-- the retained stages are positive -/
  hpos : ∀ s ∈ G, 0 < s
  /-- the rank of the model of `C_∅` in degree `0` (tex 4401–4406) -/
  m0 : ℕ
  /-- the rank of the model of `C_∅` in degree `1` besides the class -/
  m1 : ℕ
  /-- the rank of the model of `C_∅` in degree `3` -/
  m2 : ℕ
  /-- the model of `C_∅` with its class and functional (tex 4153, 4391–4399) -/
  st0 : ∀ s (_ : s ∈ G), CMState m0 m1 m2 (stagedCx P s ∅) 0
  /-- the relaxed classes (tex 4169–4171) -/
  zR : ∀ s (_ : s ∈ G) i, (stagedCx P s (insert (P.pidx i) (chainT P.pidx i))).X 1
  /-- they are cocycles -/
  hzR : ∀ s (h : s ∈ G) i,
    (stagedCx P s (insert (P.pidx i) (chainT P.pidx i))).d 1 2 rfl (zR s h i) = 0
  /-- the relaxed closed functionals (tex 4171–4172) -/
  lamR : ∀ s (_ : s ∈ G) i,
    (stagedCx P s (insert (P.pidx i) (chainT P.pidx i))).X 2 →ₗ[StageRing s] StageRing s
  /-- they are closed -/
  hlamR : ∀ s (h : s ∈ G) i,
    lamR s h i ∘ₗ (stagedCx P s (insert (P.pidx i) (chainT P.pidx i))).d 1 2 rfl = 0
  /-- the class of `C_∅` is the provider's first class (tex 4153) -/
  hz0 : ∀ s (h : s ∈ G), (st0 s h).z = presClass C.K (P.S₀ s) (P.S s) (famM P s)
    (famConds P s) (P.place s) (famX P s) (famEU P s) s ∅ ((HC s h).gx 0) ((HC s h).ux 0)
  /-- the relaxed classes are the provider's classes (tex 4169–4171) -/
  hzR' : ∀ s (h : s ∈ G) i, zR s h i = presClass C.K (P.S₀ s) (P.S s) (famM P s)
    (famConds P s) (P.place s) (famX P s) (famEU P s) s (chainT P.pidx (i + 1))
      ((HC s h).gx (i + 1)) ((HC s h).ux (i + 1))
  /-- lane RC30's retention at the switches (tex 4160–4172) -/
  R : ∀ s (_ : s ∈ G) i (hi : i < P.ps.length), StepRetention C.K (P.S₀ s) (P.S s) (famM P s)
    (famConds P s) (P.place s) (famX P s) (famEU P s) s (chainT P.pidx i) (P.pidx i)
      (P.hnew i hi)
  /-- the retention's factor is the point factor `e_q` (tex 4158, 4169) -/
  he : ∀ s (h : s ∈ G) i (hi : i < P.ps.length),
    (R s h i hi).e = pointFactor (leafTrS P s i)
      ((stagedSteps P (hpos s h) m0 m1 m2 (st0 s h) (zR s h) (hzR s h) (lamR s h)
        (hlamR s h)).z i)
      ((stagedSteps P (hpos s h) m0 m1 m2 (st0 s h) (zR s h) (hzR s h) (lamR s h)
        (hlamR s h)).zi i)
  /-- the relaxed functionals are the retention's paired functionals (tex 4171–4172) -/
  hR : ∀ s (h : s ∈ G) i (hi : i < P.ps.length), lamR s h i =
    pairedFun (R s h i hi).I.toPlaceRetentionG.toRetainedPairing.QR
      ((R s h i hi).tr : (coneCx (R s h i hi).I.toPlaceRetentionG.toRetainedPairing.QR.resE).X 3
        →ₗ[StageRing s] StageRing s) (R s h i hi).zS
  /-- the primitive functional of each step is the retention's (tex 4171–4172) -/
  hP : ∀ s (h : s ∈ G) i (hi : i < P.ps.length),
    (cmState ((stagedSteps P (hpos s h) m0 m1 m2 (st0 s h) (zR s h) (hzR s h) (lamR s h)
      (hlamR s h)).toChainM h28 hI hInj) i hi.le).lam =
      pairedFun (R s h i hi).I.toPlaceRetentionG.toRetainedPairing.QP (R s h i hi).tr
        (R s h i hi).zP

variable {P}

/-- **The stage chains from the step data** (tex 4142–4194, 4385–4451): the chains of
`stagedSteps` with the leaf's Frobenius data `stagedSteps_stageFrobAt`. Definition. -/
def StageChainInputs.toChains {h28 : MilneADT_I_2_8} {hI : IwasawaGenerators}
    {hInj : GenuineCochainsInjective} {G : Set ℕ} {HC : ∀ s, s ∈ G → StageClassesAtS P s}
    (Q : StageChainInputs P h28 hI hInj G HC) : StageChainsS P h28 hI hInj G HC where
  hpos := Q.hpos
  m0 := Q.m0
  m1 := Q.m1
  m2 := Q.m2
  gs := fun s h => stagedSteps P (Q.hpos s h) Q.m0 Q.m1 Q.m2 (Q.st0 s h) (Q.zR s h) (Q.hzR s h)
    (Q.lamR s h) (Q.hlamR s h)
  hz0 := Q.hz0
  hzR := Q.hzR'
  R := Q.R
  he := Q.he
  hR := Q.hR
  hP := Q.hP
  hfrob := fun s h => stagedSteps_stageFrobAt P h28 hI hInj (Q.hpos s h) Q.m0 Q.m1 Q.m2
    (Q.st0 s h) (Q.zR s h) (Q.hzR s h) (Q.lamR s h) (Q.hlamR s h)

/-- The chains of `toChains` are those of `stagedSteps`. PROVED (`rfl`). -/
theorem StageChainInputs.toChains_gs {h28 : MilneADT_I_2_8} {hI : IwasawaGenerators}
    {hInj : GenuineCochainsInjective} {G : Set ℕ} {HC : ∀ s, s ∈ G → StageClassesAtS P s}
    (Q : StageChainInputs P h28 hI hInj G HC) (s : ℕ) (h : s ∈ G) :
    Q.toChains.gs s h = stagedSteps P (Q.hpos s h) Q.m0 Q.m1 Q.m2 (Q.st0 s h) (Q.zR s h)
      (Q.hzR s h) (Q.lamR s h) (Q.hlamR s h) :=
  rfl

end ZInQ.Contrib.OneProof.Ms4Address
