import ZInQKernel.Contrib.OneProof.Ms7Final.Post
import ZInQKernel.Contrib.OneProof.Ms7Mx.E3.All
import ZInQKernel.Contrib.OneProof.Ms7Mx.E4.All
import ZInQKernel.Contrib.OneProof.Ms7Mx.Small.LevelSupport

/-!
# Theorem 5.3, edition MS7.5: the post leaves

Manuscript `diophantine_zq.tex`, Theorem 5.3 (tex 2403–2446), base zero (tex 4330–4376, with the
stage comparisons tex 3933–3968, 4005–4018, 5315–5335), the clearing (Lemma 9.7, Proposition 9.8,
tex 5208–5645).

The post leaves `Ms7Final.PostLeavesMS7` with two inputs narrowed:

* `clr`, the clearing construction `Ms7E3.ClearingConstructionLeafE3`, is asked as the clearing
  inputs `Ms7Mx.E3.ClearingInputsE3` (the source, the budget (5.7) and the transport, for some
  budget constants); `Ms7Mx.E3.clearingConstructionLeafE3_of_inputs` gives the construction and
  `Ms7Mx.E3.clearingConstructionLeafE3_iff` shows that nothing is lost;
* in `rep`, at a chain slot, the stage comparisons `sm : StageMapsInput` of
  `Ms7E9.BaseZeroInputs4L` are no longer asked: at the support `P_K ∪ (places of the chain)` they
  are built by `Ms7Mx.E4.smOfAddressUnionLS` from a smaller support with full `2`-power torsion,
  the condition `PkInStageSupport`, the cited leaf `KummerUnramifiedGoodOdd` (the Kummer classes
  are unramified at the good places of odd residue characteristic) and the level support, which
  is PROVED from `ModularNewform` (`Ms7Mx.Small.levelSupport3_of_modularNewform`).

* `BaseZeroInputs4LAt`, `BaseZeroInputs4LMx`, `SlotBaseZero9AtMx`, `BaseZeroLeafE9Mx`,
  `PostLeavesMS75` (definitions);
* `BaseZeroInputs4LAt.toL`, `BaseZeroInputs4L.toAt`, `BaseZeroInputs4LMx.toL`,
  `SlotBaseZero9AtMx.toE9`, `BaseZeroLeafE9Mx.toE9`,
  `PostLeavesMS75.toMS7` (definitions / PROVED): the narrowed leaves give the leaves of edition
  MS7.4.

Kinds: definitions and PROVED.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms75Final

open Matrix Filter NumberField IsDedekindDomain
open ZInQ.Manuscript ZInQ.Manuscript.RC ZInQ.Manuscript.RC.Wiring ZInQ.Manuscript.RC.Uniform
  ZInQ.Manuscript.RC.Rings ZInQ.Manuscript.RC.BaseZeroLimit ZInQ.Manuscript.RC.BaseZeroAssembly
  ZInQ.Manuscript.RC.BaseZeroLeaf ZInQ.Manuscript.RC.CalPoint
  ZInQ.Manuscript.SelmerTwoPower ZInQ.Contrib.CloudB3RC53 ZInQ.Contrib.OneProof.GenuineSelmerB
  ZInQ.Contrib.OneProof.GenuineSelmerW ZInQ.Contrib.OneProof.CommonCoordinateLeaf
  ZInQ.Manuscript.RC.SelmerComplex
  ZInQ.Contrib.OneProof.MsHeegnerStages ZInQ.Contrib.CloudB3RC53.Torsion
  ZInQ.Contrib.CloudB3E2.NormCochain ZInQ.Contrib.CloudB3RC53.CommonCoordinate
  ZInQ.Contrib.CloudB3RC53.PairedFunctional
open ZInQ.Manuscript.RC.Limits (ulimVec ulimMat MilneADT_I_2_8)
open ZInQ.Manuscript.RC.Local (IwasawaGenerators)
open ZInQ.Manuscript.RC.CoefModules (FullTorsion)
open ZInQ.Contrib.OneProof.GenuineSelmer (AddressPackage)
open ZInQ.Contrib.CloudB3RC53.CST (newformLevel)
open ZInQ.Contrib.OneProof.Ms2Heegner (GrossHeegnerOrbitOrientation InputsOver)
open ZInQ.Contrib.OneProof.Ms2CentralFibre (baseZeroRealization)
open ZInQ.Contrib.OneProof.Ms3StageMaps (KummerPerfect StageMapsInput StageInverseInput)
open ZInQ.Contrib.OneProof.Ms5Final.EmptyChain (AddrSlot FamilyPackageE GenuineSelmerPackageE)
open ZInQ.Contrib.OneProof.Ms6Final.EmptyChain (BaseZeroSlotModel)
open ZInQ.Contrib.OneProof.Ms7E9 (E2AnchorPinL majStagesL majPointL repPinL BaseZeroInputs4L
  SlotBaseZero9At BaseZeroLeafE9)
open ZInQ.Manuscript.RC.CoefModules
open Classical
open scoped PowerSeries.WithPiTopology

attribute [local instance] ptSAction acoefTop acoefTop_discrete stageIsoA TopRep.distribMulAction
  TopRep.smulCommClass groupRingTop

section Slot

variable {ℓ : ℕ} [(Ecurve ℓ).IsElliptic] {W : WData ℓ} {C : TateCoef (Ecurve ℓ)} {F : Family}
  {Ψ : GenuineFamilyMovingCharacter C.K ℓ F.Q} {U : Ultrafilter ℕ}
  {hU : (U : Filter ℕ) ≤ cofinite} {h28 : MilneADT_I_2_8} {hI : IwasawaGenerators}

/-- **The base-zero inputs at a chain slot at a given support and given stage comparisons**
(tex 4330–4376, 3895–3986, 2914–2936, 5315–5353): the fields of `Ms7E9.BaseZeroInputs4L` other
than the support `S`, its full `2`-power torsion `hFull` and the stage comparisons `sm`, which are
parameters. Kind: definition (data). -/
structure BaseZeroInputs4LAt (A : AddressPackage C W.toRCData F 0 Ψ U hU h28 hI)
    (hcomp : CompanionFactSeven W.toRCData) (hM : InputsOver W.toRCData.kfin Ψ)
    (S : Set (HeightOneSpectrum (𝓞 C.K)))
    (hFull : ∀ n : ℕ, FullTorsion C.K S (curveOver ℓ C.K) (2 ^ n))
    (sm : haveI := isElliptic_curveOver ‹(Ecurve ℓ).IsElliptic› C.K
      StageMapsInput A.Q C.K S hFull) : Type 1 where
  /-- the common modular parametrization data of the stage inputs -/
  cp : CSTParam (Ecurve ℓ)
  /-- the common complex embedding of the stage inputs -/
  emb : ZInQ.Manuscript.RC.PrintsArith.Qbar →ₐ[ℚ] ℂ
  /-- the common identification of the algebraic closures -/
  κ : ZInQ.Manuscript.RC.PrintsArith.Qbar ≃ₐ[ℚ] AlgebraicClosure C.K
  /-- the stage inputs use `d = r_{t+1}` and `(cp, emb, κ)` (tex 2914–2921) -/
  stagePin : E2AnchorPinL A cp emb κ
  /-- PRINT (UNREAD): Gross, *Heegner points on X₀(N)*, 1984, §1–§3 -/
  gross : GrossHeegnerOrbitOrientation C.K (Ecurve ℓ) cp emb κ
  /-- global division towers in `E(K_S)` -/
  hdiv : GlobalDivisionTowers S (curveOver ℓ C.K)
  /-- S1: the perfectness of `C_K` and its cohomology shape (tex 5261–5262, 5285–5312) -/
  kp : haveI := isElliptic_curveOver ‹(Ecurve ℓ).IsElliptic› C.K
    KummerPerfect S (curveOver ℓ C.K) hFull
  /-- S2: the homotopy inverses of the genuine composites (tex 5315–5353) -/
  si : haveI := isElliptic_curveOver ‹(Ecurve ℓ).IsElliptic› C.K
    StageInverseInput kp sm
  /-- `dim H⁰(K₀) = 0` -/
  dim0 : Module.finrank ℚ_[2] ((kummerK0 ‹_› C.K S hFull).homology 0) = 0
  /-- `dim H¹(K₀) = 1` -/
  dim1 : Module.finrank ℚ_[2] ((kummerK0 ‹_› C.K S hFull).homology 1) = 1
  /-- `dim H²(K₀) = 1` -/
  dim2 : Module.finrank ℚ_[2] ((kummerK0 ‹_› C.K S hFull).homology 2) = 1
  /-- `dim H³(K₀) = 0` -/
  dim3 : Module.finrank ℚ_[2] ((kummerK0 ‹_› C.K S hFull).homology 3) = 0
  /-- the limit Kummer coordinates of the stages of the fixed orientation are a central cycle of
  class `e₁(c_K(P))` for the realization of the produced repaired data (tex 3961–3968) -/
  hjay : ∃ hc : toQ (ulimVec U (majStagesL hcomp hM stagePin gross).jay) ∈
      LinearMap.ker (centralFibreOf A.Q).d1.mulVecLin,
    (Submodule.Quotient.mk ⟨_, hc⟩ : matH1 (centralFibreOf A.Q)) =
      (baseZeroRealization A.Q ‹_› C.K S hFull (repPinL A S hFull kp sm si).1).e1
        (ratKummer ‹_› C.K S hFull hdiv (majPointL hcomp stagePin))

/-- **The inputs at a given support and stage comparisons give the inputs of edition MS7.4**
(definition): `S`, `hFull`, `sm` from the parameters, every other field copied. -/
def BaseZeroInputs4LAt.toL {A : AddressPackage C W.toRCData F 0 Ψ U hU h28 hI}
    {hcomp : CompanionFactSeven W.toRCData} {hM : InputsOver W.toRCData.kfin Ψ}
    {S : Set (HeightOneSpectrum (𝓞 C.K))}
    {hFull : ∀ n : ℕ, FullTorsion C.K S (curveOver ℓ C.K) (2 ^ n)}
    {sm : haveI := isElliptic_curveOver ‹(Ecurve ℓ).IsElliptic› C.K
      StageMapsInput A.Q C.K S hFull}
    (M : BaseZeroInputs4LAt A hcomp hM S hFull sm) : BaseZeroInputs4L A hcomp hM where
  cp := M.cp
  emb := M.emb
  κ := M.κ
  stagePin := M.stagePin
  gross := M.gross
  S := S
  hFull := hFull
  hdiv := M.hdiv
  kp := M.kp
  sm := sm
  si := M.si
  dim0 := M.dim0
  dim1 := M.dim1
  dim2 := M.dim2
  dim3 := M.dim3
  hjay := M.hjay

/-- **The inputs of edition MS7.4 are exactly the inputs at their own support and stage
comparisons** (definition): every field other than `S`, `hFull`, `sm` copied. -/
def _root_.ZInQ.Contrib.OneProof.Ms7E9.BaseZeroInputs4L.toAt
    {A : AddressPackage C W.toRCData F 0 Ψ U hU h28 hI}
    {hcomp : CompanionFactSeven W.toRCData} {hM : InputsOver W.toRCData.kfin Ψ}
    (M : BaseZeroInputs4L A hcomp hM) : BaseZeroInputs4LAt A hcomp hM M.S M.hFull M.sm where
  cp := M.cp
  emb := M.emb
  κ := M.κ
  stagePin := M.stagePin
  gross := M.gross
  hdiv := M.hdiv
  kp := M.kp
  si := M.si
  dim0 := M.dim0
  dim1 := M.dim1
  dim2 := M.dim2
  dim3 := M.dim3
  hjay := M.hjay

/-- **The base-zero inputs at a chain slot with the stage comparisons built** (tex 4330–4376,
3895–3986, 4005–4018, 5315–5353): some support `S' ⊆ P_K ∪ (places of the chain)` with full
`2`-power torsion, the condition `PkInStageSupport` (the places above `2N` lie in every retained
stage support), the cited leaf `KummerUnramifiedGoodOdd` (Milne, *Abelian varieties*, 1986,
Cor. 20.8: the Kummer classes are unramified at the good places of odd residue characteristic),
and the inputs `BaseZeroInputs4LAt` at the support `P_K ∪ (places of the chain)` and the stage
comparisons built from them by `Ms7Mx.E4.smOfAddressUnionLS`. The level support and the
admissibility of `ℓ` are parameters. Kind: definition (`Prop`). -/
def BaseZeroInputs4LMx (A : AddressPackage C W.toRCData F 0 Ψ U hU h28 hI)
    (hcomp : CompanionFactSeven W.toRCData) (hM : InputsOver W.toRCData.kfin Ψ)
    (hls : ZInQ.Contrib.OneProof.Ms7E1.LevelSupport3) (hadm : Adm ℓ) : Prop :=
  ∃ (S' : Set (HeightOneSpectrum (𝓞 C.K))) (hS' : S' ⊆ A.P.Pk ∪ Set.range A.P.pl)
    (hFull' : ∀ n : ℕ, FullTorsion C.K S' (curveOver ℓ C.K) (2 ^ n))
    (hPk0 : Ms7Mx.E4.PkInStageSupport A.P A.Gs)
    (hleaf : Ms7Mx.E4.KummerUnramifiedGoodOdd ((Ecurve ℓ).baseChange C.K)
      (Ms7Mx.E4.fullTorsion_union A.P hS' hFull')),
    Nonempty (BaseZeroInputs4LAt A hcomp hM (A.P.Pk ∪ Set.range A.P.pl)
      (Ms7Mx.E4.fullTorsion_union A.P hS' hFull')
      (Ms7Mx.E4.smOfAddressUnionLS A hPk0 hS' hFull' hleaf hls hadm))

/-- **The narrowed inputs give the inputs of edition MS7.4** (PROVED): the support
`P_K ∪ (places of the chain)`, its full torsion `fullTorsion_union`, and the stage comparisons
`smOfAddressUnionLS`; every other field copied (`BaseZeroInputs4LAt.toL`). -/
theorem BaseZeroInputs4LMx.toL {A : AddressPackage C W.toRCData F 0 Ψ U hU h28 hI}
    {hcomp : CompanionFactSeven W.toRCData} {hM : InputsOver W.toRCData.kfin Ψ}
    {hls : ZInQ.Contrib.OneProof.Ms7E1.LevelSupport3} {hadm : Adm ℓ}
    (h : BaseZeroInputs4LMx A hcomp hM hls hadm) : Nonempty (BaseZeroInputs4L A hcomp hM) := by
  obtain ⟨_, _, _, _, _, ⟨M⟩⟩ := h
  exact ⟨M.toL⟩

/-- **Base zero at a slot of the address `0`, narrowed** (tex 4330–4376, 4150): at a chain slot,
the narrowed inputs; at a no-chain slot, the slot model (unchanged). Kind: definition (`Prop`). -/
def SlotBaseZero9AtMx (hcomp : CompanionFactSeven W.toRCData)
    (hls : ZInQ.Contrib.OneProof.Ms7E1.LevelSupport3) (hadm : Adm ℓ) :
    AddrSlot C W.toRCData F 0 Ψ U hU h28 hI → Prop
  | .chain A _ => ∀ hM : InputsOver W.toRCData.kfin Ψ, BaseZeroInputs4LMx A hcomp hM hls hadm
  | .noChain N => Nonempty (BaseZeroSlotModel C N.L)

/-- **The narrowed slot leaf gives the slot leaf of edition MS7.4** (PROVED). -/
theorem SlotBaseZero9AtMx.toE9 {hcomp : CompanionFactSeven W.toRCData}
    {hls : ZInQ.Contrib.OneProof.Ms7E1.LevelSupport3} {hadm : Adm ℓ} :
    ∀ {a : AddrSlot C W.toRCData F 0 Ψ U hU h28 hI}, SlotBaseZero9AtMx hcomp hls hadm a →
      SlotBaseZero9At hcomp a
  | .chain _ _, h => fun hM => (h hM).toL
  | .noChain _, h => h

end Slot

section Leaf

variable {ℓ : ℕ} [(Ecurve ℓ).IsElliptic] {W : WData ℓ}

/-- **The narrowed base-zero leaf over the package with the slot** (tex 4330–4376): under the
rank hypotheses, at every final family, the narrowed base zero at the slot of the address `0`.
Kind: definition (`Prop`). -/
def BaseZeroLeafE9Mx (pkg : GenuineSelmerPackageE W) (hcomp : CompanionFactSeven W.toRCData)
    (hls : ZInQ.Contrib.OneProof.Ms7E1.LevelSupport3) (hadm : Adm ℓ) : Prop :=
  SelmerCorankOneOverK ℓ W.toRCData.kfin → AnalyticRank (Etw ℓ W.toRCData.kfin) 0 →
    ∀ Co Ce : ℤ, ∀ F : Family, ∀ hF : W.toRCData.FinalFamilyAt Co Ce F,
      SlotBaseZero9AtMx hcomp hls hadm ((pkg.fam Co Ce F hF).addr 0)

/-- **The narrowed leaf gives the leaf `rep` of edition MS7.4** (PROVED). -/
theorem BaseZeroLeafE9Mx.toE9 {pkg : GenuineSelmerPackageE W}
    {hcomp : CompanionFactSeven W.toRCData} {hls : ZInQ.Contrib.OneProof.Ms7E1.LevelSupport3}
    {hadm : Adm ℓ} (h : BaseZeroLeafE9Mx pkg hcomp hls hadm) : BaseZeroLeafE9 pkg hcomp :=
  fun hSel hk Co Ce F hF => SlotBaseZero9AtMx.toE9 (h hSel hk Co Ce F hF)

end Leaf

section Post

open ZInQ.Manuscript.RC.TateWiring
open ZInQ.Contrib.OneProof.GenuineSelmer
open ZInQ.Contrib.OneProof.MsFinalGlue
open ZInQ.Contrib.OneProof.MsRetarget
open ZInQ.Manuscript.RC.Wiring.KernelFields
open ZInQ.Manuscript.RC.CompanionUnit (Selection finalSupport)
open ZInQ.Manuscript.RC.Even (CentralNormalization)
open ZInQ.Manuscript.RC.PrintsAnalytic (ModularNewform)
open ZInQ.Contrib.RC53Assist.DiskOrders (MordellWeilNumberFieldPrint)
open ZInQ.Contrib.OneProof.Ms2Retained (RIPrints)
open ZInQ.Manuscript.RC.Ms2Constituents (ModularGaloisLeaves)
open ZInQ.Manuscript.RC.CalibrationLeaf
open ZInQ.Contrib.OneProof.Ms2Calibration (cEE)
open ZInQ.Contrib.OneProof.Ms2Final
open ZInQ.Contrib.OneProof.Ms3Interface
open ZInQ.Contrib.OneProof.Ms3OddMin
open ZInQ.Contrib.OneProof.Ms4Final
open ZInQ.Contrib.OneProof.Ms6Final.EmptyChain
open ZInQ.Contrib.OneProof.Ms7Final (PostLeavesMS7 SwitchInputsMS7)

variable {D : ∀ ℓ : ℕ, ℤ → WData ℓ} {kSel : ℕ → ℤ → ℤ} {ℓ : ℕ} {h δ : ℤ}

/-- **The post leaves of edition MS7.5** (definition, data): the binders of
`Ms7Final.PostLeavesMS7`; the clearing asked as the clearing inputs (`clrIn`), base zero at chain
slots with the stage comparisons built (`rep`, `BaseZeroLeafE9Mx` at the level support from
`ModularNewform`); `sw`, `vL`, `hvL`, `cal` as in `PostLeavesMS7`. -/
structure PostLeavesMS75 (mgl : ModularGaloisLeaves) (hℓ : 0 < ℓ)
    (hodd : ¬ ((canonDataK D kSel ℓ h).withChoices h δ).OddEmptyUnit)
    (hS2N : ∀ p : ℕ, p.Prime → p ∣ 2 * newformLevel (Ecurve ℓ) →
      p ∈ ((canonDataK D kSel ℓ h).withChoices h δ).toRCData.S)
    (companion : CompanionLeaf ((canonDataK D kSel ℓ h).withChoices h δ))
    (J : OddStagedInstance ((canonDataK D kSel ℓ h).withChoices h δ))
    (hJB : supportOfK kSel ℓ h ⊆ J.B) {C₀ : CentralNormalization (Ecurve ℓ)}
    {Sold Tr : Finset ℕ} {hstar : ℤ} (A : Selection C₀ Sold Tr hstar)
    (hkA : ((canonDataK D kSel ℓ h).withChoices h δ).kfin = A.k)
    (hS : finalSupport ℓ Sold Tr hstar A.k ⊆ supportOfK kSel ℓ h)
    (hM : ModularNewform) (hadm : Adm ℓ) (Pr : Prints)
    (serre : ZInQ.Manuscript.RC.PrintsArith.SerreThm3)
    (cmj : ZInQ.Manuscript.RC.PrintsArith.CMjInteger)
    (milne : MilneADT_I_2_8) (iwasawa : IwasawaGenerators) (hMW : MordellWeilNumberFieldPrint)
    (riPrints : RIPrints) (hES : EichlerShimuraReduction)
    (hK1 : ZInQ.Manuscript.RC.KummerCorankOneGlue) (B : CalibrationBookProps)
    (addr : letI := pkg2_elliptic hℓ
      letI := pkg2_full (postSupport3 D kSel ℓ h δ) (postSupport3_six hℓ)
      W6hAddrDataE ((canonDataK D kSel ℓ h).withChoices h δ)
        (companionFactSeven_of_companionLeaf companion hodd) hS2N serre cmj hℓ (frobTrace3 hES ℓ)
        milne iwasawa (postSupport3 D kSel ℓ h δ)) :
    Type 1 where
  /-- MANUSCRIPT (Lemma 9.7, Proposition 9.8, tex 5208–5645): the clearing inputs over the slot
  package (the source, the budget (5.7) and the transport), for some budget constants -/
  clrIn : letI := pkg2_elliptic hℓ
    letI := pkg2_full (postSupport3 D kSel ℓ h δ) (postSupport3_six hℓ)
    ∃ dK hK tK : ℕ, Ms7Mx.E3.ClearingInputsE3
      (w6hPkgE (companionFactSeven_of_companionLeaf companion hodd) hS2N serre cmj hℓ
        (frobTrace3 hES ℓ) milne iwasawa (postSupport3 D kSel ℓ h δ) addr)
      (cEE serre cmj hℓ) dK hK tK
  /-- base zero at every final family at the slot of the address `0`, with the stage comparisons
  at chain slots built from the cited leaf (tex 4330–4376) -/
  rep : letI := pkg2_elliptic hℓ
    letI := pkg2_full (postSupport3 D kSel ℓ h δ) (postSupport3_six hℓ)
    BaseZeroLeafE9Mx
      (w6hPkgE (companionFactSeven_of_companionLeaf companion hodd) hS2N serre cmj hℓ
        (frobTrace3 hES ℓ) milne iwasawa (postSupport3 D kSel ℓ h δ) addr)
      (companionFactSeven_of_companionLeaf companion hodd)
      (Ms7Mx.Small.levelSupport3_of_modularNewform hM) hadm
  /-- MANUSCRIPT (Proposition 9.6, tex 4976–5199): as in `PostLeavesMS7` -/
  sw : letI := pkg2_elliptic hℓ
    letI := pkg2_full (postSupport3 D kSel ℓ h δ) (postSupport3_six hℓ)
    SwitchInputsMS7
      (w6hPkgE (companionFactSeven_of_companionLeaf companion hodd) hS2N serre cmj hℓ
        (frobTrace3 hES ℓ) milne iwasawa (postSupport3 D kSel ℓ h δ) addr)
  /-- the valuation of the fixed multiplier -/
  vL : ℤ
  /-- it is nonnegative -/
  hvL : 0 ≤ vL
  /-- the per-address calibration inputs with the central point pinned to the ring-class point
  (tex 3987–4141, 2411–2416) -/
  cal : letI := pkg2_elliptic hℓ
    letI := pkg2_full (postSupport3 D kSel ℓ h δ) (postSupport3_six hℓ)
    ∀ Co Ce : ℤ, ∀ F : Family,
      ∀ hF : ((canonDataK D kSel ℓ h).withChoices h δ).toRCData.FinalFamilyAt Co Ce F,
      ∀ x : Addr F.b, ∀ h1 : AnalyticRank (Etw ℓ (F.h x)) 1,
      ∀ h0 : AnalyticRank (Etw ℓ (F.h x *
        ((canonDataK D kSel ℓ h).withChoices h δ).toRCData.kfin)) 0,
        Nonempty (Ms7E5.Cal.PinnedAddressInputs
          (w6hPkgE (companionFactSeven_of_companionLeaf companion hodd) hS2N serre cmj hℓ
            (frobTrace3 hES ℓ) milne iwasawa (postSupport3 D kSel ℓ h δ) addr) B
          (companionFacts_of_companionFactSeven (companionFactSeven_of_companionLeaf companion
            hodd))
          vL (cEE serre cmj hℓ) (cal2_hN hM hadm)
          (w6hPkgE_movingTraceBound (cal2_hN hM hadm)) w6hPkgE_presentations hℓ Pr hK1 hMW
          hF x h1 h0)

/-- **The narrowed post leaves give the post leaves of edition MS7.4** (definition): the clearing
construction from the clearing inputs (`clearingConstructionLeafE3_of_inputs`), base zero through
`BaseZeroLeafE9Mx.toE9`; every other field copied. -/
def PostLeavesMS75.toMS7 {mgl : ModularGaloisLeaves} {hℓ : 0 < ℓ}
    {hodd : ¬ ((canonDataK D kSel ℓ h).withChoices h δ).OddEmptyUnit}
    {hS2N : ∀ p : ℕ, p.Prime → p ∣ 2 * newformLevel (Ecurve ℓ) →
      p ∈ ((canonDataK D kSel ℓ h).withChoices h δ).toRCData.S}
    {companion : CompanionLeaf ((canonDataK D kSel ℓ h).withChoices h δ)}
    {J : OddStagedInstance ((canonDataK D kSel ℓ h).withChoices h δ)}
    {hJB : supportOfK kSel ℓ h ⊆ J.B} {C₀ : CentralNormalization (Ecurve ℓ)}
    {Sold Tr : Finset ℕ} {hstar : ℤ} {A : Selection C₀ Sold Tr hstar}
    {hkA : ((canonDataK D kSel ℓ h).withChoices h δ).kfin = A.k}
    {hS : finalSupport ℓ Sold Tr hstar A.k ⊆ supportOfK kSel ℓ h}
    {hM : ModularNewform} {hadm : Adm ℓ} {Pr : Prints}
    {serre : ZInQ.Manuscript.RC.PrintsArith.SerreThm3}
    {cmj : ZInQ.Manuscript.RC.PrintsArith.CMjInteger}
    {milne : MilneADT_I_2_8} {iwasawa : IwasawaGenerators} {hMW : MordellWeilNumberFieldPrint}
    {riPrints : RIPrints} {hES : EichlerShimuraReduction}
    {hK1 : ZInQ.Manuscript.RC.KummerCorankOneGlue} {B : CalibrationBookProps}
    {addr : letI := pkg2_elliptic hℓ
      letI := pkg2_full (postSupport3 D kSel ℓ h δ) (postSupport3_six hℓ)
      W6hAddrDataE ((canonDataK D kSel ℓ h).withChoices h δ)
        (companionFactSeven_of_companionLeaf companion hodd) hS2N serre cmj hℓ (frobTrace3 hES ℓ)
        milne iwasawa (postSupport3 D kSel ℓ h δ)}
    (p : PostLeavesMS75 mgl hℓ hodd hS2N companion J hJB A hkA hS hM hadm Pr serre cmj milne
      iwasawa hMW riPrints hES hK1 B addr) :
    PostLeavesMS7 mgl hℓ hodd hS2N companion J hJB A hkA hS hM hadm Pr serre cmj milne
      iwasawa hMW riPrints hES hK1 B addr :=
  letI := pkg2_elliptic hℓ
  letI := pkg2_full (postSupport3 D kSel ℓ h δ) (postSupport3_six hℓ)
  { clr := by
      obtain ⟨_, _, _, H⟩ := p.clrIn
      exact Ms7Mx.E3.clearingConstructionLeafE3_of_inputs H
    rep := BaseZeroLeafE9Mx.toE9 p.rep
    sw := p.sw
    vL := p.vL
    hvL := p.hvL
    cal := p.cal }

end Post

end ZInQ.Contrib.OneProof.Ms75Final
