import ZInQKernel.Contrib.OneProof.Ms7Mx.CalN.PostF
import ZInQKernel.Contrib.OneProof.Ms7Mx.WNAt.Address

/-!
# The post leaves of the assembly from `PostLeavesMS75MF`, Waldspurger's input at the instances read

Manuscript `diophantine_zq.tex`, Theorem 5.3 (tex 2403–2446), the address leaf
(tex 10268–10270) and the calibration (tex 3987–4141).

* **`PostLeavesMS75MF.toPostLeavesTCEAt`** (PROVED): the proof of
  `Ms7Mx.CalN.PostLeavesMS75MN.toPostLeavesTCE`, with the per-address calibration inputs through
  `PostLeavesMS75MF.toMN` (Milne's identity at the finiteness of Ш supplied at each address) and
  the address density through `Ms7Mx.WaldNV.addressDensityLeaf_atAt` (Waldspurger's input at the
  companion twist, clause (b) of `WaldspurgerNonvanishingAt`).

Kinds: PROVED.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms7Mx.CalN

open NumberField IsDedekindDomain
open ZInQ ZInQ.Manuscript ZInQ.Manuscript.RC ZInQ.Manuscript.RC.TateWiring ZInQ.Manuscript.RC.Wiring
open ZInQ.Manuscript.SelmerTwoPower ZInQ.Contrib.CloudB3RC53
open ZInQ.Manuscript.RC.PrintsArith (SerreThm3 CMjInteger)
open ZInQ.Contrib.CloudB3RC53.CST (newformLevel)
open ZInQ.Contrib.OneProof.CommonCoordinateLeaf
open ZInQ.Contrib.OneProof.GenuineSelmer
open ZInQ.Contrib.OneProof.GenuineSelmerW
open ZInQ.Contrib.OneProof.MsFinalGlue
open ZInQ.Contrib.OneProof.MsRetarget
open ZInQ.Manuscript.RC.Limits (MilneADT_I_2_8)
open ZInQ.Manuscript.RC.Local (IwasawaGenerators)
open ZInQ.Manuscript.RC.Wiring.KernelFields
open ZInQ.Manuscript.RC.AddressGenuine (OddDensityModels EvenDensityModels KSplitSeed)
open ZInQ.Manuscript.RC.CompanionUnit (Selection finalSupport)
open ZInQ.Manuscript.RC.Even (CentralNormalization)
open ZInQ.Manuscript.RC.PrintsAnalytic (ModularNewform)
open ZInQ.Contrib.RC53Assist.DiskOrders (MordellWeilNumberFieldPrint)
open ZInQ.Manuscript.RC.Ms2Constituents (ModularGaloisLeaves)
open ZInQ.Manuscript.RC.CalibrationLeaf
open ZInQ.Contrib.OneProof.Ms2Calibration (cEE)
open ZInQ.Contrib.OneProof.Ms2Calibration.Blocks (FrobeniusTateTracePrint TateInertiaTrivialPrint)
open ZInQ.Contrib.OneProof.Ms2Final
open ZInQ.Contrib.OneProof.Ms3Interface
open ZInQ.Contrib.OneProof.Ms3OddMin
open ZInQ.Contrib.OneProof.Ms3Calibration (TwistTorsionUniform ms3_rankOne
  KcEmbeddingComparison KcPlaceComparisonS)
open ZInQ.Contrib.OneProof.Ms3HalfWeight (ThetaMultiplierLaw ShimuraUnaryTheta)
open ZInQ.Contrib.OneProof.Ms4Final
open ZInQ.Contrib.OneProof.Ms6Final.EmptyChain
open ZInQ.Contrib.OneProof.Ms7Final
open ZInQ.Contrib.OneProof.Ms75Final (BaseZeroLeafE9Mx)
open ZInQ.Contrib.OneProof.Ms7Mx.RSV (RIPrintsM PostLeavesMS75M)

section Post

variable {D : ∀ ℓ : ℕ, ℤ → WData ℓ} {kSel : ℕ → ℤ → ℤ} {ℓ : ℕ} {h δ : ℤ}

variable {mgl : ModularGaloisLeaves} {hℓ : 0 < ℓ}
  {hodd : ¬ ((canonDataK D kSel ℓ h).withChoices h δ).OddEmptyUnit}
  {hS2N : ∀ p : ℕ, p.Prime → p ∣ 2 * newformLevel (Ecurve ℓ) →
    p ∈ ((canonDataK D kSel ℓ h).withChoices h δ).toRCData.S}
  {companion : CompanionLeaf ((canonDataK D kSel ℓ h).withChoices h δ)}
  {J : OddStagedInstance ((canonDataK D kSel ℓ h).withChoices h δ)}
  {hJB : supportOfK kSel ℓ h ⊆ J.B} {C₀ : CentralNormalization (Ecurve ℓ)}
  {Sold Tr : Finset ℕ} {hstar : ℤ} {A : Selection C₀ Sold Tr hstar}
  {hkA : ((canonDataK D kSel ℓ h).withChoices h δ).kfin = A.k}
  {hS : finalSupport ℓ Sold Tr hstar A.k ⊆ supportOfK kSel ℓ h}
  {hM : ModularNewform} {hadm : Adm ℓ} {Pr : Prints} {serre : SerreThm3} {cmj : CMjInteger}
  {milne : MilneADT_I_2_8} {iwasawa : IwasawaGenerators} {hMW : MordellWeilNumberFieldPrint}
  {hES : EichlerShimuraReduction}
  {hK1 : ZInQ.Manuscript.RC.KummerCorankOneGlue} {B : CalibrationBookProps}
  {addr : letI := pkg2_elliptic hℓ
    letI := pkg2_full (postSupport3 D kSel ℓ h δ) (postSupport3_six hℓ)
    W6hAddrDataE ((canonDataK D kSel ℓ h).withChoices h δ)
      (companionFactSeven_of_companionLeaf companion hodd) hS2N serre cmj hℓ (frobTrace3 hES ℓ)
      milne iwasawa (postSupport3 D kSel ℓ h δ)}

variable (hK : KSpec kSel)

/-- **The post leaves of the assembly from `PostLeavesMS75MF`, Waldspurger's input at the
instances read** (PROVED): the proof of `PostLeavesMS75MN.toPostLeavesTCE`, the per-address
calibration inputs through `PostLeavesMS75MF.toMN` and the address density through
`Ms7Mx.WaldNV.addressDensityLeaf_atAt` (clause (b)). -/
theorem PostLeavesMS75MF.toPostLeavesTCEAt {riPrints : RIPrintsM}
    (p : PostLeavesMS75MF mgl hℓ hodd hS2N companion J hJB A hkA hS hM hadm Pr serre cmj milne
      iwasawa hMW riPrints hES hK1 B addr)
    (hh : ((canonDataK D kSel ℓ h).withChoices h δ).toRCData.hstar ≠ 0)
    (oddModels : OddDensityModels ((canonDataK D kSel ℓ h).withChoices h δ)
      (canonCoordInputsK D hK hℓ companion hodd J hJB).labelData)
    (hWN : Ms7Mx.WaldNV.WaldspurgerNonvanishingAt) (hW : PrintsAnalytic.WaldspurgerCor2)
    (hR : AppE.RamseyAlgebraicModel) (hB : PoleS12.BCDTThmA)
    (hC : C₀.Lstar = ((canonDataK D kSel ℓ h).withChoices h δ).Lstar)
    (hθ : ThetaMultiplierLaw) (hU : ShimuraUnaryTheta)
    (milne38 : MilneADT_I_3_8_GoodReduction)
    (milne65 : ∀ S t, MilneADT_I_6_5_FixedLevelReading
      ((canonDataK D kSel ℓ h).withChoices h δ).toRCData.kfin S (curve t))
    (hCe : ∀ S t, KcEmbeddingComparison
      ((canonDataK D kSel ℓ h).withChoices h δ).toRCData.kfin S (curve t))
    (hCS : ∀ S t, KcPlaceComparisonS
      ((canonDataK D kSel ℓ h).withChoices h δ).toRCData.kfin S (curve t))
    (hTr : FrobeniusTateTracePrint) (hIn : TateInertiaTrivialPrint)
    (hH : ZInQ.Contrib.CloudB3RC53.Hasse.HasseBound) :
    PostLeavesTCE Ms7E3.ClrConstructionE3 ((canonDataK D kSel ℓ h).withChoices h δ) :=
  letI := pkg2_elliptic hℓ
  letI := pkg2_full (postSupport3 D kSel ℓ h δ) (postSupport3_six hℓ)
  { companion := companion
    address := fun _ =>
      Ms7Mx.WaldNV.addressDensityLeaf_atAt hWN hW hR hB ZInQ.Contrib.CloudB3RC53.Hasse.hasseConvergence_proved
        (GlueSweep.Ana.levelSupport_of_modularNewform hM)
        (canonCoordInputsK D hK hℓ companion hodd J hJB) C₀ hC companion hodd oddModels
        (fun hk G =>
          ⟨w7c_models hK mgl hℓ hodd companion J hJB A hkA hS
              (ms4_postEven hK hθ hU hℓ hodd companion J hJB A hkA hS) hk G,
            w7c_kSplitSeed hK mgl hℓ hodd companion J hJB A hkA hS
              (ms4_postHalf hK hθ hU hℓ hodd companion J hJB) hk G⟩)
    calibration := cal6_calibrationTarget hM hadm Pr (ms3_rankOne _ milne38 milne65 hCe hCS)
      hTr hIn hH ⟨B, p.vL, p.hvL, 4, Ms7E13.hc_elem hℓ, p.toMN.cal⟩
    common_coordinate := w6hPkgE_toNF addr
    prim_regular := Ms7E2.ms7e2_prim_regular_selected _ (chosenSwitchInputsE_of_MS7 p.sw)
    clearing := ⟨hadm, hh, inferInstance,
      w6hPkgE (companionFactSeven_of_companionLeaf companion hodd) hS2N
        serre cmj hℓ (frobTrace3 hES ℓ) milne iwasawa (postSupport3 D kSel ℓ h δ) addr,
      cEE serre cmj hℓ, p.toMN.clr⟩
    base_zero := (Ms7E9.BaseZeroLeafE9.toE_w6h (BaseZeroLeafE9Mx.toE9 p.rep)).toText }

end Post

end ZInQ.Contrib.OneProof.Ms7Mx.CalN
