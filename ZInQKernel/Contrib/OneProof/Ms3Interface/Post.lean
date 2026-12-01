import ZInQKernel.Contrib.OneProof.Ms3Interface.Support
import ZInQKernel.Contrib.OneProof.Ms3Interface.FrobTrace
import ZInQKernel.Contrib.OneProof.Ms3Interface.CalCore
import ZInQKernel.Contrib.OneProof.Ms3Clearing.Final
import ZInQKernel.Contrib.OneProof.Ms3Switches.Configs

/-!
# The post leaves with the support of the coefficient datum pinned

Manuscript `diophantine_zq.tex`, Theorem 5.3 (tex 2403–2446, 2584–2603); the coefficient
conventions (tex 2747–2781, 2016, 4469).

`PostLeavesMS3` is `Ms2Final.PostLeavesMS2` with five changes:

* no data `S` and no condition `hS6`: the support of the coefficient datum over `K = ℚ(√k)` is the
  set of places above the rational support of the final datum (`postSupport3`), and the places
  above `6ℓ` lie in it by the support construction (`postSupport3_six`, PROVED);
* no field `frobTrace`: the Frobenius traces of `E_ℓ` come from the one global statement
  `EichlerShimuraReduction` (`frobeniusTrace_of_eichlerShimura`; good reduction of the minimal
  model at a good prime is PROVED there);
* `hmod` at `cal3ModelLeafCore`: the orders of `𝒜(ℚ)_tors` and `Ш(𝒜)` are pinned faithfully and
  the cohomology shape `H` is PROVED (`cal2ModelLeafCore_of_cal3`);
* `clr3 : Ms3Clearing.ClearingLeafS3 …` in place of `clr : W8aClearingInputsL9 …`, whose field
  `full` (two-power torsion rational over a field unramified above 2) cannot hold;
* `sw : Ms3Switches.SwitchLeaves … false` (the switches on the empty chain support of the start
  model) in place of `sw : BuiltSwitchConfigs …` (whose stage data use the full chain support);
  `SwitchPrimesRegular` is PROVED from it (`switchPrimesRegular_of_switchLeaves`).

* `postSupport3`, `postSupport3_six` (definition, PROVED);
* `PostLeavesMS3` (definition, data); `PostLeavesMS3.toPostLeavesT` (PROVED).

Kinds: definitions and PROVED.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms3Interface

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
open ZInQ.Manuscript.RC.CompanionUnit (Selection finalSupport)
open ZInQ.Manuscript.RC.Even (CentralNormalization)
open ZInQ.Manuscript.RC.PrintsAnalytic (ModularNewform)
open ZInQ.Contrib.RC53Assist.DiskOrders (MordellWeilNumberFieldPrint)
open ZInQ.Contrib.OneProof.Ms2Retained (RIPrints)
open ZInQ.Contrib.OneProof.Ms2Calibration (cEE)
open ZInQ.Manuscript.RC.Ms2Constituents (ModularGaloisLeaves)
open ZInQ.Contrib.OneProof.Ms2Final

/-- The Frobenius traces of `E_ℓ` from the global statement (PROVED,
`frobeniusTrace_of_eichlerShimura`). -/
theorem frobTrace3 (hES : EichlerShimuraReduction) (ℓ : ℕ) : FrobeniusTrace (Ecurve ℓ) :=
  frobeniusTrace_of_eichlerShimura hES (Ecurve ℓ)

section Post

variable {D : ∀ ℓ : ℕ, ℤ → WData ℓ} {kSel : ℕ → ℤ → ℤ} (hK : KSpec kSel) {ℓ : ℕ} {h δ : ℤ}

variable (D kSel ℓ h δ) in
/-- **The support of the coefficient datum** (tex 2016, 2747–2781, 4469): the places of
`K = ℚ(√k)` above the rational support of the final datum (definition). -/
abbrev postSupport3 :
    Set (HeightOneSpectrum (𝓞 ↥(quadField (sqrtQbar
      ((canonDataK D kSel ℓ h).withChoices h δ).toRCData.kfin)))) :=
  placesAboveSupport ↥(quadField (sqrtQbar ((canonDataK D kSel ℓ h).withChoices h δ).toRCData.kfin))
    ((canonDataK D kSel ℓ h).withChoices h δ).toRCData.S

/-- **The places above `6ℓ` lie in the support of the coefficient datum** (PROVED): the support of
the final datum contains `S₀(ℓ)` (`S0_subset_avoidSet`, `avoidSet_subset_supportOfK`). -/
theorem postSupport3_six (hℓ : 0 < ℓ) :
    ∀ v : HeightOneSpectrum (𝓞 ↥(quadField (sqrtQbar
      ((canonDataK D kSel ℓ h).withChoices h δ).toRCData.kfin))),
    ((6 * ℓ : ℕ) : 𝓞 ↥(quadField (sqrtQbar
      ((canonDataK D kSel ℓ h).withChoices h δ).toRCData.kfin))) ∈ v.asIdeal →
      v ∈ postSupport3 D kSel ℓ h δ :=
  placesAboveSupport_six hℓ ((S0_subset_avoidSet ℓ h).trans (avoidSet_subset_supportOfK kSel ℓ h))

/-- **The post leaves with the support pinned**: the fields of `PostLeavesMS2` other than `S` and
`hS6`, at the support `postSupport3` and the PROVED `postSupport3_six`. Kind: definition (data). -/
structure PostLeavesMS3 (mgl : ModularGaloisLeaves) (hℓ : 0 < ℓ)
    (hodd : ¬ ((canonDataK D kSel ℓ h).withChoices h δ).OddEmptyUnit)
    (hS2N : ∀ p : ℕ, p.Prime → p ∣ 2 * newformLevel (Ecurve ℓ) →
      p ∈ ((canonDataK D kSel ℓ h).withChoices h δ).toRCData.S)
    (companion : CompanionLeaf ((canonDataK D kSel ℓ h).withChoices h δ))
    (J : OddStagedInstance ((canonDataK D kSel ℓ h).withChoices h δ))
    (hJB : supportOfK kSel ℓ h ⊆ J.B) {C₀ : CentralNormalization (Ecurve ℓ)}
    {Sold Tr : Finset ℕ} {hstar : ℤ} (A : Selection C₀ Sold Tr hstar)
    (hkA : ((canonDataK D kSel ℓ h).withChoices h δ).kfin = A.k)
    (hS : finalSupport ℓ Sold Tr hstar A.k ⊆ supportOfK kSel ℓ h)
    (hM : ModularNewform) (hadm : Adm ℓ) (Pr : Prints) (serre : SerreThm3) (cmj : CMjInteger)
    (milne : MilneADT_I_2_8) (iwasawa : IwasawaGenerators) (hMW : MordellWeilNumberFieldPrint)
    (riPrints : RIPrints) (hES : EichlerShimuraReduction)
    (hK1 : ZInQ.Manuscript.RC.KummerCorankOneGlue) :
    Type 1 where
  /-- as `PostLeavesMS2.even` -/
  even : ∀ (hk : ((canonDataK D kSel ℓ h).withChoices h δ).kfin < 0)
    (G : EvenReading.GenuineEvenSource C₀ hk
      (canonCoordInputsK D hK hℓ companion hodd J hJB).T),
    W7cEvenInputs (canonCoordInputsK D hK hℓ companion hodd J hJB).labelData G
      (even2_m₂_primeFactors (canonCoordInputsK D hK hℓ companion hodd J hJB))
      (even2_hlow (canonCoordInputsK D hK hℓ companion hodd J hJB) A hkA hS hk G)
  /-- as `PostLeavesMS2.half` -/
  half : ∀ (hk : ((canonDataK D kSel ℓ h).withChoices h δ).kfin < 0)
    (G : EvenReading.GenuineEvenSource C₀ hk
      (canonCoordInputsK D hK hℓ companion hodd J hJB).T),
    W7cHalfBlocks (canonCoordInputsK D hK hℓ companion hodd J hJB).labelData G
  /-- as `PostLeavesMS2.addr`, at the pinned support -/
  addr : letI := pkg2_elliptic hℓ
    letI := pkg2_full (postSupport3 D kSel ℓ h δ) (postSupport3_six hℓ)
    W6hAddrData ((canonDataK D kSel ℓ h).withChoices h δ)
      (companionFactSeven_of_companionLeaf companion hodd) hS2N serre cmj hℓ (frobTrace3 hES ℓ)
      milne
      iwasawa (postSupport3 D kSel ℓ h δ)
  /-- the corrected clearing leaf at `c_E = cEE` (`Ms3Clearing.ClearingLeafS3`: the stage Frobenius
  over supports where `E[2^∞]` is rational, the retained source as data, no budget), at the pinned
  support; it replaces `PostLeavesMS2.clr`, whose field `full` cannot hold -/
  clr3 : letI := pkg2_elliptic hℓ
    letI := pkg2_full (postSupport3 D kSel ℓ h δ) (postSupport3_six hℓ)
    Ms3Clearing.ClearingLeafS3
      (w6hPkg (companionFactSeven_of_companionLeaf companion hodd) hS2N serre cmj hℓ
        (frobTrace3 hES ℓ) milne iwasawa (postSupport3 D kSel ℓ h δ) addr)
      (cEE serre cmj hℓ)
  /-- as `PostLeavesMS2.rep`, at the pinned support -/
  rep : letI := pkg2_elliptic hℓ
    letI := pkg2_full (postSupport3 D kSel ℓ h δ) (postSupport3_six hℓ)
    SelmerCorankOneOverK ℓ ((canonDataK D kSel ℓ h).withChoices h δ).toRCData.kfin →
      AnalyticRank (Etw ℓ ((canonDataK D kSel ℓ h).withChoices h δ).toRCData.kfin) 0 →
      ∀ Co Ce : ℤ, ∀ F : Family,
        ∀ hF : ((canonDataK D kSel ℓ h).withChoices h δ).toRCData.FinalFamilyAt Co Ce F,
          Nonempty (W6hInputsRep
            (w6hPkg (companionFactSeven_of_companionLeaf companion hodd) hS2N serre cmj hℓ
              (frobTrace3 hES ℓ) milne iwasawa (postSupport3 D kSel ℓ h δ) addr) hF
            (companionFactSeven_of_companionLeaf companion hodd)
            (w6h_inputsOverCompanion Co Ce F hF))
  /-- the switching leaves of Proposition 9.6 on the empty chain support of the start model
  `C_∅` (`Ms3Switches.SwitchLeaves … false`, tex 4834–5205, 4976–4993), at the pinned support; it
  replaces `PostLeavesMS2.sw`, whose stage data tie the switches to the full chain support -/
  sw : letI := pkg2_elliptic hℓ
    letI := pkg2_full (postSupport3 D kSel ℓ h δ) (postSupport3_six hℓ)
    Ms3Switches.SwitchLeaves (GenuineSelmerPackageK.toGenuineSelmerPackage
      (w6hPkg (companionFactSeven_of_companionLeaf companion hodd) hS2N serre cmj hℓ
        (frobTrace3 hES ℓ) milne iwasawa (postSupport3 D kSel ℓ h δ) addr)) false
  /-- as `PostLeavesMS2.rankOne` -/
  rankOne : Cal2RankOneInputs ((canonDataK D kSel ℓ h).withChoices h δ).toRCData.kfin
  /-- as `PostLeavesMS2.hmod`, at the pinned support, with the faithful torsion and `Ш` orders and
  the cohomology shape PROVED (`cal3ModelLeafCore`, `cal2ModelLeafCore_of_cal3`) -/
  hmod : letI := pkg2_elliptic hℓ
    letI := pkg2_full (postSupport3 D kSel ℓ h δ) (postSupport3_six hℓ)
    cal3ModelLeafCore
      (w6hPkg (companionFactSeven_of_companionLeaf companion hodd) hS2N serre cmj hℓ
        (frobTrace3 hES ℓ)
        milne iwasawa (postSupport3 D kSel ℓ h δ) addr)
      (companionFacts_of_companionFactSeven (companionFactSeven_of_companionLeaf companion hodd))
      (cEE serre cmj hℓ) (cal2_hN hM hadm)
      (w6h_packageMovingTraceBound (cal2_hN hM hadm))
      w6h_packagePresentations Pr hK1 hMW

/-- **The post leaves of the generic assembly from `PostLeavesMS3`** (PROVED):
`Ms3Clearing.ms3_w7c_postLeavesT` (the generic post leaves with the corrected clearing leaf) at the
package `w6hPkg` over the pinned support with the Frobenius traces `frobTrace3`; the even models by
`w7c_models`, the `K`-split seed by `w7c_kSplitSeed`, base zero by `W6hBaseZeroInputs.toLeaf`, the
regularity by `switchPrimesRegular_of_switchLeaves`, the calibration by
`cal2_leafGW_of_core` at `cal2ModelLeafCore_of_cal3`. -/
theorem PostLeavesMS3.toPostLeavesT {mgl : ModularGaloisLeaves} {hℓ : 0 < ℓ}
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
    {riPrints : RIPrints} {hES : EichlerShimuraReduction}
    {hK1 : ZInQ.Manuscript.RC.KummerCorankOneGlue}
    (p : PostLeavesMS3 hK mgl hℓ hodd hS2N companion J hJB A hkA hS hM hadm Pr serre cmj milne
      iwasawa hMW riPrints hES hK1)
    (oddModels : AddressGenuine.OddDensityModels ((canonDataK D kSel ℓ h).withChoices h δ)
      (canonCoordInputsK D hK hℓ companion hodd J hJB).labelData)
    (hWN : PrintsAnalytic.WaldspurgerNonvanishing) (hW : PrintsAnalytic.WaldspurgerCor2)
    (hR : AppE.RamseyAlgebraicModel) (hB : PoleS12.BCDTThmA)
    (hC : C₀.Lstar = ((canonDataK D kSel ℓ h).withChoices h δ).Lstar) :
    PostLeavesT Ms3Clearing.ClrLeafS3 ((canonDataK D kSel ℓ h).withChoices h δ) :=
  letI := pkg2_elliptic hℓ
  letI := pkg2_full (postSupport3 D kSel ℓ h δ) (postSupport3_six hℓ)
  Ms3Clearing.ms3_w7c_postLeavesT hK hWN hW hR hB hM hC oddModels
    (w7c_models hK mgl hℓ hodd companion J hJB A hkA hS p.even)
    (w7c_kSplitSeed hK mgl hℓ hodd companion J hJB A hkA hS p.half)
    (w6hPkg (companionFactSeven_of_companionLeaf companion hodd) hS2N serre cmj hℓ
      (frobTrace3 hES ℓ) milne iwasawa (postSupport3 D kSel ℓ h δ) p.addr)
    (companionFacts_of_companionFactSeven (companionFactSeven_of_companionLeaf companion hodd))
    (cEE serre cmj hℓ)
    p.clr3
    (W6hBaseZeroInputs.toLeaf ⟨w6h_inputsOverCompanion, p.rep⟩)
    (pkg2_prim_regular_of_switchPrimesRegular _
      (Ms3Switches.switchPrimesRegular_of_switchLeaves p.sw))
    (cal2_leafGW_of_core _ _ _ hM hadm Pr p.rankOne
      (w6h_packageMovingTraceBound (cal2_hN hM hadm)) w6h_packagePresentations hMW
      (cal2ModelLeafCore_of_cal3 p.hmod))

end Post

end ZInQ.Contrib.OneProof.Ms3Interface
