import ZInQKernel.Contrib.OneProof.Ms2Final.Final
import ZInQKernel.Contrib.OneProof.Ms3Calibration.Core
import ZInQKernel.Contrib.OneProof.Ms3Calibration.PlaceDictionary
import ZInQKernel.Contrib.OneProof.Ms3Calibration.CentralFinal

/-!
# Adapters to the inputs of the final theorem

Manuscript `diophantine_zq.tex`, Proposition `ex:arith-central-calibration` (tex 3987–4141).

The final theorem `Ms2Final.restrictedConverseGenuine_of_leavesMS2` takes, in each
`PostLeavesMS2`, the fields

* `rankOne : Cal2RankOneInputs k`, and
* `hmod : cal2ModelLeafCore (w6hPkg …) … (cEE serre cmj hℓ) (cal2_hN hM hadm) … …`.

* **`ms3_rankOne`** (PROVED): `rankOne` from Milne ADT I.3.8 (PRINT, UNREAD), the fixed-level
  reading of Milne ADT I.6.5 (READING, UNREAD) and the two embedding/place comparisons isolated in
  file `PlaceDictionary` (the glue `KcPlaceDictionary(S)` and its converse are PROVED from them).
* **`ms3_hmod`** (PROVED): `hmod` at the binders of `PostLeavesMS2`, from the prints, the book
  statements, `vL ≥ 0`, the uniform torsion bound and `Ms3AddressInputsL` (with the `Λ`-level
  primitive model) at every address (file `Core`).
* **`ms3_hmodC`** (PROVED): the central leaf `hmodC` of `PostLeavesMS3`, the input of the
  restated final theorem `restrictedConverseGenuine_of_leavesMS3` (file `CentralFinal`, whose
  consumer reads the primitive model only at `t = 0`), from `Ms3AddressInputsC` (with the central
  primitive model, which is what the manuscript supplies).

Kinds: PROVED.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms3Calibration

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
open ZInQ.Manuscript.RC.LambdaCoef (HasFullTwoTorsion)
open ZInQ.Manuscript.RC.Wiring.KernelFields
open ZInQ.Manuscript.RC.AddressGenuine (OddDensityModels EvenDensityModels)
open ZInQ.Manuscript.RC.CompanionUnit (Selection finalSupport)
open ZInQ.Manuscript.RC.Even (CentralNormalization EvenLowerBound)
open ZInQ.Manuscript.RC.EvenReading (GenuineEvenSource RevGen)
open ZInQ.Manuscript.RC.ThetaBound (withTheta)
open ZInQ.Manuscript.RC.PrintsAnalytic (ModularNewform)
open ZInQ.Contrib.OneProof.MsProp96 (SwitchPrimesRegular)
open ZInQ.Contrib.OneProof.MsCalibration (PackageMovingTraceBound PackagePresentations)
open ZInQ.Contrib.RC53Assist.DiskOrders (MordellWeilNumberFieldPrint)
open ZInQ.Contrib.OneProof.Ms2Retained (RIPrints)
open ZInQ.Manuscript.RC.MsAppFLocal (MiyakeThm4617)
open ZInQ.Manuscript.RC.Ms2AppFLocal (CasselmanOldspacePS)
open ZInQ.Contrib.OneProof.Ms2Calibration (CompanionAddressDataSevenT cEE)
open ZInQ.Manuscript.RC.Ms2Constituents (ModularGaloisLeaves)
open ZInQ.Contrib.OneProof.MsHeegnerStages (BaseZeroLeafGS)

open ZInQ.Contrib.OneProof.Ms2Final
open ZInQ.Manuscript.RC.CalibrationLeaf
open ZInQ.Contrib.OneProof.Ms2Calibration.Blocks (FrobeniusTateTracePrint TateInertiaTrivialPrint)

/-- **The field `rankOne` of `PostLeavesMS2`** from the print, the reading and the two isolated
comparisons. PROVED. -/
theorem ms3_rankOne (k : ℤ) (milne38 : MilneADT_I_3_8_GoodReduction)
    (milne65 : ∀ S t, MilneADT_I_6_5_FixedLevelReading k S (curve t))
    (hC : ∀ S t, KcEmbeddingComparison k S (curve t))
    (hCS : ∀ S t, KcPlaceComparisonS k S (curve t)) : Cal2RankOneInputs k :=
  cal2RankOneInputs_of_comparison k milne38 milne65 hC hCS

section Final

variable {D : ∀ ℓ : ℕ, ℤ → WData ℓ} {kSel : ℕ → ℤ → ℤ} {ℓ : ℕ} {h δ : ℤ}

/-- **The field `hmod` of `PostLeavesMS2`** at its binders, from the per-address inputs
(`cal2ModelLeafCore_of_ms3`). PROVED. -/
theorem ms3_hmod (hℓ : 0 < ℓ)
    (hodd : ¬ ((canonDataK D kSel ℓ h).withChoices h δ).OddEmptyUnit)
    (hS2N : ∀ p : ℕ, p.Prime → p ∣ 2 * newformLevel (Ecurve ℓ) →
      p ∈ ((canonDataK D kSel ℓ h).withChoices h δ).toRCData.S)
    (companion : CompanionLeaf ((canonDataK D kSel ℓ h).withChoices h δ))
    (serre : SerreThm3) (cmj : CMjInteger) (frobTrace : FrobeniusTrace (Ecurve ℓ))
    (milne : MilneADT_I_2_8) (iwasawa : IwasawaGenerators)
    (S : Set (HeightOneSpectrum (𝓞 ↥(quadField (sqrtQbar
      ((canonDataK D kSel ℓ h).withChoices h δ).toRCData.kfin)))))
    (hS6 : ∀ v : HeightOneSpectrum (𝓞 ↥(quadField (sqrtQbar
      ((canonDataK D kSel ℓ h).withChoices h δ).toRCData.kfin))),
      ((6 * ℓ : ℕ) : 𝓞 ↥(quadField (sqrtQbar
        ((canonDataK D kSel ℓ h).withChoices h δ).toRCData.kfin))) ∈ v.asIdeal → v ∈ S)
    (addr : letI := pkg2_elliptic hℓ
      letI := pkg2_full S hS6
      W6hAddrData ((canonDataK D kSel ℓ h).withChoices h δ)
        (companionFactSeven_of_companionLeaf companion hodd) hS2N serre cmj hℓ frobTrace milne
        iwasawa S)
    (hM : ModularNewform) (hadm : Adm ℓ) (Pr : Prints)
    (hTr : FrobeniusTateTracePrint) (hIn : TateInertiaTrivialPrint)
    (hH : ZInQ.Contrib.CloudB3RC53.Hasse.HasseBound)
    (B : CalibrationBookProps) (vL : ℤ) (hvL : 0 ≤ vL) (c : ℕ) (hU : TwistTorsionUniform ℓ c)
    (I : letI := pkg2_elliptic hℓ
      letI := pkg2_full S hS6
      ∀ Co Ce : ℤ, ∀ F : Family,
        ∀ hF : ((canonDataK D kSel ℓ h).withChoices h δ).toRCData.FinalFamilyAt Co Ce F,
        ∀ x : Addr F.b, AnalyticRank (Etw ℓ (F.h x)) 1 →
          AnalyticRank (Etw ℓ (F.h x *
            ((canonDataK D kSel ℓ h).withChoices h δ).toRCData.kfin)) 0 →
          Nonempty (Ms3AddressInputsL
            (w6hPkg (companionFactSeven_of_companionLeaf companion hodd) hS2N serre cmj hℓ
              frobTrace milne iwasawa S addr) B
            (companionFacts_of_companionFactSeven (companionFactSeven_of_companionLeaf companion
                hodd))
            vL (cEE serre cmj hℓ) (cal2_hN hM hadm)
            (w6h_packageMovingTraceBound (cal2_hN hM hadm)) w6h_packagePresentations hℓ hF x)) :
    letI := pkg2_elliptic hℓ
    letI := pkg2_full S hS6
    cal2ModelLeafCore
      (w6hPkg (companionFactSeven_of_companionLeaf companion hodd) hS2N serre cmj hℓ frobTrace
        milne iwasawa S addr)
      (companionFacts_of_companionFactSeven (companionFactSeven_of_companionLeaf companion hodd))
      (cEE serre cmj hℓ) (cal2_hN hM hadm)
      (w6h_packageMovingTraceBound (cal2_hN hM hadm))
      w6h_packagePresentations :=
  letI := pkg2_elliptic hℓ
  letI := pkg2_full S hS6
  cal2ModelLeafCore_of_ms3 hℓ hTr hIn hH Pr B vL hvL c hU I

/-- **The field `hmodC` of `PostLeavesMS3`** (the central leaf of
`restrictedConverseGenuine_of_leavesMS3`) at its binders, from the per-address inputs with the
central primitive model (`cal3ModelLeafCoreC_of_ms3`). PROVED. -/
theorem ms3_hmodC (hℓ : 0 < ℓ)
    (hodd : ¬ ((canonDataK D kSel ℓ h).withChoices h δ).OddEmptyUnit)
    (hS2N : ∀ p : ℕ, p.Prime → p ∣ 2 * newformLevel (Ecurve ℓ) →
      p ∈ ((canonDataK D kSel ℓ h).withChoices h δ).toRCData.S)
    (companion : CompanionLeaf ((canonDataK D kSel ℓ h).withChoices h δ))
    (serre : SerreThm3) (cmj : CMjInteger) (frobTrace : FrobeniusTrace (Ecurve ℓ))
    (milne : MilneADT_I_2_8) (iwasawa : IwasawaGenerators)
    (S : Set (HeightOneSpectrum (𝓞 ↥(quadField (sqrtQbar
      ((canonDataK D kSel ℓ h).withChoices h δ).toRCData.kfin)))))
    (hS6 : ∀ v : HeightOneSpectrum (𝓞 ↥(quadField (sqrtQbar
      ((canonDataK D kSel ℓ h).withChoices h δ).toRCData.kfin))),
      ((6 * ℓ : ℕ) : 𝓞 ↥(quadField (sqrtQbar
        ((canonDataK D kSel ℓ h).withChoices h δ).toRCData.kfin))) ∈ v.asIdeal → v ∈ S)
    (addr : letI := pkg2_elliptic hℓ
      letI := pkg2_full S hS6
      W6hAddrData ((canonDataK D kSel ℓ h).withChoices h δ)
        (companionFactSeven_of_companionLeaf companion hodd) hS2N serre cmj hℓ frobTrace milne
        iwasawa S)
    (hM : ModularNewform) (hadm : Adm ℓ) (Pr : Prints)
    (hTr : FrobeniusTateTracePrint) (hIn : TateInertiaTrivialPrint)
    (hH : ZInQ.Contrib.CloudB3RC53.Hasse.HasseBound)
    (B : CalibrationBookProps) (vL : ℤ) (hvL : 0 ≤ vL) (c : ℕ) (hU : TwistTorsionUniform ℓ c)
    (I : letI := pkg2_elliptic hℓ
      letI := pkg2_full S hS6
      ∀ Co Ce : ℤ, ∀ F : Family,
        ∀ hF : ((canonDataK D kSel ℓ h).withChoices h δ).toRCData.FinalFamilyAt Co Ce F,
        ∀ x : Addr F.b, AnalyticRank (Etw ℓ (F.h x)) 1 →
          AnalyticRank (Etw ℓ (F.h x *
            ((canonDataK D kSel ℓ h).withChoices h δ).toRCData.kfin)) 0 →
          Nonempty (Ms3AddressInputsC
            (w6hPkg (companionFactSeven_of_companionLeaf companion hodd) hS2N serre cmj hℓ
              frobTrace milne iwasawa S addr) B
            (companionFacts_of_companionFactSeven (companionFactSeven_of_companionLeaf companion
                hodd))
            vL (cEE serre cmj hℓ) (cal2_hN hM hadm)
            (w6h_packageMovingTraceBound (cal2_hN hM hadm)) w6h_packagePresentations hℓ hF x)) :
    letI := pkg2_elliptic hℓ
    letI := pkg2_full S hS6
    cal3ModelLeafCoreC
      (w6hPkg (companionFactSeven_of_companionLeaf companion hodd) hS2N serre cmj hℓ frobTrace
        milne iwasawa S addr)
      (companionFacts_of_companionFactSeven (companionFactSeven_of_companionLeaf companion hodd))
      (cEE serre cmj hℓ) (cal2_hN hM hadm)
      (w6h_packageMovingTraceBound (cal2_hN hM hadm))
      w6h_packagePresentations :=
  letI := pkg2_elliptic hℓ
  letI := pkg2_full S hS6
  cal3ModelLeafCoreC_of_ms3 hℓ hTr hIn hH Pr B vL hvL c hU I

end Final

end ZInQ.Contrib.OneProof.Ms3Calibration
