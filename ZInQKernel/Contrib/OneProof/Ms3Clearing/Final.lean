import ZInQKernel.Contrib.OneProof.Ms2Final.Final
import ZInQKernel.Contrib.OneProof.Ms3Clearing.Fixed

/-!
# Theorem 5.3 with the corrected clearing leaf

Manuscript `diophantine_zq.tex`, Theorem 5.3 (tex 2403–2446, 2584–2603), with the clearing of
Lemma 9.7 and Proposition 9.8 (tex 5208–5645).

`restrictedConverseGenuine_of_leavesMS2` takes, at every final datum, the clearing input
`clr : W8aClearingInputsL9 …`, whose field `full` asks `E[2^∞]` to be rational over `K_{S_{r_i}}`
with `S_{r_i}` the places above the moving prime only; that is false (the Weil pairing puts
`μ_{2^n}` in `K(E[2^n])`, ramified above `2`), so the input cannot be supplied. Here the same
assembly is run with the corrected clearing leaf `ClearingLeafS3` (`Ms3Clearing/Fixed.lean`):

* `ms3_w7c_postLeavesT` (PROVED): the construction of `w7c_postLeavesT_of_package` with the
  clearing predicate `ClrLeafS3`;
* `PostLeavesMS3`, `RCLeavesMS3` (definitions, data): the fields of `PostLeavesMS2`,
  `RCLeavesMS2`, with `clr3 : ClearingLeafS3 …` in place of `clr`;
* `PostLeavesMS3.toPostLeavesT` (PROVED), `RCLeavesMS3.toRCLeavesBrT` (definition), as for MS2;
* **`restrictedConverseGenuine_of_leavesMS3`** (PROVED): the generic assembly
  `restrictedConverseGenuine_of_leavesBrT` with `hC := clrLeafS3_target`.

The other fields, their constructions and their proofs are those of `Ms2Final/Final.lean`.

Kinds: definitions and PROVED.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms3Clearing

open ZInQ.Contrib.OneProof.Ms2Final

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
open ZInQ.Manuscript.RC.AddressGenuine (KSplitSeed)
open ZInQ.Manuscript.RC.CalibrationLeaf

/-! ## The post leaves -/

section Post

variable {D : ∀ ℓ : ℕ, ℤ → WData ℓ} {kSel : ℕ → ℤ → ℤ} (hK : KSpec kSel) {ℓ : ℕ} {h δ : ℤ}

/-- **The post leaves of the generic assembly with the corrected clearing leaf** (PROVED): the
construction of `w7c_postLeavesT_of_package` with `clearing : ClearingLeafS3 pkg cE` and the
clearing predicate `ClrLeafS3`. -/
theorem ms3_w7c_postLeavesT [(Ecurve ℓ).IsElliptic] {hℓ : 0 < ℓ}
    {hodd : ¬ ((canonDataK D kSel ℓ h).withChoices h δ).OddEmptyUnit}
    {c : CompanionLeaf ((canonDataK D kSel ℓ h).withChoices h δ)}
    {J : OddStagedInstance ((canonDataK D kSel ℓ h).withChoices h δ)}
    {hJB : supportOfK kSel ℓ h ⊆ J.B} {C₀ : CentralNormalization (Ecurve ℓ)}
    (hWN : PrintsAnalytic.WaldspurgerNonvanishing) (hW : PrintsAnalytic.WaldspurgerCor2)
    (hR : AppE.RamseyAlgebraicModel) (hB : PoleS12.BCDTThmA) (hM : ModularNewform)
    (hC : C₀.Lstar = ((canonDataK D kSel ℓ h).withChoices h δ).Lstar)
    (oddModels : OddDensityModels ((canonDataK D kSel ℓ h).withChoices h δ)
      (canonCoordInputsK D hK hℓ c hodd J hJB).labelData)
    (models : ∀ (hk : ((canonDataK D kSel ℓ h).withChoices h δ).kfin < 0)
      (G : GenuineEvenSource C₀ hk (canonCoordInputsK D hK hℓ c hodd J hJB).T),
        EvenDensityModels ((canonDataK D kSel ℓ h).withChoices h δ)
          (canonCoordInputsK D hK hℓ c hodd J hJB).labelData
          (RevGen (canonCoordInputsK D hK hℓ c hodd J hJB).T G.r))
    (kseed : ∀ (hk : ((canonDataK D kSel ℓ h).withChoices h δ).kfin < 0)
      (G : GenuineEvenSource C₀ hk (canonCoordInputsK D hK hℓ c hodd J hJB).T),
        KSplitSeed ((canonDataK D kSel ℓ h).withChoices h δ)
          (canonCoordInputsK D hK hℓ c hodd J hJB).labelData
          (RevGen (canonCoordInputsK D hK hℓ c hodd J hJB).T G.r))
    (pkg : GenuineSelmerPackageK ((canonDataK D kSel ℓ h).withChoices h δ))
    (hc : CompanionFacts ((canonDataK D kSel ℓ h).withChoices h δ).toRCData) (cE : ℕ)
    (clearing : ClearingLeafS3 pkg cE) (base_zero : BaseZeroLeafGS pkg)
    (prim_regular : PrimRegularG pkg.toGenuineSelmerPackage)
    (calibration : CalibrationLeafGW pkg hc cE) :
    PostLeavesT ClrLeafS3 ((canonDataK D kSel ℓ h).withChoices h δ) :=
  { companion := c
    address := fun _ =>
      addressDensityLeaf_at hWN hW hR hB ZInQ.Contrib.CloudB3RC53.Hasse.hasseConvergence_proved
        (GlueSweep.Ana.levelSupport_of_modularNewform hM)
        (canonCoordInputsK D hK hℓ c hodd J hJB) C₀ hC c hodd oddModels
        (fun hk G => ⟨models hk G, kseed hk G⟩)
    calibration := calibration.toH
    common_coordinate_sr := pkg.toGenuineSelmerPackage.toGenuineSR
    prim_regular := prim_regular.toHPK
    clearing := ⟨inferInstance, pkg, cE, clearing⟩
    base_zero := base_zero.toText }

/-- **The post leaves with every proved discharge wired in**, at the binders of
`PostLeavesMSGS`, the support condition `hS` of its consumer and the modular Galois leaves
`mgl`. The fields `elliptic`, `full`, `oddModels`, `models`, `seeds`, `prim_regular`, `base_zero`,
`clearing` and `calibration` of `PostLeavesMSGS` are replaced by the inputs of their adapters,
over the package `w6hPkg`; `full` by the condition `hS6` that the support contains the places
above `6ℓ`; `c_E` is the constant `cEE`. The closed statements `serre`, `cmj`, `milne`,
`iwasawa`, the print bundles and `mgl` are parameters (taken once in `RCLeavesMS2`).
Kind: definition (data). -/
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
    (riPrints : RIPrints) :
    Type 1 where
  /-- the inputs of the even constituent model at one place, for every genuine even source
  (`w7c_models`, from the modular Galois leaves) -/
  even : ∀ (hk : ((canonDataK D kSel ℓ h).withChoices h δ).kfin < 0)
    (G : GenuineEvenSource C₀ hk (canonCoordInputsK D hK hℓ companion hodd J hJB).T),
    W7cEvenInputs (canonCoordInputsK D hK hℓ companion hodd J hJB).labelData G
      (even2_m₂_primeFactors (canonCoordInputsK D hK hℓ companion hodd J hJB))
      (even2_hlow (canonCoordInputsK D hK hℓ companion hodd J hJB) A hkA hS hk G)
  /-- the half-integral blocks at the fresh `K`-split primes, for every genuine even source
  (`w7c_kSplitSeed`) -/
  half : ∀ (hk : ((canonDataK D kSel ℓ h).withChoices h δ).kfin < 0)
    (G : GenuineEvenSource C₀ hk (canonCoordInputsK D hK hℓ companion hodd J hJB).T),
    W7cHalfBlocks (canonCoordInputsK D hK hℓ companion hodd J hJB).labelData G
  /-- Frobenius traces of `E_ℓ` -/
  frobTrace : FrobeniusTrace (Ecurve ℓ)
  /-- the support of the coefficient datum (tex 2747–2781) -/
  S : Set (HeightOneSpectrum (𝓞 ↥(quadField (sqrtQbar
    ((canonDataK D kSel ℓ h).withChoices h δ).toRCData.kfin))))
  /-- the support contains the places above `6ℓ` (gives `full`, `pkg2_full`) -/
  hS6 : ∀ v : HeightOneSpectrum (𝓞 ↥(quadField (sqrtQbar
    ((canonDataK D kSel ℓ h).withChoices h δ).toRCData.kfin))),
    ((6 * ℓ : ℕ) : 𝓞 ↥(quadField (sqrtQbar
      ((canonDataK D kSel ℓ h).withChoices h δ).toRCData.kfin))) ∈ v.asIdeal → v ∈ S
  /-- the address packages over the derived coefficient datum, ultrafilter and the bounded
  moving character over the companion `w6hFamΨ` -/
  addr : letI := pkg2_elliptic hℓ
    letI := pkg2_full S hS6
    W6hAddrData ((canonDataK D kSel ℓ h).withChoices h δ)
      (companionFactSeven_of_companionLeaf companion hodd) hS2N serre cmj hℓ frobTrace milne
      iwasawa S
  /-- the corrected clearing leaf at `c_E = cEE`: the stage Frobenius over supports where
  `E[2^∞]` is rational, the retained source as data and no budget (`ClearingLeafS3`) -/
  clr3 : letI := pkg2_elliptic hℓ
    letI := pkg2_full S hS6
    ClearingLeafS3
      (w6hPkg (companionFactSeven_of_companionLeaf companion hodd) hS2N serre cmj hℓ frobTrace
        milne iwasawa S addr)
      (cEE serre cmj hℓ)
  /-- the base-zero inputs at every final family: the Heegner-stage route with the Lemma 8.8
  fields from the repaired central fibre (`W6hBaseZeroInputs.toLeaf`; `InputsOverCompanion`
  PROVED for this package) -/
  rep : letI := pkg2_elliptic hℓ
    letI := pkg2_full S hS6
    SelmerCorankOneOverK ℓ ((canonDataK D kSel ℓ h).withChoices h δ).toRCData.kfin →
      AnalyticRank (Etw ℓ ((canonDataK D kSel ℓ h).withChoices h δ).toRCData.kfin) 0 →
      ∀ Co Ce : ℤ, ∀ F : Family,
        ∀ hF : ((canonDataK D kSel ℓ h).withChoices h δ).toRCData.FinalFamilyAt Co Ce F,
          Nonempty (W6hInputsRep
            (w6hPkg (companionFactSeven_of_companionLeaf companion hodd) hS2N serre cmj hℓ
              frobTrace milne iwasawa S addr) hF
            (companionFactSeven_of_companionLeaf companion hodd)
            (w6h_inputsOverCompanion Co Ce F hF))
  /-- built switching configurations at the switch primes
  (`switchPrimesRegular_of_builtSwitchConfigs`, then `pkg2_prim_regular_of_switchPrimesRegular`) -/
  sw : letI := pkg2_elliptic hℓ
    letI := pkg2_full S hS6
    Ms2Switches.BuiltSwitchConfigs (GenuineSelmerPackageK.toGenuineSelmerPackage
      (w6hPkg (companionFactSeven_of_companionLeaf companion hodd) hS2N serre cmj hℓ frobTrace
        milne iwasawa S addr))
  /-- the statements behind `rank_one` over `ℚ(√k)` (`cal2_leafGW_of_core`) -/
  rankOne : Cal2RankOneInputs ((canonDataK D kSel ℓ h).withChoices h δ).toRCData.kfin
  /-- the calibration models with the moving data from the package, at the two PROVED package
  statements (`packageMovingTraceBound_of_companionSevenT`,
  `packagePresentations_of_companionSevenT`) -/
  hmod : letI := pkg2_elliptic hℓ
    letI := pkg2_full S hS6
    cal2ModelLeafCore
      (w6hPkg (companionFactSeven_of_companionLeaf companion hodd) hS2N serre cmj hℓ frobTrace
        milne iwasawa S addr)
      (companionFacts_of_companionFactSeven (companionFactSeven_of_companionLeaf companion hodd))
      (cEE serre cmj hℓ) (cal2_hN hM hadm)
      (w6h_packageMovingTraceBound (cal2_hN hM hadm))
      w6h_packagePresentations

/-- **The post leaves of the generic assembly from `PostLeavesMS3`** (PROVED):
`w7c_postLeavesT_of_package` at the package `w6hPkg` (bounded moving character over the
companion) with `c_E = cEE`; the even models
by `w7c_models`, the `K`-split seed by `w7c_kSplitSeed`; the clearing by `w8a_clearingInputs_L9`
and `pkg2_clearing`; base zero by `W6hBaseZeroInputs.toLeaf`; the regularity by
`switchPrimesRegular_of_builtSwitchConfigs`; the calibration by `cal2_leafGW_of_core` with the
two package statements PROVED. -/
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
    {riPrints : RIPrints}
    (p : PostLeavesMS3 hK mgl hℓ hodd hS2N companion J hJB A hkA hS hM hadm Pr serre cmj milne
      iwasawa hMW riPrints)
    (oddModels : OddDensityModels ((canonDataK D kSel ℓ h).withChoices h δ)
      (canonCoordInputsK D hK hℓ companion hodd J hJB).labelData)
    (hWN : PrintsAnalytic.WaldspurgerNonvanishing) (hW : PrintsAnalytic.WaldspurgerCor2)
    (hR : AppE.RamseyAlgebraicModel) (hB : PoleS12.BCDTThmA)
    (hC : C₀.Lstar = ((canonDataK D kSel ℓ h).withChoices h δ).Lstar) :
    PostLeavesT ClrLeafS3 ((canonDataK D kSel ℓ h).withChoices h δ) :=
  letI := pkg2_elliptic hℓ
  letI := pkg2_full p.S p.hS6
  ms3_w7c_postLeavesT hK hWN hW hR hB hM hC oddModels
    (w7c_models hK mgl hℓ hodd companion J hJB A hkA hS p.even)
    (w7c_kSplitSeed hK mgl hℓ hodd companion J hJB A hkA hS p.half)
    (w6hPkg (companionFactSeven_of_companionLeaf companion hodd) hS2N serre cmj hℓ p.frobTrace
      milne iwasawa p.S p.addr)
    (companionFacts_of_companionFactSeven (companionFactSeven_of_companionLeaf companion hodd))
    (cEE serre cmj hℓ)
    p.clr3
    (W6hBaseZeroInputs.toLeaf ⟨w6h_inputsOverCompanion, p.rep⟩)
    (pkg2_prim_regular_of_switchPrimesRegular _
      (Ms2Switches.switchPrimesRegular_of_builtSwitchConfigs p.sw))
    (cal2_leafGW_of_core _ _ _ hM hadm Pr p.rankOne
      (w6h_packageMovingTraceBound (cal2_hN hM hadm)) w6h_packagePresentations hMW p.hmod)


end Post

/-! ## The leaves -/

/-- **The leaves of Theorem 5.3 with every proved discharge wired in**, over the base data
`fun ℓ h => withTheta (D₀ ℓ h) (Θ ℓ h).rep` (the theta coefficient bound by the stage setups):

* the printed statements taken once: Hoffstein–Luo, the closed statements `serre`, `cmj`,
  `milne`, `iwasawa`, Mordell–Weil, the retained-model prints, the modular Galois leaves (whose
  Carayol field also feeds the source table), the Miyake and Casselman statements;
* the inputs of the genuine Appendix E chain `appE`;
* the odd side: the theta-side leaves with constructed rows `rows` and the condition `hB` on the
  stage setups;
* the pre side: the partition bridge and the stagewise (3.5) inputs;
* at every final datum: `PostLeavesMS3` and the reduced App F inputs `W4OAppF` of the odd
  models.

Kind: definition (data). -/
structure RCLeavesMS3 (P : Prints) (hWN : PrintsAnalytic.WaldspurgerNonvanishing)
    (hW : PrintsAnalytic.WaldspurgerCor2) (hR : AppE.RamseyAlgebraicModel)
    (shim : ZInQ.Contrib.RC53Assist.NewformGlueG0.Descent.Shimura1973EmbeddedEigenforms)
    (car : ZInQ.Contrib.RC53Assist.NewformGlueG0.Descent.Carayol1986RationalNewformEulerFactors)
    (fal : ZInQ.Contrib.RC53Assist.NewformGlueG0.Descent.Faltings1983EulerFactorRigidityQ)
    (D₀ : ∀ ℓ : ℕ, ℤ → WData ℓ) (C₀ : ∀ ℓ : ℕ, CentralNormalization (Ecurve ℓ))
    (T : ℕ → ℤ → Finset ℕ) (Θ : ∀ ℓ : ℕ, ∀ h : ℤ, ThetaSetup ((dataM D₀ C₀ T ℓ h).withHstar h)) :
    Type 1 where
  /-- PRINT: Hoffstein–Luo -/
  hlPrint : PrintsAnalytic.HoffsteinLuoTheorem
  /-- PRINT: Serre's Theorem 3 -/
  serre : SerreThm3
  /-- PRINT: integrality of CM `j`-invariants -/
  cmj : CMjInteger
  /-- PRINT (paraphrased): Milne, ADT I.2.8 -/
  milne : MilneADT_I_2_8
  /-- GLUE: Iwasawa 1955 -/
  iwasawa : IwasawaGenerators
  /-- PRINT: Mordell–Weil over number fields -/
  hMW : MordellWeilNumberFieldPrint
  /-- PRINT: the Milne and Silverman statements of the retained models (Lemma 9.1) -/
  riPrints : RIPrints
  /-- PRINT (and standard infrastructure): the modular Galois representations of the constituent
  models (`ModularGaloisLeaves`) -/
  mgl : ModularGaloisLeaves
  /-- PRINT: Miyake, Theorem 4.6.17 -/
  miyake : MiyakeThm4617
  /-- PRINT: Casselman's oldspace statement for principal series -/
  oldspacePS : CasselmanOldspacePS
  /-- the inputs of the genuine Appendix E chain at the level `N₀ ℓ` (gives (3.2) and `h9`,
  `w8a_scalar32`; the level is nonzero by `ms2_level`) -/
  appE : ∀ (ℓ : ℕ) (hadm : Adm ℓ),
    @ZInQ.Manuscript.Ms2AppE.AppEGenuineInputs (Ecurve ℓ) (pre2_isElliptic hadm)
      (EvenUpperText.N₀ ℓ) (ms2_level P ℓ hadm) (C₀ ℓ)
  /-- the theta-side leaves with constructed rows at every genus partner -/
  rows : ∀ ℓ : ℕ, ∀ hadm : Adm ℓ, SelmerCorankOne (Ecurve ℓ) → ∀ h : ℤ, IsGenusPartner ℓ h →
    Ms2OddRowLeaves P (modularNewform_of_fields P shim car fal) hadm (Θ ℓ h)
  /-- the fixed support lies in the exclusion of the stage setups -/
  hB : ∀ (ℓ : ℕ) (_ : Adm ℓ) (_ : SelmerCorankOne (Ecurve ℓ)) (h : ℤ) (_ : IsGenusPartner ℓ h),
    supportOfK (kSelection C₀ T) ℓ h ⊆ (Θ ℓ h).s.B
  /-- the partition bridge at the canonical pre data (`pre2Gap_partition`) -/
  partition : ∀ (ℓ : ℕ) (hadm : Adm ℓ) (h : ℤ), IsGenusPartner ℓ h →
    pre2Gap_partition ((dataM (fun ℓ h => withTheta (D₀ ℓ h) (Θ ℓ h).rep) C₀ T ℓ h).withHstar h)
      (pre2_supportSpec (fun ℓ h => withTheta (D₀ ℓ h) (Θ ℓ h).rep) C₀ T hadm.1 h)
  /-- the stagewise (3.5) inputs with the package from Lemma 9.1 and the central comparison on the
  repaired route, at every genus partner (`w8a_eq35Inputs`) -/
  eq35 : ∀ (ℓ : ℕ) (hadm : Adm ℓ), SelmerCorankOne (Ecurve ℓ) → ∀ h : ℤ, IsGenusPartner ℓ h →
    @W8aEq35Inputs ℓ (pre2_isElliptic hadm)
      ((dataM (fun ℓ h => withTheta (D₀ ℓ h) (Θ ℓ h).rep) C₀ T ℓ h).withHstar h)
  /-- the post leaves and the App F inputs of the odd models at every final datum -/
  post : ∀ (ℓ : ℕ) (hadm : Adm ℓ) (hSel : SelmerCorankOne (Ecurve ℓ)) (h : ℤ)
    (hG : IsGenusPartner ℓ h) (δ : ℤ),
    IsLeast (dataM (fun ℓ h => withTheta (D₀ ℓ h) (Θ ℓ h).rep) C₀ T ℓ h).depthSet δ →
    ∀ (hodd : ¬ ((dataM (fun ℓ h => withTheta (D₀ ℓ h) (Θ ℓ h).rep) C₀ T ℓ h).withChoices h
        δ).OddEmptyUnit) (hℓ : 0 < ℓ)
      (hS2N : ∀ p : ℕ, p.Prime → p ∣ 2 * newformLevel (Ecurve ℓ) →
        p ∈ ((dataM (fun ℓ h => withTheta (D₀ ℓ h) (Θ ℓ h).rep) C₀ T ℓ h).withChoices h
          δ).toRCData.S)
      (c : CompanionLeaf
        ((dataM (fun ℓ h => withTheta (D₀ ℓ h) (Θ ℓ h).rep) C₀ T ℓ h).withChoices h δ))
      (hA : Nonempty (Selection (C₀ ℓ) (oldSupport ℓ) (T ℓ h) h))
      (hkA : ((dataM (fun ℓ h => withTheta (D₀ ℓ h) (Θ ℓ h).rep) C₀ T ℓ h).withChoices h
        δ).kfin = (Classical.choice hA).k)
      (hS : finalSupport ℓ (oldSupport ℓ) (T ℓ h) h (Classical.choice hA).k ⊆
        supportOfK (kSelection C₀ T) ℓ h),
      Nonempty (PostLeavesMS3 (kSpecM P C₀ T) mgl hℓ hodd hS2N c
        (oddStagedWithChoices δ (odd2_odd P (modularNewform_of_fields P shim car fal) shim car
          fal D₀ C₀ T Θ (fun ℓ hadm hSel h hG => (rows ℓ hadm hSel h hG).toOdd2Leaves) ℓ hadm hSel h
          hG))
        (odd2_odd_B P (modularNewform_of_fields P shim car fal) shim car fal D₀ C₀ T Θ
          (fun ℓ hadm hSel h hG => (rows ℓ hadm hSel h hG).toOdd2Leaves) hB ℓ
          hadm hSel h hG)
        (Classical.choice hA) hkA hS (modularNewform_of_fields P shim car fal) hadm P serre cmj
        milne iwasawa hMW riPrints) ∧
      Nonempty (W4OAppF (P := P) (hM := modularNewform_of_fields P shim car fal) (shim := shim)
        (car := car) (fal := fal) (D₀ := D₀) (C₀ := C₀) (T := T) (Θ := Θ)
        (kSpecM P C₀ T) (fun ℓ hadm hSel h hG => (rows ℓ hadm hSel h hG).toOdd2Leaves) hB hadm
        hSel hG hodd hℓ c)

variable {P : Prints} {hWN : PrintsAnalytic.WaldspurgerNonvanishing}
  {hW : PrintsAnalytic.WaldspurgerCor2} {hR : AppE.RamseyAlgebraicModel}
  {shim : ZInQ.Contrib.RC53Assist.NewformGlueG0.Descent.Shimura1973EmbeddedEigenforms}
  {car : ZInQ.Contrib.RC53Assist.NewformGlueG0.Descent.Carayol1986RationalNewformEulerFactors}
  {fal : ZInQ.Contrib.RC53Assist.NewformGlueG0.Descent.Faltings1983EulerFactorRigidityQ}
  {D₀ : ∀ ℓ : ℕ, ℤ → WData ℓ} {C₀ : ∀ ℓ : ℕ, CentralNormalization (Ecurve ℓ)}
  {T : ℕ → ℤ → Finset ℕ} {Θ : ∀ ℓ : ℕ, ∀ h : ℤ, ThetaSetup ((dataM D₀ C₀ T ℓ h).withHstar h)}

/-- (3.2) at the fixed level from the genuine Appendix E chain (PROVED, `w8a_scalar32`). -/
theorem RCLeavesMS3.scalar32 (L : RCLeavesMS3 P hWN hW hR shim car fal D₀ C₀ T Θ) :
    ∀ ℓ : ℕ, Adm ℓ → Even.EvenScalar32 (Ecurve ℓ) (EvenUpperText.N₀ ℓ) (C₀ ℓ) :=
  w8a_scalar32 (ms2_level P) L.appE

/-- The theta-side leaves of `Odd2Leaves` from the constructed rows (definition). -/
def RCLeavesMS3.X (L : RCLeavesMS3 P hWN hW hR shim car fal D₀ C₀ T Θ) :
    ∀ ℓ : ℕ, ∀ hadm : Adm ℓ, SelmerCorankOne (Ecurve ℓ) → ∀ h : ℤ, IsGenusPartner ℓ h →
      Odd2Leaves P (modularNewform_of_fields P shim car fal) hadm.1 (Θ ℓ h) :=
  fun ℓ hadm hSel h hG => (L.rows ℓ hadm hSel h hG).toOdd2Leaves

/-- The inputs of the auxiliary factor and the even upper estimate (definition): the closed
statements taken once, (3.2) from `RCLeavesMS3.scalar32`. -/
def RCLeavesMS3.auxEven (L : RCLeavesMS3 P hWN hW hR shim car fal D₀ C₀ T Θ) :
    W2fInputs (fun ℓ h => withTheta (D₀ ℓ h) (Θ ℓ h).rep) C₀ T where
  prints := P
  modular := modularNewform_of_fields P shim car fal
  waldNV := hWN
  waldCor := hW
  ramsey := hR
  scalar32 := L.scalar32
  joint := L.mgl.carayol
  miyake := L.miyake
  oldspacePS := L.oldspacePS
  partition := L.partition

/-- **The leaves of the generic assembly from `RCLeavesMS3`** (definition): the construction of
`rcLeavesBrT_of_leavesMSGS` (in `MsRetarget.FinalGS`) over the base data
`fun ℓ h => withTheta (D₀ ℓ h) (Θ ℓ h).rep`; `pre` by `w2f_pre` with `w8a_eq35Inputs`, `odd_staged`
by `odd2_odd`, the post leaves by `PostLeavesMS3.toPostLeavesT` with the odd models from
`w4o_appF`; the companion leaf, `hS2N`, the selection and the support condition as there. -/
def RCLeavesMS3.toRCLeavesBrT (L : RCLeavesMS3 P hWN hW hR shim car fal D₀ C₀ T Θ)
    (hBFH : Nonvanishing.BFHNonvanishing)
    (hTa : ∀ ℓ : ℕ, ∀ h : ℤ, T ℓ h ⊆ avoidSet ℓ h) :
    RCLeavesBrT Eq35LeafS (fun _ W => PostLeavesT ClrLeafS3 W) where
  hlPrint := L.hlPrint
  shimuraEmbeddings := shim
  carayolEulerFactors := car
  faltingsRigidity := fal
  data := dataM (fun ℓ h => withTheta (D₀ ℓ h) (Θ ℓ h).rep) C₀ T
  pre ℓ hadm hSel h hG :=
    { stage_support := stageSupport_canonDataK
        (pinLstar (fun ℓ h => withTheta (D₀ ℓ h) (Θ ℓ h).rep) C₀) (kSpecM P C₀ T) ℓ h
      aux_factor := (w2f_pre L.auxEven (fun ℓ hadm hSel h hG =>
        @w8a_eq35Inputs ℓ (pre2_isElliptic hadm) _ (L.eq35 ℓ hadm hSel h hG)) ℓ hadm hSel h
          hG).aux_factor
      even_upper := (w2f_pre L.auxEven (fun ℓ hadm hSel h hG =>
        @w8a_eq35Inputs ℓ (pre2_isElliptic hadm) _ (L.eq35 ℓ hadm hSel h hG)) ℓ hadm hSel h
          hG).even_upper
      odd_staged := ⟨odd2_odd P (modularNewform_of_fields P shim car fal) shim car fal D₀ C₀ T Θ
        L.X ℓ hadm hSel h hG⟩
      eq35 := (w2f_pre L.auxEven (fun ℓ hadm hSel h hG =>
        @w8a_eq35Inputs ℓ (pre2_isElliptic hadm) _ (L.eq35 ℓ hadm hSel h hG)) ℓ hadm hSel h
          hG).eq35 }
  post ℓ hadm hSel h hG δ hδ hU := by
    have hM := modularNewform_of_fields P shim car fal
    have c : CompanionLeaf
        ((dataM (fun ℓ h => withTheta (D₀ ℓ h) (Θ ℓ h).rep) C₀ T ℓ h).withChoices h δ) :=
      companionLeaf_canonDataK (pinLstar (fun ℓ h => withTheta (D₀ ℓ h) (Θ ℓ h).rep) C₀)
        (kSpecM P C₀ T)
        (Nonvanishing.FromRC8.hoffsteinLuo_of_curve
          (TwistDictionary.hoffsteinLuoCurve_of_print L.hlPrint hM
            ZInQ.Contrib.CloudB3RC53.Hasse.hasseConvergence_proved))
        (Nonvanishing.FromRC8.bfhTwistSign_of_curve
          (TwistDictionary.twistedRootNumberCurve_of_print
            PrintsAnalytic.twistedFunctionalEquation_proved hM
            ZInQ.Contrib.CloudB3RC53.Hasse.hasseConvergence_proved)
          (GlueSweep.Ana.levelSupport_of_modularNewform hM))
        P.bcdt
        (fun _ hA => PrintsAnalytic.exists_rootNumber hM
          ZInQ.Contrib.CloudB3RC53.Hasse.hasseConvergence_proved hA)
        hadm.1 (rootNumberNode_proof P ℓ hadm hSel) hG
        ⟨odd2_odd P hM shim car fal D₀ C₀ T Θ L.X ℓ hadm hSel h hG⟩ δ
    have hS2N : ∀ p : ℕ, p.Prime → p ∣ 2 * newformLevel (Ecurve ℓ) →
        p ∈ ((dataM (fun ℓ h => withTheta (D₀ ℓ h) (Θ ℓ h).rep) C₀ T ℓ h).withChoices h
          δ).toRCData.S :=
      hS2N_of_avoidSet_subset P.bcdt hadm.1 (avoidSet_subset_supportOfK (kSelection C₀ T) ℓ h)
    obtain ⟨hA, hkS, -⟩ := exists_selection_kSelection (C₀ := C₀) (T := T) (h := h) hadm.1
      (rootNumberNode_proof P ℓ hadm hSel) hM
      ZInQ.Contrib.CloudB3RC53.Hasse.hasseConvergence_proved hBFH hWN hW hR
      (pre2_h9 P L.scalar32 ℓ hadm) (fun p hp => avoidSet_prime p (hTa ℓ h hp))
    obtain ⟨⟨p⟩, ⟨o⟩⟩ := L.post ℓ hadm hSel h hG δ hδ hU hadm.1 hS2N c hA hkS
      (finalSupport_subset_supportOfK (hTa ℓ h) _ hkS)
    exact p.toPostLeavesT (kSpecM P C₀ T) (w4o_appF hδ o).oddModels hWN hW hR P.bcdt rfl

/-- **Theorem 5.3 with every proved discharge wired in** (PROVED): the generic assembly
`restrictedConverseGenuine_of_leavesBrT` (as in `restrictedConverseGenuine_of_leavesMSGS`) at
`RCLeavesMS3.toRCLeavesBrT`, over the base data whose theta coefficient is bound by `Θ`. -/
theorem restrictedConverseGenuine_of_leavesMS3 (P : Prints)
    (hBFH : Nonvanishing.BFHNonvanishing)
    (hWN : PrintsAnalytic.WaldspurgerNonvanishing) (hW : PrintsAnalytic.WaldspurgerCor2)
    (hR : AppE.RamseyAlgebraicModel)
    (shim : ZInQ.Contrib.RC53Assist.NewformGlueG0.Descent.Shimura1973EmbeddedEigenforms)
    (car : ZInQ.Contrib.RC53Assist.NewformGlueG0.Descent.Carayol1986RationalNewformEulerFactors)
    (fal : ZInQ.Contrib.RC53Assist.NewformGlueG0.Descent.Faltings1983EulerFactorRigidityQ)
    (D₀ : ∀ ℓ : ℕ, ℤ → WData ℓ) (C₀ : ∀ ℓ : ℕ, CentralNormalization (Ecurve ℓ))
    (T : ℕ → ℤ → Finset ℕ) (Θ : ∀ ℓ : ℕ, ∀ h : ℤ, ThetaSetup ((dataM D₀ C₀ T ℓ h).withHstar h))
    (hTa : ∀ ℓ : ℕ, ∀ h : ℤ, T ℓ h ⊆ avoidSet ℓ h)
    (L : RCLeavesMS3 P hWN hW hR shim car fal D₀ C₀ T Θ) : RestrictedConverseGenuine :=
  restrictedConverseGenuine_of_leavesBrT P (L.toRCLeavesBrT hBFH hTa)
    (fun _ _ h => h.toTarget) (fun ℓ W h h1 => clrLeafS3_target ℓ W h h1) (fun _ _ h => h)

end ZInQ.Contrib.OneProof.Ms3Clearing

