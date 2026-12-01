import ZInQKernel.Contrib.OneProof.Ms2Final.EvenPacket
import ZInQKernel.Contrib.OneProof.Ms2Final.Cal
import ZInQKernel.Contrib.OneProof.Ms2Final.Pkg
import ZInQKernel.Contrib.OneProof.Ms2Calibration.PackageT

/-!
# The post leaves over the package with the bounded moving character

Manuscript `diophantine_zq.tex`, Theorem 5.3 (tex 2403–2446, 2584–2603), with the moving
character of Proposition `ex:arith-moving-character` (tex 3500–3702) and its use in
Proposition `ex:arith-central-calibration` (tex 3987–4141).

The post leaves `PostLeavesMSGS` (in `MsRetarget.FinalGS`) are pinned to the package
`genuineSelmerPackageK_of_companionSeven`, whose family characters are a choice made with
`B = 0`; the two package statements `PackageMovingTraceBound`, `PackagePresentations` of the
calibration cannot be read off it, and that package is not identified with the package
`genuineSelmerPackageK_of_companionSevenT` over the bounded character (the characters are two
unrelated choices, and the address data live over the respective characters). The target of the
post leaves, `PostLeavesT ClrLeafS W`, does not mention any package. So the post leaves are
restated over the bounded package, where both package statements are PROVED
(`packageMovingTraceBound_of_companionSevenT`, `packagePresentations_of_companionSevenT`):

* `w3t_postLeavesT_of_package` (PROVED): `PostLeavesT ClrLeafS W` from the address inputs and
  the four package leaves over an arbitrary pinned package (the argument of
  `PostLeavesMSGS.toPostLeavesT`, which uses the package only through its leaves);
* `w3tPkg` (abbreviation): the package over the bounded character at the final binders;
* `W3TPostLeaves` (definition, data): the fields of `PostLeavesMS2` over `w3tPkg`, with
  `c_E = cEE` (`c_E = 16 d + 21`, tex 3509–3511) and without the two package statements;
* **`W3TPostLeaves.toPostLeavesT`** (PROVED);
* `W3TRCLeaves` (definition, data), `w3t_rcLeavesBrT` (definition): the leaves of the generic
  assembly with the post leaves `W3TPostLeaves` and the odd density models;
* **`w3t_restrictedConverseGenuine`** (PROVED): `restrictedConverseGenuine_of_leavesBrT` at
  `w3t_rcLeavesBrT`.

Kinds: definitions and PROVED.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms2Final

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
open ZInQ.Contrib.OneProof.MsHeegnerStages (BaseZeroLeafGS)
open ZInQ.Manuscript.RC.Limits (MilneADT_I_2_8)
open ZInQ.Manuscript.RC.Local (IwasawaGenerators)
open ZInQ.Manuscript.RC.LambdaCoef (HasFullTwoTorsion)
open ZInQ.Manuscript.RC.Wiring.KernelFields
open ZInQ.Manuscript.RC.AddressGenuine (OddDensityModels EvenDensityModels)
open ZInQ.Manuscript.RC.KSplitSeedDischarge (SeedInputs)
open ZInQ.Manuscript.RC.CompanionUnit (Selection finalSupport)
open ZInQ.Manuscript.RC.Even (CentralNormalization EvenLowerBound)
open ZInQ.Manuscript.RC.EvenReading (GenuineEvenSource RevGen)
open ZInQ.Manuscript.RC.PrintsAnalytic (ModularNewform)
open ZInQ.Manuscript.RC.CalibrationLeaf
open ZInQ.Contrib.OneProof.MsProp96 (SwitchPrimesRegular)
open ZInQ.Contrib.RC53Assist.DiskOrders (MordellWeilNumberFieldPrint)
open ZInQ.Contrib.OneProof.Ms2Calibration (CompanionAddressDataSevenT
  genuineSelmerPackageK_of_companionSevenT cEE packageMovingTraceBound_of_companionSevenT
  packagePresentations_of_companionSevenT)

/-! ## The post leaves over any pinned package -/

section Post

variable {D : ∀ ℓ : ℕ, ℤ → WData ℓ} {kSel : ℕ → ℤ → ℤ} (hK : KSpec kSel) {ℓ : ℕ} {h δ : ℤ}

/-- **The post leaves of the generic assembly from leaves over an arbitrary pinned package**
(tex 2403–2446): the argument of `PostLeavesMSGS.toPostLeavesT`, which uses the package only
through the clearing, base-zero, regularity and calibration leaves over it and its common
coordinate statement `toGenuineSR`. Kind: PROVED. -/
theorem w3t_postLeavesT_of_package [(Ecurve ℓ).IsElliptic] {hℓ : 0 < ℓ}
    {hodd : ¬ ((canonDataK D kSel ℓ h).withChoices h δ).OddEmptyUnit}
    {c : CompanionLeaf ((canonDataK D kSel ℓ h).withChoices h δ)}
    {J : OddStagedInstance ((canonDataK D kSel ℓ h).withChoices h δ)}
    {hJB : supportOfK kSel ℓ h ⊆ J.B} {C₀ : CentralNormalization (Ecurve ℓ)}
    {Sold Tr : Finset ℕ} {hstar : ℤ} {A : Selection C₀ Sold Tr hstar}
    {hkA : ((canonDataK D kSel ℓ h).withChoices h δ).kfin = A.k}
    (hWN : PrintsAnalytic.WaldspurgerNonvanishing) (hW : PrintsAnalytic.WaldspurgerCor2)
    (hR : AppE.RamseyAlgebraicModel) (hB : PoleS12.BCDTThmA) (hM : ModularNewform)
    (hC : C₀.Lstar = ((canonDataK D kSel ℓ h).withChoices h δ).Lstar)
    (hS : finalSupport ℓ Sold Tr hstar A.k ⊆ supportOfK kSel ℓ h)
    (oddModels : OddDensityModels ((canonDataK D kSel ℓ h).withChoices h δ)
      (canonCoordInputsK D hK hℓ c hodd J hJB).labelData)
    (Bp : ℕ)
    (models : ∀ (hk : ((canonDataK D kSel ℓ h).withChoices h δ).kfin < 0)
      (G : GenuineEvenSource C₀ hk (canonCoordInputsK D hK hℓ c hodd J hJB).T),
        EvenDensityModels ((canonDataK D kSel ℓ h).withChoices h δ)
          (canonCoordInputsK D hK hℓ c hodd J hJB).labelData
          (RevGen (canonCoordInputsK D hK hℓ c hodd J hJB).T G.r))
    (seeds : ∀ (hk : ((canonDataK D kSel ℓ h).withChoices h δ).kfin < 0)
      (G : GenuineEvenSource C₀ hk (canonCoordInputsK D hK hℓ c hodd J hJB).T),
        Nonempty (SeedInputs (canonCoordInputsK D hK hℓ c hodd J hJB).labelData G Bp))
    (pkg : GenuineSelmerPackageK ((canonDataK D kSel ℓ h).withChoices h δ))
    (hc : CompanionFacts ((canonDataK D kSel ℓ h).withChoices h δ).toRCData) (cE : ℕ)
    (clearing : ClearingLeafS pkg cE) (base_zero : BaseZeroLeafGS pkg)
    (prim_regular : PrimRegularG pkg.toGenuineSelmerPackage)
    (calibration : CalibrationLeafGW pkg hc cE) :
    PostLeavesT ClrLeafS ((canonDataK D kSel ℓ h).withChoices h δ) :=
  { companion := c
    address := fun _ =>
      addressDensityLeaf_at hWN hW hR hB ZInQ.Contrib.CloudB3RC53.Hasse.hasseConvergence_proved
        (GlueSweep.Ana.levelSupport_of_modularNewform hM)
        (canonCoordInputsK D hK hℓ c hodd J hJB) C₀ hC c hodd oddModels
        (fun hk G => ⟨models hk G,
          kSplitSeed_at_selection (canonCoordInputsK D hK hℓ c hodd J hJB) A hkA hS G
            (seeds hk G).some⟩)
    calibration := calibration.toH
    common_coordinate_sr := pkg.toGenuineSelmerPackage.toGenuineSR
    prim_regular := prim_regular.toHPK
    clearing := ⟨inferInstance, pkg, cE, clearing⟩
    base_zero := base_zero.toText }

/-! ## The package over the bounded character -/

/-- **The package over the bounded moving character at the final binders**:
`genuineSelmerPackageK_of_companionSevenT` at the seven conjuncts of the companion leaf.
Kind: abbreviation. -/
abbrev w3tPkg [(Ecurve ℓ).IsElliptic] (hℓ : 0 < ℓ)
    (hodd : ¬ ((canonDataK D kSel ℓ h).withChoices h δ).OddEmptyUnit)
    (hS2N : ∀ p : ℕ, p.Prime → p ∣ 2 * newformLevel (Ecurve ℓ) →
      p ∈ ((canonDataK D kSel ℓ h).withChoices h δ).toRCData.S)
    (companion : CompanionLeaf ((canonDataK D kSel ℓ h).withChoices h δ))
    (serre : SerreThm3) (cmj : CMjInteger) (frobTrace : FrobeniusTrace (Ecurve ℓ))
    (milne : MilneADT_I_2_8) (iwasawa : IwasawaGenerators)
    (S : Set (HeightOneSpectrum (𝓞 ↥(quadField (sqrtQbar
      ((canonDataK D kSel ℓ h).withChoices h δ).toRCData.kfin)))))
    [HasFullTwoTorsion ↥(quadField (sqrtQbar
      ((canonDataK D kSel ℓ h).withChoices h δ).toRCData.kfin)) S
      ((Ecurve ℓ).baseChange ↥(quadField (sqrtQbar
        ((canonDataK D kSel ℓ h).withChoices h δ).toRCData.kfin)))]
    (addr : CompanionAddressDataSevenT ((canonDataK D kSel ℓ h).withChoices h δ)
      (companionFactSeven_of_companionLeaf companion hodd) hS2N serre cmj hℓ frobTrace milne
      iwasawa S) :
    GenuineSelmerPackageK ((canonDataK D kSel ℓ h).withChoices h δ) :=
  genuineSelmerPackageK_of_companionSevenT (companionFactSeven_of_companionLeaf companion hodd)
    hS2N serre cmj hℓ frobTrace milne iwasawa S addr

/-- **The post leaves over the package with the bounded moving character**, at the binders of
`PostLeavesMS2`: its fields with the package `w3tPkg` (address data `addr` over the bounded
character `famΨSevenT`), the constant `c_E = cEE serre cmj hℓ` (tex 3509–3511), and without the
two package statements `hT`, `hPr` of the calibration, which are PROVED for this package
(tex 3507–3512, 3566–3586, 3686–3693). Kind: definition (data). -/
structure W3TPostLeaves (hℓ : 0 < ℓ)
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
    (milne : MilneADT_I_2_8) (iwasawa : IwasawaGenerators) (hMW : MordellWeilNumberFieldPrint) :
    Type 1 where
  /-- the constituent data at one place, for every genuine even source (`even2_models`) -/
  place : ∀ (hk : ((canonDataK D kSel ℓ h).withChoices h δ).kfin < 0)
    (G : GenuineEvenSource C₀ hk (canonCoordInputsK D hK hℓ companion hodd J hJB).T),
    Even2PlaceData (canonCoordInputsK D hK hℓ companion hodd J hJB).labelData G
      (even2_m₂_primeFactors (canonCoordInputsK D hK hℓ companion hodd J hJB))
      (even2_hlow (canonCoordInputsK D hK hℓ companion hodd J hJB) A hkA hS hk G)
  /-- as `PostLeavesMSGS.Bp` -/
  Bp : ℕ
  /-- the reduced packet cores at the fresh `K`-split primes (`even2_seeds_F`) -/
  packets : ∀ (hk : ((canonDataK D kSel ℓ h).withChoices h δ).kfin < 0)
    (G : GenuineEvenSource C₀ hk (canonCoordInputsK D hK hℓ companion hodd J hJB).T),
    Even2PacketCoresF (canonCoordInputsK D hK hℓ companion hodd J hJB).labelData G Bp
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
  character `famΨSevenT` -/
  addr : letI := pkg2_elliptic hℓ
    letI := pkg2_full S hS6
    CompanionAddressDataSevenT ((canonDataK D kSel ℓ h).withChoices h δ)
      (companionFactSeven_of_companionLeaf companion hodd) hS2N serre cmj hℓ frobTrace milne
      iwasawa S
  /-- the smaller leaves of the stagewise clearing leaf at `c_E = cEE` (`pkg2_clearing`) -/
  clr : letI := pkg2_elliptic hℓ
    letI := pkg2_full S hS6
    Pkg2ClearingInputs
      (w3tPkg hℓ hodd hS2N companion serre cmj frobTrace milne iwasawa S addr)
      (cEE serre cmj hℓ)
  /-- the splitting bridge of the base-zero leaf (`pkg2Gap_split`) -/
  split : letI := pkg2_elliptic hℓ
    letI := pkg2_full S hS6
    pkg2Gap_split (w3tPkg hℓ hodd hS2N companion serre cmj frobTrace milne iwasawa S addr)
  /-- the anchored base-zero inputs at every final family (`pkg2_base_zero`) -/
  anchored : letI := pkg2_elliptic hℓ
    letI := pkg2_full S hS6
    SelmerCorankOneOverK ℓ ((canonDataK D kSel ℓ h).withChoices h δ).toRCData.kfin →
      AnalyticRank (Etw ℓ ((canonDataK D kSel ℓ h).withChoices h δ).toRCData.kfin) 0 →
      ∀ Co Ce : ℤ, ∀ F : Family,
        ∀ hF : ((canonDataK D kSel ℓ h).withChoices h δ).toRCData.FinalFamilyAt Co Ce F,
          Nonempty (Pkg2AnchoredInputs
            (w3tPkg hℓ hodd hS2N companion serre cmj frobTrace milne iwasawa S addr) hF
            (pkg2_hu _ (pkg2_fieldInputs_of_seven
              (companionFactSeven_of_companionLeaf companion hodd))))
  /-- regularity at the finitely many switch primes (`pkg2_prim_regular_of_switchPrimesRegular`)
  -/
  sw : letI := pkg2_elliptic hℓ
    letI := pkg2_full S hS6
    SwitchPrimesRegular (GenuineSelmerPackageK.toGenuineSelmerPackage
      (w3tPkg hℓ hodd hS2N companion serre cmj frobTrace milne iwasawa S addr))
  /-- the statements behind `rank_one` over `ℚ(√k)` (`cal2_leafGW_of_core`) -/
  rankOne : Cal2RankOneInputs ((canonDataK D kSel ℓ h).withChoices h δ).toRCData.kfin
  /-- the calibration models with the moving data from the package, at the two PROVED package
  statements (`cal2_leafGW_of_core`) -/
  hmod : letI := pkg2_elliptic hℓ
    letI := pkg2_full S hS6
    cal2ModelLeafCore
      (w3tPkg hℓ hodd hS2N companion serre cmj frobTrace milne iwasawa S addr)
      (companionFacts_of_companionFactSeven (companionFactSeven_of_companionLeaf companion hodd))
      (cEE serre cmj hℓ) (cal2_hN hM hadm)
      (packageMovingTraceBound_of_companionSevenT (cal2_hN hM hadm))
      packagePresentations_of_companionSevenT

/-- **The post leaves of the generic assembly from `W3TPostLeaves` and the odd density models**
(tex 2403–2446): `w3t_postLeavesT_of_package` at the package `w3tPkg` with `c_E = cEE`; the
models and seeds by `even2_models`, `even2_seeds_F`; the clearing by `pkg2_clearing`; base zero
by `pkg2_base_zero`; regularity by `pkg2_prim_regular_of_switchPrimesRegular`; the calibration by
`cal2_leafGW_of_core` with `PackageMovingTraceBound` and `PackagePresentations` PROVED
(`packageMovingTraceBound_of_companionSevenT`, `packagePresentations_of_companionSevenT`).
Kind: PROVED. -/
theorem W3TPostLeaves.toPostLeavesT {hℓ : 0 < ℓ}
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
    (p : W3TPostLeaves hK hℓ hodd hS2N companion J hJB A hkA hS hM hadm Pr serre cmj milne
      iwasawa hMW)
    (oddModels : OddDensityModels ((canonDataK D kSel ℓ h).withChoices h δ)
      (canonCoordInputsK D hK hℓ companion hodd J hJB).labelData)
    (hWN : PrintsAnalytic.WaldspurgerNonvanishing) (hW : PrintsAnalytic.WaldspurgerCor2)
    (hR : AppE.RamseyAlgebraicModel) (hB : PoleS12.BCDTThmA)
    (hC : C₀.Lstar = ((canonDataK D kSel ℓ h).withChoices h δ).Lstar) :
    PostLeavesT ClrLeafS ((canonDataK D kSel ℓ h).withChoices h δ) :=
  letI := pkg2_elliptic hℓ
  letI := pkg2_full p.S p.hS6
  w3t_postLeavesT_of_package hK (hkA := hkA) hWN hW hR hB hM hC hS oddModels p.Bp
    (even2_models hK hℓ hodd companion J hJB A hkA hS p.place)
    (even2_seeds_F hK hℓ hodd companion J hJB A hkA hS p.Bp p.packets)
    (w3tPkg hℓ hodd hS2N companion serre cmj p.frobTrace milne iwasawa p.S p.addr)
    (companionFacts_of_companionFactSeven (companionFactSeven_of_companionLeaf companion hodd))
    (cEE serre cmj hℓ)
    (pkg2_clearing p.clr)
    (pkg2_base_zero ⟨pkg2_fieldInputs_of_seven (companionFactSeven_of_companionLeaf companion hodd),
      p.split, p.anchored⟩)
    (pkg2_prim_regular_of_switchPrimesRegular _ p.sw)
    (cal2_leafGW_of_core _ _ _ hM hadm Pr p.rankOne
      (packageMovingTraceBound_of_companionSevenT (cal2_hN hM hadm))
      packagePresentations_of_companionSevenT hMW p.hmod)

end Post

/-! ## The leaves of the generic assembly -/

/-- **The leaves of Theorem 5.3 with the post leaves over the bounded package**, over the
canonical data `dataM D₀ C₀ T`: the fields of `RCLeavesMSGS` except `post`, the closed statements
`serre`, `cmj`, `milne`, `iwasawa`, Mordell–Weil taken once, and at every final datum the post
leaves `W3TPostLeaves` and the odd density models. Kind: definition (data). -/
structure W3TRCLeaves (P : Prints) (D₀ : ∀ ℓ : ℕ, ℤ → WData ℓ)
    (C₀ : ∀ ℓ : ℕ, CentralNormalization (Ecurve ℓ)) (T : ℕ → ℤ → Finset ℕ) : Type 1 where
  /-- PRINT: Hoffstein–Luo -/
  hlPrint : PrintsAnalytic.HoffsteinLuoTheorem
  /-- as `RCLeavesMSGS.shimuraEmbeddings` -/
  shimuraEmbeddings : ZInQ.Contrib.RC53Assist.NewformGlueG0.Descent.Shimura1973EmbeddedEigenforms
  /-- as `RCLeavesMSGS.carayolEulerFactors` -/
  carayolEulerFactors :
    ZInQ.Contrib.RC53Assist.NewformGlueG0.Descent.Carayol1986RationalNewformEulerFactors
  /-- as `RCLeavesMSGS.faltingsRigidity` -/
  faltingsRigidity :
    ZInQ.Contrib.RC53Assist.NewformGlueG0.Descent.Faltings1983EulerFactorRigidityQ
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
  /-- as `RCLeavesMSGS.pre` -/
  pre : ∀ ℓ : ℕ, Adm ℓ → SelmerCorankOne (Ecurve ℓ) → ∀ h : ℤ, IsGenusPartner ℓ h →
    PreRestMS ((dataM D₀ C₀ T ℓ h).withHstar h)
  /-- as `RCLeavesMSGS.odd` -/
  odd : ∀ ℓ : ℕ, Adm ℓ → SelmerCorankOne (Ecurve ℓ) → ∀ h : ℤ, IsGenusPartner ℓ h →
    OddStagedInstance ((dataM D₀ C₀ T ℓ h).withHstar h)
  /-- as `RCLeavesMSGS.odd_B` -/
  odd_B : ∀ (ℓ : ℕ) (hadm : Adm ℓ) (hSel : SelmerCorankOne (Ecurve ℓ)) (h : ℤ)
    (hG : IsGenusPartner ℓ h), supportOfK (kSelection C₀ T) ℓ h ⊆ (odd ℓ hadm hSel h hG).B
  /-- the post leaves over the bounded package and the odd density models at every final
  datum -/
  post : ∀ (ℓ : ℕ) (hadm : Adm ℓ) (hSel : SelmerCorankOne (Ecurve ℓ)) (h : ℤ)
    (hG : IsGenusPartner ℓ h) (δ : ℤ), IsLeast (dataM D₀ C₀ T ℓ h).depthSet δ →
    ∀ (hodd : ¬ ((dataM D₀ C₀ T ℓ h).withChoices h δ).OddEmptyUnit) (hℓ : 0 < ℓ)
      (hS2N : ∀ p : ℕ, p.Prime → p ∣ 2 * newformLevel (Ecurve ℓ) →
        p ∈ ((dataM D₀ C₀ T ℓ h).withChoices h δ).toRCData.S)
      (c : CompanionLeaf ((dataM D₀ C₀ T ℓ h).withChoices h δ))
      (hA : Nonempty (Selection (C₀ ℓ) (oldSupport ℓ) (T ℓ h) h))
      (hkA : ((dataM D₀ C₀ T ℓ h).withChoices h δ).kfin = (Classical.choice hA).k)
      (hS : finalSupport ℓ (oldSupport ℓ) (T ℓ h) h (Classical.choice hA).k ⊆
        supportOfK (kSelection C₀ T) ℓ h),
      Nonempty (W3TPostLeaves (kSpecM P C₀ T) hℓ hodd hS2N c
        (oddStagedWithChoices δ (odd ℓ hadm hSel h hG)) (odd_B ℓ hadm hSel h hG)
        (Classical.choice hA) hkA hS
        (modularNewform_of_fields P shimuraEmbeddings carayolEulerFactors faltingsRigidity)
        hadm P serre cmj milne iwasawa hMW) ∧
      Nonempty (OddDensityModels ((dataM D₀ C₀ T ℓ h).withChoices h δ)
        (canonCoordInputsK (pinLstar D₀ C₀) (kSpecM P C₀ T) hℓ c hodd
          (oddStagedWithChoices δ (odd ℓ hadm hSel h hG)) (odd_B ℓ hadm hSel h hG)).labelData)

/-- **The leaves of the generic assembly from `W3TRCLeaves`** (definition): the construction of
`rcLeavesBrT_of_leavesMSGS`, with the post leaves by `W3TPostLeaves.toPostLeavesT` and the
support condition by `finalSupport_subset_supportOfK`. -/
def w3t_rcLeavesBrT (P : Prints) (hBFH : Nonvanishing.BFHNonvanishing)
    (hWN : PrintsAnalytic.WaldspurgerNonvanishing) (hW : PrintsAnalytic.WaldspurgerCor2)
    (hR : AppE.RamseyAlgebraicModel) (D₀ : ∀ ℓ : ℕ, ℤ → WData ℓ)
    (C₀ : ∀ ℓ : ℕ, CentralNormalization (Ecurve ℓ)) (T : ℕ → ℤ → Finset ℕ)
    (h9 : ∀ ℓ : ℕ, Adm ℓ → EvenLowerBound (Ecurve ℓ) (C₀ ℓ))
    (hTa : ∀ ℓ : ℕ, ∀ h : ℤ, T ℓ h ⊆ avoidSet ℓ h)
    (L : W3TRCLeaves P D₀ C₀ T) :
    RCLeavesBrT Eq35LeafS (fun _ W => PostLeavesT ClrLeafS W) where
  hlPrint := L.hlPrint
  shimuraEmbeddings := L.shimuraEmbeddings
  carayolEulerFactors := L.carayolEulerFactors
  faltingsRigidity := L.faltingsRigidity
  data := dataM D₀ C₀ T
  pre ℓ hadm hSel h hG :=
    { stage_support := stageSupport_canonDataK (pinLstar D₀ C₀) (kSpecM P C₀ T) ℓ h
      aux_factor := (L.pre ℓ hadm hSel h hG).aux_factor
      even_upper := (L.pre ℓ hadm hSel h hG).even_upper
      odd_staged := ⟨L.odd ℓ hadm hSel h hG⟩
      eq35 := (L.pre ℓ hadm hSel h hG).eq35 }
  post ℓ hadm hSel h hG δ hδ hU := by
    have hM := modularNewform_of_fields P L.shimuraEmbeddings L.carayolEulerFactors
      L.faltingsRigidity
    have c : CompanionLeaf ((dataM D₀ C₀ T ℓ h).withChoices h δ) :=
      companionLeaf_canonDataK (pinLstar D₀ C₀) (kSpecM P C₀ T)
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
        hadm.1 (rootNumberNode_proof P ℓ hadm hSel) hG ⟨L.odd ℓ hadm hSel h hG⟩ δ
    have hS2N : ∀ p : ℕ, p.Prime → p ∣ 2 * newformLevel (Ecurve ℓ) →
        p ∈ ((dataM D₀ C₀ T ℓ h).withChoices h δ).toRCData.S :=
      hS2N_of_avoidSet_subset P.bcdt hadm.1 (avoidSet_subset_supportOfK (kSelection C₀ T) ℓ h)
    obtain ⟨hA, hkS, -⟩ := exists_selection_kSelection (C₀ := C₀) (T := T) (h := h) hadm.1
      (rootNumberNode_proof P ℓ hadm hSel) hM
      ZInQ.Contrib.CloudB3RC53.Hasse.hasseConvergence_proved hBFH hWN hW hR (h9 ℓ hadm)
      (fun p hp => avoidSet_prime p (hTa ℓ h hp))
    obtain ⟨⟨p⟩, ⟨o⟩⟩ := L.post ℓ hadm hSel h hG δ hδ hU hadm.1 hS2N c hA hkS
      (finalSupport_subset_supportOfK (hTa ℓ h) _ hkS)
    exact p.toPostLeavesT (kSpecM P C₀ T) o hWN hW hR P.bcdt rfl

/-- **Theorem 5.3 with the post leaves over the bounded package** (PROVED): the generic assembly
`restrictedConverseGenuine_of_leavesBrT` at `w3t_rcLeavesBrT`, as
`restrictedConverseGenuine_of_leavesMSGS`. -/
theorem w3t_restrictedConverseGenuine (P : Prints) (hBFH : Nonvanishing.BFHNonvanishing)
    (hWN : PrintsAnalytic.WaldspurgerNonvanishing) (hW : PrintsAnalytic.WaldspurgerCor2)
    (hR : AppE.RamseyAlgebraicModel) (D₀ : ∀ ℓ : ℕ, ℤ → WData ℓ)
    (C₀ : ∀ ℓ : ℕ, CentralNormalization (Ecurve ℓ)) (T : ℕ → ℤ → Finset ℕ)
    (h9 : ∀ ℓ : ℕ, Adm ℓ → EvenLowerBound (Ecurve ℓ) (C₀ ℓ))
    (hTa : ∀ ℓ : ℕ, ∀ h : ℤ, T ℓ h ⊆ avoidSet ℓ h)
    (L : W3TRCLeaves P D₀ C₀ T) : RestrictedConverseGenuine :=
  restrictedConverseGenuine_of_leavesBrT P (w3t_rcLeavesBrT P hBFH hWN hW hR D₀ C₀ T h9 hTa L)
    (fun _ _ h => h.toTarget) (fun _ _ h h1 => h.toTarget h1) (fun _ _ h => h)

end ZInQ.Contrib.OneProof.Ms2Final
