import ZInQKernel.Contrib.OneProof.MsRetarget.Final
import ZInQKernel.Contrib.OneProof.MsHeegnerStages.BaseZeroStaged

/-!
# Theorem 5.3 with the base-zero leaf on the package's own stages

Manuscript `diophantine_zq.tex`, Theorem 5.3 (tex 2403–2446, 2584–2603) with (3.5)
(tex 2441–2446), the clearing (tex 5208–5645) and the base zero (Lemma `ex:arith-base-zero`,
tex 4330–4376) in their stagewise forms.

`PostLeavesMS` (in `MsRetarget.Final`) asks `base_zero : BaseZeroLeafGW` over the package. That leaf
forces the central cycle vector itself to vanish at a torsion Heegner point
(`MsHeegnerStages.centralCycle_eq_zero_of_torsion_GW`), while the text gives only that the central
class `[z]₀` is zero (tex 4345–4348, 4367–4368). This file restates the endpoints with
`base_zero : MsHeegnerStages.BaseZeroLeafGS` over the same package, which asks only for the class
statement; the argument is unchanged (`BaseZeroLeafGS.toText` replaces `BaseZeroLeafGW.toText`).

* `PostLeavesMSGS`: the fields of `PostLeavesMS`, with `base_zero : BaseZeroLeafGS`;
* `PostLeavesMSGS.toPostLeavesT` (PROVED): as `PostLeavesMS.toPostLeavesT`;
* `RCLeavesMSGS D₀ C₀ T hK`: `RCLeavesMS` with `PostLeavesMSGS`;
* `rcLeavesBrT_of_leavesMSGS` (definition): as `rcLeavesBrT_of_leavesMS`;
* **`restrictedConverseGenuine_of_leavesMSGS`**, **`restrictedConverseGenuine_of_leavesMSGSθ`**
  (PROVED).

Kinds: definitions and PROVED.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.MsRetarget

open NumberField IsDedekindDomain
open ZInQ ZInQ.Manuscript ZInQ.Manuscript.RC ZInQ.Manuscript.RC.TateWiring ZInQ.Manuscript.RC.Wiring
open ZInQ.Manuscript.SelmerTwoPower ZInQ.Contrib.CloudB3RC53
open ZInQ.Manuscript.RC.PrintsArith (SerreThm3 CMjInteger)
open ZInQ.Contrib.CloudB3RC53.CST (newformLevel)
open ZInQ.Contrib.OneProof.CommonCoordinateLeaf
open ZInQ.Contrib.OneProof.GenuineSelmer
open ZInQ.Contrib.OneProof.GenuineSelmerW
open ZInQ.Contrib.OneProof.MsFinalGlue
open ZInQ.Contrib.OneProof.MsHeegnerStages (BaseZeroLeafGS)
open ZInQ.Manuscript.RC.Limits (MilneADT_I_2_8)
open ZInQ.Manuscript.RC.Local (IwasawaGenerators)
open ZInQ.Manuscript.RC.LambdaCoef (HasFullTwoTorsion)
open ZInQ.Manuscript.RC.Wiring.KernelFields
open ZInQ.Manuscript.RC.AddressLeaf (CoordInputs)
open ZInQ.Manuscript.RC.AddressGenuine (OddDensityModels EvenDensityModels AddressDensityLeaf)
open ZInQ.Manuscript.RC.KSplitSeedDischarge (SeedInputs)
open ZInQ.Manuscript.RC.CompanionUnit (Selection finalSupport)
open ZInQ.Manuscript.RC.Even (CentralNormalization EvenLowerBound)
open ZInQ.Manuscript.RC.EvenReading (GenuineEvenSource RevGen)

/-! ## The post leaves with the staged base-zero leaf -/

section Post

variable {D : ∀ ℓ : ℕ, ℤ → WData ℓ} {kSel : ℕ → ℤ → ℤ} (hK : KSpec kSel) {ℓ : ℕ} {h δ : ℤ}

/-- **The post leaves at the canonical coordinated inputs with the staged base-zero leaf**: the
fields of `PostLeavesMS`, with `base_zero : BaseZeroLeafGS` over the same package (tex 4330–4376;
only the class `[z]₀` vanishes, tex 4345–4348, 4367–4368). Kind: definition (data). -/
structure PostLeavesMSGS (hℓ : 0 < ℓ)
    (hodd : ¬ ((canonDataK D kSel ℓ h).withChoices h δ).OddEmptyUnit)
    (hS2N : ∀ p : ℕ, p.Prime → p ∣ 2 * newformLevel (Ecurve ℓ) →
      p ∈ ((canonDataK D kSel ℓ h).withChoices h δ).toRCData.S)
    (companion : CompanionLeaf ((canonDataK D kSel ℓ h).withChoices h δ))
    (J : OddStagedInstance ((canonDataK D kSel ℓ h).withChoices h δ))
    (hJB : supportOfK kSel ℓ h ⊆ J.B) {C₀ : CentralNormalization (Ecurve ℓ)}
    {Sold Tr : Finset ℕ} {hstar : ℤ} (A : Selection C₀ Sold Tr hstar)
    (hkA : ((canonDataK D kSel ℓ h).withChoices h δ).kfin = A.k) : Type 1 where
  /-- `E_ℓ` is elliptic (definition) -/
  [elliptic : (Ecurve ℓ).IsElliptic]
  /-- as `PostLeavesMS.oddModels` -/
  oddModels : OddDensityModels ((canonDataK D kSel ℓ h).withChoices h δ)
    (canonCoordInputsK D hK hℓ companion hodd J hJB).labelData
  /-- as `PostLeavesMS.Bp` -/
  Bp : ℕ
  /-- as `PostLeavesMS.models` -/
  models : ∀ (hk : ((canonDataK D kSel ℓ h).withChoices h δ).kfin < 0)
    (G : GenuineEvenSource C₀ hk (canonCoordInputsK D hK hℓ companion hodd J hJB).T),
      EvenDensityModels ((canonDataK D kSel ℓ h).withChoices h δ)
        (canonCoordInputsK D hK hℓ companion hodd J hJB).labelData
        (RevGen (canonCoordInputsK D hK hℓ companion hodd J hJB).T G.r)
  /-- as `PostLeavesMS.seeds` -/
  seeds : ∀ (hk : ((canonDataK D kSel ℓ h).withChoices h δ).kfin < 0)
    (G : GenuineEvenSource C₀ hk (canonCoordInputsK D hK hℓ companion hodd J hJB).T),
      Nonempty (SeedInputs (canonCoordInputsK D hK hℓ companion hodd J hJB).labelData G Bp)
  /-- PRINT: Serre's Theorem 3 -/
  serre : SerreThm3
  /-- PRINT: integrality of CM `j`-invariants -/
  cmj : CMjInteger
  /-- Frobenius traces of `E_ℓ` -/
  frobTrace : FrobeniusTrace (Ecurve ℓ)
  /-- PRINT (paraphrased): Milne, *Arithmetic Duality Theorems*, I.2.8 -/
  milne : MilneADT_I_2_8
  /-- GLUE: Iwasawa 1955 -/
  iwasawa : IwasawaGenerators
  /-- the support of the coefficient datum (tex 2747–2781) -/
  S : Set (HeightOneSpectrum (𝓞 ↥(quadField (sqrtQbar
    ((canonDataK D kSel ℓ h).withChoices h δ).toRCData.kfin))))
  /-- `E[2^∞]` is rational over the support (tex 2747–2781) -/
  [full : HasFullTwoTorsion ↥(quadField (sqrtQbar
      ((canonDataK D kSel ℓ h).withChoices h δ).toRCData.kfin)) S
    ((Ecurve ℓ).baseChange ↥(quadField (sqrtQbar
      ((canonDataK D kSel ℓ h).withChoices h δ).toRCData.kfin)))]
  /-- the address packages over the derived coefficient datum, ultrafilter and character -/
  addr : CompanionAddressDataSeven ((canonDataK D kSel ℓ h).withChoices h δ)
    (companionFactSeven_of_companionLeaf companion hodd) hS2N serre cmj hℓ frobTrace milne
    iwasawa S
  /-- the constant `c_E` of the Tate image -/
  cE : ℕ
  /-- **the stagewise clearing leaf over the package** (tex 5208–5645) -/
  clearing : ClearingLeafS
    (genuineSelmerPackageK_of_companionSeven (companionFactSeven_of_companionLeaf companion hodd)
      hS2N serre cmj hℓ frobTrace milne iwasawa S addr) cE
  /-- **the base-zero leaf on the package's own stages** (tex 4330–4376): asks only that the
  central class `[z]₀` vanish (tex 4345–4348, 4367–4368) -/
  base_zero : BaseZeroLeafGS
    (genuineSelmerPackageK_of_companionSeven (companionFactSeven_of_companionLeaf companion hodd)
      hS2N serre cmj hℓ frobTrace milne iwasawa S addr)
  /-- as `PostLeavesMS.prim_regular` -/
  prim_regular : PrimRegularG
    (genuineSelmerPackageK_of_companionSeven (companionFactSeven_of_companionLeaf companion hodd)
      hS2N serre cmj hℓ frobTrace milne iwasawa S addr).toGenuineSelmerPackage
  /-- as `PostLeavesMS.calibration` -/
  calibration : CalibrationLeafGW
    (genuineSelmerPackageK_of_companionSeven (companionFactSeven_of_companionLeaf companion hodd)
      hS2N serre cmj hℓ frobTrace milne iwasawa S addr)
    (companionFacts_of_companionFactSeven (companionFactSeven_of_companionLeaf companion hodd)) cE

/-- **The post leaves of the generic assembly from `PostLeavesMSGS`** (PROVED): as
`PostLeavesMS.toPostLeavesT`, with base zero by `BaseZeroLeafGS.toText`. -/
theorem PostLeavesMSGS.toPostLeavesT {hℓ : 0 < ℓ}
    {hodd : ¬ ((canonDataK D kSel ℓ h).withChoices h δ).OddEmptyUnit}
    {hS2N : ∀ p : ℕ, p.Prime → p ∣ 2 * newformLevel (Ecurve ℓ) →
      p ∈ ((canonDataK D kSel ℓ h).withChoices h δ).toRCData.S}
    {c : CompanionLeaf ((canonDataK D kSel ℓ h).withChoices h δ)}
    {J : OddStagedInstance ((canonDataK D kSel ℓ h).withChoices h δ)}
    {hJB : supportOfK kSel ℓ h ⊆ J.B} {C₀ : CentralNormalization (Ecurve ℓ)}
    {Sold Tr : Finset ℕ} {hstar : ℤ} {A : Selection C₀ Sold Tr hstar}
    {hkA : ((canonDataK D kSel ℓ h).withChoices h δ).kfin = A.k}
    (hWN : PrintsAnalytic.WaldspurgerNonvanishing) (hW : PrintsAnalytic.WaldspurgerCor2)
    (hR : AppE.RamseyAlgebraicModel) (hB : PoleS12.BCDTThmA) (hM : PrintsAnalytic.ModularNewform)
    (hC : C₀.Lstar = ((canonDataK D kSel ℓ h).withChoices h δ).Lstar)
    (hS : finalSupport ℓ Sold Tr hstar A.k ⊆ supportOfK kSel ℓ h)
    (p : PostLeavesMSGS hK hℓ hodd hS2N c J hJB A hkA) :
    PostLeavesT ClrLeafS ((canonDataK D kSel ℓ h).withChoices h δ) :=
  haveI := p.elliptic
  haveI := p.full
  { companion := c
    address := fun _ =>
      addressDensityLeaf_at hWN hW hR hB ZInQ.Contrib.CloudB3RC53.Hasse.hasseConvergence_proved
        (GlueSweep.Ana.levelSupport_of_modularNewform hM)
        (canonCoordInputsK D hK hℓ c hodd J hJB) C₀ hC c hodd p.oddModels
        (fun hk G => ⟨p.models hk G,
          kSplitSeed_at_selection (canonCoordInputsK D hK hℓ c hodd J hJB) A hkA hS G
            (p.seeds hk G).some⟩)
    calibration := p.calibration.toH
    common_coordinate_sr :=
      (genuineSelmerPackageK_of_companionSeven (companionFactSeven_of_companionLeaf c hodd)
        hS2N p.serre p.cmj hℓ p.frobTrace p.milne p.iwasawa p.S
        p.addr).toGenuineSelmerPackage.toGenuineSR
    prim_regular := p.prim_regular.toHPK
    clearing := ⟨p.elliptic, _, p.cE, p.clearing⟩
    base_zero := p.base_zero.toText }

end Post

/-! ## The leaves -/

/-- **The leaves of Theorem 5.3 over the canonical data `dataM D₀ C₀ T` with the stagewise (3.5),
clearing and base-zero leaves**: `RCLeavesMS` with `PostLeavesMSGS`. Kind: definition (data). -/
structure RCLeavesMSGS (D₀ : ∀ ℓ : ℕ, ℤ → WData ℓ) (C₀ : ∀ ℓ : ℕ, CentralNormalization (Ecurve ℓ))
    (T : ℕ → ℤ → Finset ℕ) (hK : KSpec (kSelection C₀ T)) : Type 1 where
  hlPrint : PrintsAnalytic.HoffsteinLuoTheorem
  shimuraEmbeddings : ZInQ.Contrib.RC53Assist.NewformGlueG0.Descent.Shimura1973EmbeddedEigenforms
  carayolEulerFactors :
    ZInQ.Contrib.RC53Assist.NewformGlueG0.Descent.Carayol1986RationalNewformEulerFactors
  faltingsRigidity : ZInQ.Contrib.RC53Assist.NewformGlueG0.Descent.Faltings1983EulerFactorRigidityQ
  pre : ∀ ℓ : ℕ, Adm ℓ → SelmerCorankOne (Ecurve ℓ) → ∀ h : ℤ, IsGenusPartner ℓ h →
    PreRestMS ((dataM D₀ C₀ T ℓ h).withHstar h)
  odd : ∀ ℓ : ℕ, Adm ℓ → SelmerCorankOne (Ecurve ℓ) → ∀ h : ℤ, IsGenusPartner ℓ h →
    OddStagedInstance ((dataM D₀ C₀ T ℓ h).withHstar h)
  odd_B : ∀ (ℓ : ℕ) (hadm : Adm ℓ) (hSel : SelmerCorankOne (Ecurve ℓ)) (h : ℤ)
    (hG : IsGenusPartner ℓ h), supportOfK (kSelection C₀ T) ℓ h ⊆ (odd ℓ hadm hSel h hG).B
  post : ∀ (ℓ : ℕ) (hadm : Adm ℓ) (hSel : SelmerCorankOne (Ecurve ℓ)) (h : ℤ)
    (hG : IsGenusPartner ℓ h) (δ : ℤ), IsLeast (dataM D₀ C₀ T ℓ h).depthSet δ →
    ∀ (hodd : ¬ ((dataM D₀ C₀ T ℓ h).withChoices h δ).OddEmptyUnit) (hℓ : 0 < ℓ)
      (hS2N : ∀ p : ℕ, p.Prime → p ∣ 2 * newformLevel (Ecurve ℓ) →
        p ∈ ((dataM D₀ C₀ T ℓ h).withChoices h δ).toRCData.S)
      (c : CompanionLeaf ((dataM D₀ C₀ T ℓ h).withChoices h δ))
      (hA : Nonempty (Selection (C₀ ℓ) (oldSupport ℓ) (T ℓ h) h))
      (hkA : ((dataM D₀ C₀ T ℓ h).withChoices h δ).kfin = (Classical.choice hA).k),
      Nonempty (PostLeavesMSGS hK hℓ hodd hS2N c
        (oddStagedWithChoices δ (odd ℓ hadm hSel h hG)) (odd_B ℓ hadm hSel h hG)
        (Classical.choice hA) hkA)

/-- **The leaves of the generic assembly from `RCLeavesMSGS`** (definition): as
`rcLeavesBrT_of_leavesMS`, with `PostLeavesMSGS.toPostLeavesT`. -/
def rcLeavesBrT_of_leavesMSGS (P : Prints) (hBFH : Nonvanishing.BFHNonvanishing)
    (hWN : PrintsAnalytic.WaldspurgerNonvanishing) (hW : PrintsAnalytic.WaldspurgerCor2)
    (hR : AppE.RamseyAlgebraicModel) (D₀ : ∀ ℓ : ℕ, ℤ → WData ℓ)
    (C₀ : ∀ ℓ : ℕ, CentralNormalization (Ecurve ℓ)) (T : ℕ → ℤ → Finset ℕ)
    (h9 : ∀ ℓ : ℕ, Adm ℓ → EvenLowerBound (Ecurve ℓ) (C₀ ℓ))
    (hTa : ∀ ℓ : ℕ, ∀ h : ℤ, T ℓ h ⊆ avoidSet ℓ h)
    (L : RCLeavesMSGS D₀ C₀ T (kSpecM P C₀ T)) :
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
    obtain ⟨p⟩ := L.post ℓ hadm hSel h hG δ hδ hU hadm.1 hS2N c hA hkS
    exact p.toPostLeavesT (kSpecM P C₀ T) hWN hW hR P.bcdt hM rfl
      (finalSupport_subset_supportOfK (hTa ℓ h) _ hkS)

/-- **Theorem 5.3 over the canonical data with the stagewise (3.5), clearing and base-zero leaves**
(PROVED): the generic assembly `restrictedConverseGenuine_of_leavesBrT` at
`rcLeavesBrT_of_leavesMSGS`, as `restrictedConverseGenuine_of_leavesMS`. -/
theorem restrictedConverseGenuine_of_leavesMSGS (P : Prints)
    (hBFH : Nonvanishing.BFHNonvanishing)
    (hWN : PrintsAnalytic.WaldspurgerNonvanishing) (hW : PrintsAnalytic.WaldspurgerCor2)
    (hR : AppE.RamseyAlgebraicModel) (D₀ : ∀ ℓ : ℕ, ℤ → WData ℓ)
    (C₀ : ∀ ℓ : ℕ, CentralNormalization (Ecurve ℓ)) (T : ℕ → ℤ → Finset ℕ)
    (h9 : ∀ ℓ : ℕ, Adm ℓ → EvenLowerBound (Ecurve ℓ) (C₀ ℓ))
    (hTa : ∀ ℓ : ℕ, ∀ h : ℤ, T ℓ h ⊆ avoidSet ℓ h)
    (L : RCLeavesMSGS D₀ C₀ T (kSpecM P C₀ T)) : RestrictedConverseGenuine :=
  restrictedConverseGenuine_of_leavesBrT P
    (rcLeavesBrT_of_leavesMSGS P hBFH hWN hW hR D₀ C₀ T h9 hTa L)
    (fun _ _ h => h.toTarget) (fun _ _ h h1 => h.toTarget h1) (fun _ _ h => h)

/-- **The same with `a_θ` bound by the stage setups `Θ`** (PROVED): as
`restrictedConverseGenuine_of_leavesMSθ`. -/
theorem restrictedConverseGenuine_of_leavesMSGSθ (P : Prints)
    (hBFH : Nonvanishing.BFHNonvanishing)
    (hWN : PrintsAnalytic.WaldspurgerNonvanishing) (hW : PrintsAnalytic.WaldspurgerCor2)
    (hR : AppE.RamseyAlgebraicModel) (D₀ : ∀ ℓ : ℕ, ℤ → WData ℓ)
    (C₀ : ∀ ℓ : ℕ, CentralNormalization (Ecurve ℓ)) (T : ℕ → ℤ → Finset ℕ)
    (Θ : ∀ ℓ : ℕ, ∀ h : ℤ, ThetaSetup ((dataM D₀ C₀ T ℓ h).withHstar h))
    (h9 : ∀ ℓ : ℕ, Adm ℓ → EvenLowerBound (Ecurve ℓ) (C₀ ℓ))
    (hTa : ∀ ℓ : ℕ, ∀ h : ℤ, T ℓ h ⊆ avoidSet ℓ h)
    (L : RCLeavesMSGS (fun ℓ h => ZInQ.Manuscript.RC.ThetaBound.withTheta (D₀ ℓ h) (Θ ℓ h).rep)
      C₀ T (kSpecM P C₀ T)) :
    RestrictedConverseGenuine :=
  restrictedConverseGenuine_of_leavesMSGS P hBFH hWN hW hR _ C₀ T h9 hTa L

end ZInQ.Contrib.OneProof.MsRetarget
