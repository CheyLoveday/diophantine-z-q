import ZInQKernel.Contrib.OneProof.MsFinalGlue.ThetaBinding
import ZInQKernel.Contrib.OneProof.MsRetarget.Assembly
import ZInQKernel.Contrib.OneProof.MsRetarget.Eq35Stagewise
import ZInQKernel.Contrib.OneProof.MsRetarget.ClearingStagewise

/-!
# Theorem 5.3 over the canonical data with the stagewise (3.5) and clearing leaves

Manuscript `diophantine_zq.tex`, Theorem 5.3 (tex 2403–2446, 2584–2603) with (3.5)
(tex 2441–2446) and the clearing (tex 5208–5645) in their stagewise forms.

`restrictedConverseGenuine_of_leavesM` asks, at every genus partner, the (3.5) leaf
`Eq35InputsGenuineABoundedR` and, at every final datum, the clearing leaf `ClearingLeafGW`; both
carry Galois objects over `𝒪` or `𝒪[G]` that the manuscript does not build. Here:

* `PreRestMS W`: the pre leaves other than `stage_support` and `odd_staged`, with the stagewise
  (3.5) leaf `Eq35LeafS`;
* `PostLeavesMS`: `PostLeavesM` with the stagewise clearing leaf `ClearingLeafS` over the same
  package;
* `RCLeavesMS D₀ C₀ T hK`: `RCLeavesM` with these;
* `ClrLeafS ℓ W`: the stagewise clearing leaf over some pinned package;
* `PostLeavesMS.toPostLeavesT` (PROVED): the post leaves of the generic assembly, the address by
  `addressDensityLeaf_at` at `C₀`, the other fields as in the existing chain
  `PostLeavesM → PostLeavesGK → PostLeavesGS → PostLeavesGW → PostLeavesSR`;
* `rcLeavesBrT_of_leavesMS` (definition): the companion leaf from the odd staged instance
  (`companionLeaf_canonDataK`), `hS2N` from the canonical unit support, the selection branch from
  `exists_selection_kSelection`;
* **`restrictedConverseGenuine_of_leavesMS`**, **`restrictedConverseGenuine_of_leavesMSθ`**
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

/-- **The stagewise clearing leaf at a datum**: `E_ℓ` elliptic, a pinned genuine Selmer package, a
constant `c_E` and the stagewise clearing leaf over the package. Kind: definition. -/
def ClrLeafS (ℓ : ℕ) (W : WData ℓ) : Prop :=
  ∃ (_ : (Ecurve ℓ).IsElliptic) (pkg : GenuineSelmerPackageK W) (cE : ℕ), ClearingLeafS pkg cE

/-- `ClrLeafS` and height-one regularity give the clearing target. Kind: PROVED. -/
theorem ClrLeafS.toTarget {ℓ : ℕ} {W : WData ℓ} (h : ClrLeafS ℓ W)
    (h1 : HeightOneTarget W.toRCData) : ClearingTarget W.toRCData :=
  let ⟨_, _, _, hc⟩ := h
  hc.toTarget h1

/-! ## The post leaves with the stagewise clearing leaf -/

section Post

variable {D : ∀ ℓ : ℕ, ℤ → WData ℓ} {kSel : ℕ → ℤ → ℤ} (hK : KSpec kSel) {ℓ : ℕ} {h δ : ℤ}

/-- **The post leaves at the canonical coordinated inputs with the stagewise clearing leaf**:
the fields of `PostLeavesM`, with `clearing : ClearingLeafS` over the same package. Kind:
definition (data). -/
structure PostLeavesMS (hℓ : 0 < ℓ)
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
  /-- as `PostLeavesM.oddModels` -/
  oddModels : OddDensityModels ((canonDataK D kSel ℓ h).withChoices h δ)
    (canonCoordInputsK D hK hℓ companion hodd J hJB).labelData
  /-- as `PostLeavesM.Bp` -/
  Bp : ℕ
  /-- as `PostLeavesM.models` -/
  models : ∀ (hk : ((canonDataK D kSel ℓ h).withChoices h δ).kfin < 0)
    (G : GenuineEvenSource C₀ hk (canonCoordInputsK D hK hℓ companion hodd J hJB).T),
      EvenDensityModels ((canonDataK D kSel ℓ h).withChoices h δ)
        (canonCoordInputsK D hK hℓ companion hodd J hJB).labelData
        (RevGen (canonCoordInputsK D hK hℓ companion hodd J hJB).T G.r)
  /-- as `PostLeavesM.seeds` -/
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
  /-- as `PostLeavesM.base_zero` -/
  base_zero : BaseZeroLeafGW
    (genuineSelmerPackageK_of_companionSeven (companionFactSeven_of_companionLeaf companion hodd)
      hS2N serre cmj hℓ frobTrace milne iwasawa S addr)
  /-- as `PostLeavesM.prim_regular` -/
  prim_regular : PrimRegularG
    (genuineSelmerPackageK_of_companionSeven (companionFactSeven_of_companionLeaf companion hodd)
      hS2N serre cmj hℓ frobTrace milne iwasawa S addr).toGenuineSelmerPackage
  /-- as `PostLeavesM.calibration` -/
  calibration : CalibrationLeafGW
    (genuineSelmerPackageK_of_companionSeven (companionFactSeven_of_companionLeaf companion hodd)
      hS2N serre cmj hℓ frobTrace milne iwasawa S addr)
    (companionFacts_of_companionFactSeven (companionFactSeven_of_companionLeaf companion hodd)) cE

/-- **The post leaves of the generic assembly from `PostLeavesMS`** (PROVED): the address by
`addressDensityLeaf_at` at `C₀` (as `PostLeavesM.toPostLeavesGK`), calibration, common
coordinate, primitive regularity and base zero as in the chain
`PostLeavesGS.toPostLeavesGW`, `PostLeavesGW.toPostLeavesSR`; the clearing leaf passed on. -/
theorem PostLeavesMS.toPostLeavesT {hℓ : 0 < ℓ}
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
    (p : PostLeavesMS hK hℓ hodd hS2N c J hJB A hkA) :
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

/-- The pre leaves other than `stage_support` and `odd_staged`, with the stagewise (3.5) leaf.
Kind: definition. -/
structure PreRestMS {ℓ : ℕ} (W : WData ℓ) : Prop where
  aux_factor : AuxFactorInputs W
  even_upper : EvenUpperRC11Inputs W
  /-- the stagewise (3.5) leaf (tex 2441–2446, 4909–5202, 3895–3986) -/
  eq35 : Eq35LeafS ℓ W

/-- **The leaves of Theorem 5.3 over the canonical data `dataM D₀ C₀ T` with the stagewise (3.5)
and clearing leaves**: `RCLeavesM` with `PreRestMS` and `PostLeavesMS`. Kind: definition
(data). -/
structure RCLeavesMS (D₀ : ∀ ℓ : ℕ, ℤ → WData ℓ) (C₀ : ∀ ℓ : ℕ, CentralNormalization (Ecurve ℓ))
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
      Nonempty (PostLeavesMS hK hℓ hodd hS2N c
        (oddStagedWithChoices δ (odd ℓ hadm hSel h hG)) (odd_B ℓ hadm hSel h hG)
        (Classical.choice hA) hkA)

/-- **The leaves of the generic assembly from `RCLeavesMS`** (definition): data `dataM D₀ C₀ T`;
`stage_support` by `stageSupport_canonDataK`; `odd_staged` is `odd`; in Branch 2 the companion leaf
by `companionLeaf_canonDataK` from `odd`, `hS2N` from the canonical unit support
(`avoidSet_subset_supportOfK`), the selection branch from `exists_selection_kSelection`, `hC` by
`rfl` and `hS` by `finalSupport_subset_supportOfK`. -/
def rcLeavesBrT_of_leavesMS (P : Prints) (hBFH : Nonvanishing.BFHNonvanishing)
    (hWN : PrintsAnalytic.WaldspurgerNonvanishing) (hW : PrintsAnalytic.WaldspurgerCor2)
    (hR : AppE.RamseyAlgebraicModel) (D₀ : ∀ ℓ : ℕ, ℤ → WData ℓ)
    (C₀ : ∀ ℓ : ℕ, CentralNormalization (Ecurve ℓ)) (T : ℕ → ℤ → Finset ℕ)
    (h9 : ∀ ℓ : ℕ, Adm ℓ → EvenLowerBound (Ecurve ℓ) (C₀ ℓ))
    (hTa : ∀ ℓ : ℕ, ∀ h : ℤ, T ℓ h ⊆ avoidSet ℓ h)
    (L : RCLeavesMS D₀ C₀ T (kSpecM P C₀ T)) :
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

/-- **Theorem 5.3 over the canonical data with the stagewise (3.5) and clearing leaves**
(PROVED): the generic assembly `restrictedConverseGenuine_of_leavesBrT` at
`rcLeavesBrT_of_leavesMS`, with (3.5) from `Eq35LeafS.toTarget` and the clearing target from
`ClrLeafS.toTarget`. -/
theorem restrictedConverseGenuine_of_leavesMS (P : Prints) (hBFH : Nonvanishing.BFHNonvanishing)
    (hWN : PrintsAnalytic.WaldspurgerNonvanishing) (hW : PrintsAnalytic.WaldspurgerCor2)
    (hR : AppE.RamseyAlgebraicModel) (D₀ : ∀ ℓ : ℕ, ℤ → WData ℓ)
    (C₀ : ∀ ℓ : ℕ, CentralNormalization (Ecurve ℓ)) (T : ℕ → ℤ → Finset ℕ)
    (h9 : ∀ ℓ : ℕ, Adm ℓ → EvenLowerBound (Ecurve ℓ) (C₀ ℓ))
    (hTa : ∀ ℓ : ℕ, ∀ h : ℤ, T ℓ h ⊆ avoidSet ℓ h)
    (L : RCLeavesMS D₀ C₀ T (kSpecM P C₀ T)) : RestrictedConverseGenuine :=
  restrictedConverseGenuine_of_leavesBrT P
    (rcLeavesBrT_of_leavesMS P hBFH hWN hW hR D₀ C₀ T h9 hTa L)
    (fun _ _ h => h.toTarget) (fun _ _ h h1 => h.toTarget h1) (fun _ _ h => h)

/-- **The same with `a_θ` bound by the stage setups `Θ`** (PROVED): the base data with the bound
theta coefficient, as `restrictedConverseGenuine_of_leavesMθ`. -/
theorem restrictedConverseGenuine_of_leavesMSθ (P : Prints) (hBFH : Nonvanishing.BFHNonvanishing)
    (hWN : PrintsAnalytic.WaldspurgerNonvanishing) (hW : PrintsAnalytic.WaldspurgerCor2)
    (hR : AppE.RamseyAlgebraicModel) (D₀ : ∀ ℓ : ℕ, ℤ → WData ℓ)
    (C₀ : ∀ ℓ : ℕ, CentralNormalization (Ecurve ℓ)) (T : ℕ → ℤ → Finset ℕ)
    (Θ : ∀ ℓ : ℕ, ∀ h : ℤ, ThetaSetup ((dataM D₀ C₀ T ℓ h).withHstar h))
    (h9 : ∀ ℓ : ℕ, Adm ℓ → EvenLowerBound (Ecurve ℓ) (C₀ ℓ))
    (hTa : ∀ ℓ : ℕ, ∀ h : ℤ, T ℓ h ⊆ avoidSet ℓ h)
    (L : RCLeavesMS (fun ℓ h => ZInQ.Manuscript.RC.ThetaBound.withTheta (D₀ ℓ h) (Θ ℓ h).rep)
      C₀ T (kSpecM P C₀ T)) :
    RestrictedConverseGenuine :=
  restrictedConverseGenuine_of_leavesMS P hBFH hWN hW hR _ C₀ T h9 hTa L

end ZInQ.Contrib.OneProof.MsRetarget
