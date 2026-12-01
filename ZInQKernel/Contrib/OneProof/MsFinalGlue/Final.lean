import ZInQKernel.Contrib.OneProof.MsFinalGlue.Address

/-!
# Theorem 5.3 with the coordination inputs of the selection-based final theorem removed

Manuscript `diophantine_zq.tex`, the branch split and the odd minimum (tex 2584–2593), fixing
the final companion (tex 2595–2603), the post leaves of Theorem 5.3, the
address leaf (tex 10268–10270) and the even density models (tex 9638–9873).

`restrictedConverseGenuine_of_leavesGB_selection` asks, at every final datum, for an odd staged
instance `J` with `W.S ⊆ J.B`, the agreement `(C₀ ℓ).Lstar = W.Lstar` (`hC`), the inclusion of
the selection's support in the even label support (`hS`), and the even models and seed inputs
for every genuine source of every normalization with the same `L_*`. Here:

* **the odd staged instance** is the one of the pre leaves: the leaves `RCLeavesM` carry it as
  data on `W.withHstar h` (`odd`), together with `supportOfK ⊆ B` (`odd_B`); the pre leaves'
  `odd_staged` is this instance, and the post leaves read its transport to the final datum
  (`oddStagedWithChoices`, field copies);
* **`hC` is pinned**: the data are `canonDataK (pinLstar D₀ C₀) (kSelection C₀ T)`, whose `L_*`
  is that of `C₀ ℓ` (`rfl`);
* **`hS` is pinned**: the coordinated inputs are at the unit support `avoidSet ℓ h`
  (`canonCoordInputsK`), whose label support is `supportOfK`; the selection's support lies in it
  by `finalSupport_subset_supportOfK`, given `T ℓ h ⊆ avoidSet ℓ h` (`hTa`, a global input;
  `T ℓ h` consists of primes then);
* **the even models and the seed are asked at `C₀ ℓ` only** (`addressDensityLeaf_at`), so the
  old source of the selection and the genuine source share one normalization, and
  `evenDensityModels_of_coords_oldUnit` supplies them (`modelsM_of_coords`, in `Inputs.lean`).

Results: `pinLstar`, `dataM`, `PostLeavesM`, `PreRestM`, `RCLeavesM` (definitions);
`PostLeavesM.toPostLeavesGK`, `rcLeavesBrGK_of_leavesM` (definitions);
**`restrictedConverseGenuine_of_leavesM`** (PROVED).
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.MsFinalGlue

open NumberField IsDedekindDomain
open ZInQ ZInQ.Manuscript ZInQ.Manuscript.RC ZInQ.Manuscript.RC.TateWiring ZInQ.Manuscript.RC.Wiring
open ZInQ.Manuscript.SelmerTwoPower ZInQ.Contrib.CloudB3RC53
open ZInQ.Manuscript.RC.PrintsArith (SerreThm3 CMjInteger)
open ZInQ.Contrib.CloudB3RC53.CST (newformLevel)
open ZInQ.Contrib.OneProof.CommonCoordinateLeaf
open ZInQ.Contrib.OneProof.GenuineSelmer
open ZInQ.Contrib.OneProof.GenuineSelmerW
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

/-! ## The data with `L_*` read from the selection's normalization -/

/-- The base data with `L_*` replaced by that of `C₀ ℓ`; every other field is that of `D₀ ℓ h`.
-/
def pinLstar (D₀ : ∀ ℓ : ℕ, ℤ → WData ℓ) (C₀ : ∀ ℓ : ℕ, CentralNormalization (Ecurve ℓ))
    (ℓ : ℕ) (h : ℤ) : WData ℓ :=
  { D₀ ℓ h with Lstar := (C₀ ℓ).Lstar }

/-- **The canonical data of the final theorem**: `canonDataK` over `pinLstar D₀ C₀` at the
selection-based `k`. -/
abbrev dataM (D₀ : ∀ ℓ : ℕ, ℤ → WData ℓ) (C₀ : ∀ ℓ : ℕ, CentralNormalization (Ecurve ℓ))
    (T : ℕ → ℤ → Finset ℕ) : ∀ ℓ : ℕ, ℤ → WData ℓ :=
  canonDataK (pinLstar D₀ C₀) (kSelection C₀ T)

/-- **`hC` holds by definition** (PROVED, `rfl`): every datum over `dataM`, and every final
datum, has the `L_*` of `C₀ ℓ`. -/
theorem dataM_Lstar (D₀ : ∀ ℓ : ℕ, ℤ → WData ℓ) (C₀ : ∀ ℓ : ℕ, CentralNormalization (Ecurve ℓ))
    (T : ℕ → ℤ → Finset ℕ) (ℓ : ℕ) (h δ : ℤ) :
    (C₀ ℓ).Lstar = ((dataM D₀ C₀ T ℓ h).withChoices h δ).Lstar := rfl

/-- `KSpec` of the selection-based `k` (PROVED, BCDT from `Prints`, Hasse's bound PROVED). -/
theorem kSpecM (P : Prints) (C₀ : ∀ ℓ : ℕ, CentralNormalization (Ecurve ℓ))
    (T : ℕ → ℤ → Finset ℕ) : KSpec (kSelection C₀ T) :=
  kSelection_kSpec P.bcdt ZInQ.Contrib.CloudB3RC53.Hasse.hasseConvergence_proved C₀ T


/-! ## The post leaves at the canonical coordinated inputs -/

section Post

variable {D : ∀ ℓ : ℕ, ℤ → WData ℓ} {kSel : ℕ → ℤ → ℤ} (hK : KSpec kSel) {ℓ : ℕ} {h δ : ℤ}

/-- **The post leaves at the canonical coordinated inputs and the selection's normalization**:
the fields of `PostLeavesGK` with `address` replaced by the odd density models at the
coordinated label data of the transported instance `J`, and, for every genuine source on the
label support with the selection's normalization `C₀`, the even density models and the seed
inputs. The parameters `hC` (normalizations agree) and `hS` (the selection's support lies in the
label support) are supplied by the final theorem. Kind: definition (data). -/
structure PostLeavesM (hℓ : 0 < ℓ) (hodd : ¬ ((canonDataK D kSel ℓ h).withChoices h δ).OddEmptyUnit)
    (hS2N : ∀ p : ℕ, p.Prime → p ∣ 2 * newformLevel (Ecurve ℓ) →
      p ∈ ((canonDataK D kSel ℓ h).withChoices h δ).toRCData.S)
    (companion : CompanionLeaf ((canonDataK D kSel ℓ h).withChoices h δ))
    (J : OddStagedInstance ((canonDataK D kSel ℓ h).withChoices h δ))
    (hJB : supportOfK kSel ℓ h ⊆ J.B) {C₀ : CentralNormalization (Ecurve ℓ)}
    {Sold Tr : Finset ℕ} {hstar : ℤ} (A : Selection C₀ Sold Tr hstar)
    (hkA : ((canonDataK D kSel ℓ h).withChoices h δ).kfin = A.k) : Type 1 where
  /-- `E_ℓ` is elliptic (definition) -/
  [elliptic : (Ecurve ℓ).IsElliptic]
  /-- the odd density models at the coordinated label data (tex 10268–10270) -/
  oddModels : OddDensityModels ((canonDataK D kSel ℓ h).withChoices h δ)
    (canonCoordInputsK D hK hℓ companion hodd J hJB).labelData
  /-- the budget of the seed inputs -/
  Bp : ℕ
  /-- the even density models of every genuine source on `T` at the normalization `C₀` -/
  models : ∀ (hk : ((canonDataK D kSel ℓ h).withChoices h δ).kfin < 0)
    (G : GenuineEvenSource C₀ hk (canonCoordInputsK D hK hℓ companion hodd J hJB).T),
      EvenDensityModels ((canonDataK D kSel ℓ h).withChoices h δ)
        (canonCoordInputsK D hK hℓ companion hodd J hJB).labelData
        (RevGen (canonCoordInputsK D hK hℓ companion hodd J hJB).T G.r)
  /-- the seed inputs of every genuine source on `T` at the normalization `C₀` -/
  seeds : ∀ (hk : ((canonDataK D kSel ℓ h).withChoices h δ).kfin < 0)
    (G : GenuineEvenSource C₀ hk (canonCoordInputsK D hK hℓ companion hodd J hJB).T),
      Nonempty (SeedInputs (canonCoordInputsK D hK hℓ companion hodd J hJB).labelData G Bp)
  /-- PRINT: Serre's Theorem 3 (side condition of the moving character) -/
  serre : SerreThm3
  /-- PRINT: integrality of CM `j`-invariants (side condition of the moving character) -/
  cmj : CMjInteger
  /-- Frobenius traces of `E_ℓ` (side condition of the moving character) -/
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
  /-- the constant `c_E` of the Tate image, shared by the clearing and calibration leaves -/
  cE : ℕ
  /-- the clearing leaf over the package (tex 5208–5645) -/
  clearing : ClearingLeafGW
    (genuineSelmerPackageK_of_companionSeven (companionFactSeven_of_companionLeaf companion hodd)
      hS2N serre cmj hℓ frobTrace milne iwasawa S addr) cE
  /-- the base-zero leaf over the package (tex 4330–4376) -/
  base_zero : BaseZeroLeafGW
    (genuineSelmerPackageK_of_companionSeven (companionFactSeven_of_companionLeaf companion hodd)
      hS2N serre cmj hℓ frobTrace milne iwasawa S addr)
  /-- the primitive-regularity leaf over the package (Proposition 9.6, tex 4915–4918) -/
  prim_regular : PrimRegularG
    (genuineSelmerPackageK_of_companionSeven (companionFactSeven_of_companionLeaf companion hodd)
      hS2N serre cmj hℓ frobTrace milne iwasawa S addr).toGenuineSelmerPackage
  /-- the calibration leaf over the package, with the companion facts of the companion leaf
  (tex 3987–4141) -/
  calibration : CalibrationLeafGW
    (genuineSelmerPackageK_of_companionSeven (companionFactSeven_of_companionLeaf companion hodd)
      hS2N serre cmj hℓ frobTrace milne iwasawa S addr)
    (companionFacts_of_companionFactSeven (companionFactSeven_of_companionLeaf companion hodd)) cE

/-- **The address field from the canonical inputs** (definition): `PostLeavesM` gives
`PostLeavesGK`, the address by `addressDensityLeaf_at` at `C₀` (source by
`genuineEvenSource_exact`, `LevelSupport` from `ModularNewform`), the seed by
`kSplitSeed_at_selection`. -/
def PostLeavesM.toPostLeavesGK {hℓ : 0 < ℓ}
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
    (p : PostLeavesM hK hℓ hodd hS2N c J hJB A hkA) :
    PostLeavesGK ((canonDataK D kSel ℓ h).withChoices h δ) hℓ hodd hS2N c :=
  haveI := p.elliptic
  haveI := p.full
  { elliptic := p.elliptic
    address := fun _ =>
      addressDensityLeaf_at hWN hW hR hB ZInQ.Contrib.CloudB3RC53.Hasse.hasseConvergence_proved
        (GlueSweep.Ana.levelSupport_of_modularNewform hM)
        (canonCoordInputsK D hK hℓ c hodd J hJB) C₀ hC c hodd p.oddModels
        (fun hk G => ⟨p.models hk G,
          kSplitSeed_at_selection (canonCoordInputsK D hK hℓ c hodd J hJB) A hkA hS G
            (p.seeds hk G).some⟩)
    serre := p.serre
    cmj := p.cmj
    frobTrace := p.frobTrace
    milne := p.milne
    iwasawa := p.iwasawa
    S := p.S
    full := p.full
    addr := p.addr
    cE := p.cE
    clearing := p.clearing
    base_zero := p.base_zero
    prim_regular := p.prim_regular
    calibration := p.calibration }

end Post

/-! ## The leaves, with the odd staged instance of the pre leaves as data -/

/-- The fields of `PreLeaves` other than `stage_support` (PROVED by `stageSupport_canonDataK`)
and `odd_staged` (the data field `odd` of `RCLeavesM`). -/
structure PreRestM {ℓ : ℕ} (W : WData ℓ) : Prop where
  aux_factor : AuxFactorInputs W
  even_upper : EvenUpperRC11Inputs W
  eq35 : Eq35InputsGenuineABoundedR W

/-- **The leaves of Theorem 5.3 over the canonical data `dataM D₀ C₀ T`**: the four print
fields of `RCLeavesBr`; the pre leaves without `stage_support` and `odd_staged`; the odd staged
instance of the pre data (`odd`, data) with the fixed support inside its prime exclusion
(`odd_B`); and the post leaves `PostLeavesM` at the transport of `odd` to the final datum, at
the selection chosen by `kSelection C₀ T`. Kind: definition (data). -/
structure RCLeavesM (D₀ : ∀ ℓ : ℕ, ℤ → WData ℓ) (C₀ : ∀ ℓ : ℕ, CentralNormalization (Ecurve ℓ))
    (T : ℕ → ℤ → Finset ℕ) (hK : KSpec (kSelection C₀ T)) : Type 1 where
  hlPrint : PrintsAnalytic.HoffsteinLuoTheorem
  shimuraEmbeddings : ZInQ.Contrib.RC53Assist.NewformGlueG0.Descent.Shimura1973EmbeddedEigenforms
  carayolEulerFactors :
    ZInQ.Contrib.RC53Assist.NewformGlueG0.Descent.Carayol1986RationalNewformEulerFactors
  faltingsRigidity : ZInQ.Contrib.RC53Assist.NewformGlueG0.Descent.Faltings1983EulerFactorRigidityQ
  pre : ∀ ℓ : ℕ, Adm ℓ → SelmerCorankOne (Ecurve ℓ) → ∀ h : ℤ, IsGenusPartner ℓ h →
    PreRestM ((dataM D₀ C₀ T ℓ h).withHstar h)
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
      Nonempty (PostLeavesM hK hℓ hodd hS2N c
        (oddStagedWithChoices δ (odd ℓ hadm hSel h hG)) (odd_B ℓ hadm hSel h hG)
        (Classical.choice hA) hkA)

/-- **The leaves `RCLeavesBr PostGK` from `RCLeavesM`** (definition): data `dataM D₀ C₀ T`;
`stage_support` by `stageSupport_canonDataK`; `odd_staged` is `odd`; at every final datum the
selection branch from `exists_selection_kSelection` (root number `−1` from
`rootNumberNode_proof`, `ModularNewform` from the global fields, Hasse's bound PROVED; `T ℓ h`
consists of primes since it lies in `avoidSet ℓ h`), `hC` by `rfl` and `hS` by
`finalSupport_subset_supportOfK`. -/
def rcLeavesBrGK_of_leavesM (P : Prints) (hBFH : Nonvanishing.BFHNonvanishing)
    (hWN : PrintsAnalytic.WaldspurgerNonvanishing) (hW : PrintsAnalytic.WaldspurgerCor2)
    (hR : AppE.RamseyAlgebraicModel) (D₀ : ∀ ℓ : ℕ, ℤ → WData ℓ)
    (C₀ : ∀ ℓ : ℕ, CentralNormalization (Ecurve ℓ)) (T : ℕ → ℤ → Finset ℕ)
    (h9 : ∀ ℓ : ℕ, Adm ℓ → EvenLowerBound (Ecurve ℓ) (C₀ ℓ))
    (hTa : ∀ ℓ : ℕ, ∀ h : ℤ, T ℓ h ⊆ avoidSet ℓ h)
    (L : RCLeavesM D₀ C₀ T (kSpecM P C₀ T)) : RCLeavesBr PostGK where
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
  post ℓ hadm hSel h hG δ hδ _ := fun hℓ hodd hS2N c => by
    obtain ⟨hA, hkS, -⟩ := exists_selection_kSelection (C₀ := C₀) (T := T) (h := h) hadm.1
      (rootNumberNode_proof P ℓ hadm hSel)
      (modularNewform_of_fields P L.shimuraEmbeddings L.carayolEulerFactors L.faltingsRigidity)
      ZInQ.Contrib.CloudB3RC53.Hasse.hasseConvergence_proved hBFH hWN hW hR (h9 ℓ hadm)
      (fun p hp => avoidSet_prime p (hTa ℓ h hp))
    obtain ⟨p⟩ := L.post ℓ hadm hSel h hG δ hδ hodd hℓ hS2N c hA hkS
    exact ⟨p.toPostLeavesGK (kSpecM P C₀ T) hWN hW hR P.bcdt
      (modularNewform_of_fields P L.shimuraEmbeddings L.carayolEulerFactors L.faltingsRigidity)
      rfl (finalSupport_subset_supportOfK (hTa ℓ h) _ hkS)⟩

/-- **Theorem 5.3 over the canonical data with `L_*` from `C₀`, with the odd staged instance of
the pre leaves, the pinned normalization and the canonical unit support** (PROVED). -/
theorem restrictedConverseGenuine_of_leavesM (P : Prints) (hBFH : Nonvanishing.BFHNonvanishing)
    (hWN : PrintsAnalytic.WaldspurgerNonvanishing) (hW : PrintsAnalytic.WaldspurgerCor2)
    (hR : AppE.RamseyAlgebraicModel) (D₀ : ∀ ℓ : ℕ, ℤ → WData ℓ)
    (C₀ : ∀ ℓ : ℕ, CentralNormalization (Ecurve ℓ)) (T : ℕ → ℤ → Finset ℕ)
    (h9 : ∀ ℓ : ℕ, Adm ℓ → EvenLowerBound (Ecurve ℓ) (C₀ ℓ))
    (hTa : ∀ ℓ : ℕ, ∀ h : ℤ, T ℓ h ⊆ avoidSet ℓ h)
    (L : RCLeavesM D₀ C₀ T (kSpecM P C₀ T)) : RestrictedConverseGenuine :=
  restrictedConverseGenuine_of_leavesGK_selection P (pinLstar D₀ C₀) C₀ T
    (rcLeavesBrGK_of_leavesM P hBFH hWN hW hR D₀ C₀ T h9 hTa L) rfl

end ZInQ.Contrib.OneProof.MsFinalGlue
