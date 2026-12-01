import ZInQKernel.Contrib.OneProof.GenuineSelmerW.LeavesCanonCompanion
import ZInQKernel.Contrib.OneProof.KSplitSeed.Assembly

/-!
# Theorem 5.3 over the canonical data, with the address field from the address chain

Manuscript `diophantine_zq.tex`, the branch split (tex 2588–2593), the address leaf (tex
10268–10270) and the post leaves of Theorem 5.3 (tex 2595–5645).

In `PostLeavesGK` the field `address : ¬ W.OddEmptyUnit → AddressDensityLeaf W` is an input.
The existing chain `postAddress_of_models_newform` gives it from the prints (Waldspurger
nonvanishing, Waldspurger's corollary, the algebraic Ramsey model, BCDT, Hasse's bound),
`ModularNewform`, `0 < ℓ`, `StageSupport W`, the companion leaf, an odd staged instance `J` with
`W.S ⊆ J.B`, the odd density models and the even inputs (even density models and `K`-split seed
of every genuine source on `T`). Over the leaves:

* `StageSupport` of the final datum is that of the pre leaves (`stageSupport_withChoices`, the
  fields do not read `δo`); `ModularNewform` is `modularNewform_of_fields` at the global fields;
  BCDT is `Prints.bcdt`; Hasse's bound is PROVED; the companion leaf is the parameter;
* the odd staged instance of the pre leaves is on `withHstar h`, not on the final datum
  `withChoices h δ` (the two are not definitionally interchangeable), so `J` stays a field.

Results:

* **`PostLeavesGA`** (definition, data): the fields of `PostLeavesGK` with `address` replaced by
  `J`, `hJB`, `oddModels`, `evenInputs`; `PostLeavesGA.toPostLeavesGK`;
  `PostGA ℓ W := ∀ hℓ hodd hS2N c hSt, Nonempty (PostLeavesGA W hℓ hodd hS2N c hSt)`;
* **`restrictedConverseGenuine_of_leavesGA_canon`** and `…_selection` (PROVED);
* **`PostLeavesGB`** (definition, data): for the selection-based `k`, the field `evenInputs`
  replaced, through `evenInputs_of_selection` (the seed from the selection,
  `postAddress_of_selection`), by `hC`, `hS`, `Bp`, `models`, `seeds`; the selection is the one
  chosen by `kSelection` (`PostGB C₀ T`), its existence from `exists_selection_kSelection`;
* **`restrictedConverseGenuine_of_leavesGB_selection`** (PROVED).

Kinds: definitions and PROVED.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.GenuineSelmerW

open NumberField IsDedekindDomain
open ZInQ ZInQ.Manuscript ZInQ.Manuscript.RC ZInQ.Manuscript.RC.TateWiring ZInQ.Manuscript.RC.Wiring
open ZInQ.Manuscript.SelmerTwoPower ZInQ.Contrib.CloudB3RC53
open ZInQ.Manuscript.RC.PrintsArith (SerreThm3 CMjInteger)
open ZInQ.Contrib.CloudB3RC53.CST (newformLevel)
open ZInQ.Contrib.OneProof.CommonCoordinateLeaf
open ZInQ.Contrib.OneProof.GenuineSelmer
open ZInQ.Manuscript.RC.Limits (MilneADT_I_2_8)
open ZInQ.Manuscript.RC.Local (IwasawaGenerators)
open ZInQ.Manuscript.RC.LambdaCoef (HasFullTwoTorsion)
open ZInQ.Manuscript.RC.Wiring.KernelFields
open ZInQ.Manuscript.RC.AddressLeaf (CoordInputs EvenInputs postAddress_of_models_newform)
open ZInQ.Manuscript.RC.AddressGenuine (OddDensityModels EvenDensityModels AddressDensityLeaf)
open ZInQ.Manuscript.RC.KSplitSeedDischarge (SeedInputs evenInputs_of_selection)
open ZInQ.Manuscript.RC.CompanionUnit (Selection finalSupport)
open ZInQ.Manuscript.RC.Even (CentralNormalization EvenLowerBound)
open ZInQ.Manuscript.RC.EvenReading (GenuineEvenSource RevGen)

/-- `StageSupport` of the final datum from that of `withHstar h` (the fields read `S`, `hstar`,
`kfin`, `prepared` only). PROVED. -/
theorem stageSupport_withChoices {ℓ : ℕ} {W : WData ℓ} {h : ℤ} (δ : ℤ)
    (s : StageSupport (W.withHstar h)) : StageSupport (W.withChoices h δ) :=
  ⟨s.1, s.2, s.3, s.4⟩

/-! ## The address field from the models chain -/

/-- **The post leaves with the address field replaced by the inputs of
`postAddress_of_models_newform`**: the odd staged instance `J` with `W.S ⊆ J.B`, the odd density
models and the even inputs at the coordinated label data; every other field as in
`PostLeavesGK`. Kind: definition (data). -/
structure PostLeavesGA {ℓ : ℕ} (W : WData ℓ) (hℓ : 0 < ℓ) (hodd : ¬ W.OddEmptyUnit)
    (hS2N : ∀ p : ℕ, p.Prime → p ∣ 2 * newformLevel (Ecurve ℓ) → p ∈ W.toRCData.S)
    (companion : CompanionLeaf W) (hSt : StageSupport W) : Type 1 where
  /-- `E_ℓ` is elliptic (definition) -/
  [elliptic : (Ecurve ℓ).IsElliptic]
  /-- an odd staged instance on the final datum (tex 2588–2593) -/
  J : OddStagedInstance W
  /-- its prime exclusion contains the support -/
  hJB : W.S ⊆ J.B
  /-- the odd density models at the coordinated label data (tex 10268–10270) -/
  oddModels : OddDensityModels W (CoordInputs.ofStaged hℓ hSt companion hodd J hJB).labelData
  /-- the even density models and the `K`-split seed of every genuine source on `T` -/
  evenInputs : EvenInputs (CoordInputs.ofStaged hℓ hSt companion hodd J hJB)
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
  S : Set (HeightOneSpectrum (𝓞 ↥(quadField (sqrtQbar W.toRCData.kfin))))
  /-- `E[2^∞]` is rational over the support (tex 2747–2781) -/
  [full : HasFullTwoTorsion ↥(quadField (sqrtQbar W.toRCData.kfin)) S
    ((Ecurve ℓ).baseChange ↥(quadField (sqrtQbar W.toRCData.kfin)))]
  /-- the address packages over the derived coefficient datum, ultrafilter and character -/
  addr : CompanionAddressDataSeven W (companionFactSeven_of_companionLeaf companion hodd) hS2N
    serre cmj hℓ frobTrace milne iwasawa S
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

/-- **The address field from `postAddress_of_models_newform`**: the leaves `PostLeavesGA` give
`PostLeavesGK`. Kind: definition. -/
def PostLeavesGA.toPostLeavesGK {ℓ : ℕ} {W : WData ℓ} {hℓ : 0 < ℓ} {hodd : ¬ W.OddEmptyUnit}
    {hS2N : ∀ p : ℕ, p.Prime → p ∣ 2 * newformLevel (Ecurve ℓ) → p ∈ W.toRCData.S}
    {c : CompanionLeaf W} {hSt : StageSupport W}
    (hWN : PrintsAnalytic.WaldspurgerNonvanishing) (hW : PrintsAnalytic.WaldspurgerCor2)
    (hR : AppE.RamseyAlgebraicModel) (hB : PoleS12.BCDTThmA) (hM : PrintsAnalytic.ModularNewform)
    (p : PostLeavesGA W hℓ hodd hS2N c hSt) : PostLeavesGK W hℓ hodd hS2N c :=
  haveI := p.elliptic
  haveI := p.full
  { elliptic := p.elliptic
    address := postAddress_of_models_newform hWN hW hR hB
      ZInQ.Contrib.CloudB3RC53.Hasse.hasseConvergence_proved hM hℓ hSt c p.J p.hJB
      (fun _ => p.oddModels) (fun _ => p.evenInputs)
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

/-- The post predicate without the companion and address fields: for every `0 < ℓ`, the branch
hypothesis, `hS2N`, companion leaf and `StageSupport`, the leaves `PostLeavesGA`.
Kind: definition. -/
abbrev PostGA (ℓ : ℕ) (W : WData ℓ) : Prop :=
  ∀ (hℓ : 0 < ℓ) (hodd : ¬ W.OddEmptyUnit)
    (hS2N : ∀ p : ℕ, p.Prime → p ∣ 2 * newformLevel (Ecurve ℓ) → p ∈ W.toRCData.S)
    (c : CompanionLeaf W) (hSt : StageSupport W), Nonempty (PostLeavesGA W hℓ hodd hS2N c hSt)

/-- **The leaves with `PostGK` from the leaves with `PostGA`**: `StageSupport` from the pre
leaves, `ModularNewform` from the global fields, BCDT from `Prints`. Kind: definition. -/
def rcLeavesBrGK_of_leavesGA (P : Prints) (hWN : PrintsAnalytic.WaldspurgerNonvanishing)
    (hW : PrintsAnalytic.WaldspurgerCor2) (hR : AppE.RamseyAlgebraicModel)
    (L : RCLeavesBr PostGA) : RCLeavesBr PostGK where
  hlPrint := L.hlPrint
  shimuraEmbeddings := L.shimuraEmbeddings
  carayolEulerFactors := L.carayolEulerFactors
  faltingsRigidity := L.faltingsRigidity
  data := L.data
  pre := L.pre
  post := fun ℓ hadm hSel h hG δ hδ hU hℓ hodd hS2N c =>
    let ⟨p⟩ := L.post ℓ hadm hSel h hG δ hδ hU hℓ hodd hS2N c
      (stageSupport_withChoices δ (L.pre ℓ hadm hSel h hG).stage_support)
    ⟨p.toPostLeavesGK hWN hW hR P.bcdt
      (modularNewform_of_fields P L.shimuraEmbeddings L.carayolEulerFactors L.faltingsRigidity)⟩

/-- **Theorem 5.3 over the canonical data, with the companion leaf plugged in and the address
field from `postAddress_of_models_newform`** (PROVED). -/
theorem restrictedConverseGenuine_of_leavesGA_canon (P : Prints)
    (hWN : PrintsAnalytic.WaldspurgerNonvanishing) (hW : PrintsAnalytic.WaldspurgerCor2)
    (hR : AppE.RamseyAlgebraicModel) (D₀ : ∀ ℓ : ℕ, ℤ → WData ℓ) (kSel : ℕ → ℤ → ℤ)
    (hK : KSpec kSel) (L : RCLeavesBr PostGA) (hdata : L.data = canonDataK D₀ kSel) :
    RestrictedConverseGenuine :=
  restrictedConverseGenuine_of_leavesGK_canon P D₀ kSel hK (rcLeavesBrGK_of_leavesGA P hWN hW hR L)
    hdata

/-- **The same over the selection-based choice `kSelection C₀ T`** (PROVED; `KSpec` from
`kSelection_kSpec`). -/
theorem restrictedConverseGenuine_of_leavesGA_selection (P : Prints)
    (hWN : PrintsAnalytic.WaldspurgerNonvanishing) (hW : PrintsAnalytic.WaldspurgerCor2)
    (hR : AppE.RamseyAlgebraicModel) (D₀ : ∀ ℓ : ℕ, ℤ → WData ℓ)
    (C₀ : ∀ ℓ : ℕ, CentralNormalization (Ecurve ℓ)) (T : ℕ → ℤ → Finset ℕ)
    (L : RCLeavesBr PostGA) (hdata : L.data = canonDataK D₀ (kSelection C₀ T)) :
    RestrictedConverseGenuine :=
  restrictedConverseGenuine_of_leavesGK_selection P D₀ C₀ T
    (rcLeavesBrGK_of_leavesGA P hWN hW hR L) hdata

/-! ## The seed from the selection -/

/-- **The post leaves with the even inputs replaced by the inputs of `evenInputs_of_selection`**
at a selection `A` whose companion is `W.kfin`: the normalizations agree (`hC`), the support of
the selection lies in `T` (`hS`), and for every genuine source on `T` normalized like `W` the
even density models (`models`) and the seed inputs (`seeds`). Kind: definition (data). -/
structure PostLeavesGB {ℓ : ℕ} (W : WData ℓ) (hℓ : 0 < ℓ) (hodd : ¬ W.OddEmptyUnit)
    (hS2N : ∀ p : ℕ, p.Prime → p ∣ 2 * newformLevel (Ecurve ℓ) → p ∈ W.toRCData.S)
    (companion : CompanionLeaf W) (hSt : StageSupport W) {C₀ : CentralNormalization (Ecurve ℓ)}
    {Sold Tr : Finset ℕ} {hstar : ℤ} (A : Selection C₀ Sold Tr hstar) (hkA : W.kfin = A.k) :
    Type 1 where
  /-- `E_ℓ` is elliptic (definition) -/
  [elliptic : (Ecurve ℓ).IsElliptic]
  /-- an odd staged instance on the final datum (tex 2588–2593) -/
  J : OddStagedInstance W
  /-- its prime exclusion contains the support -/
  hJB : W.S ⊆ J.B
  /-- the odd density models at the coordinated label data (tex 10268–10270) -/
  oddModels : OddDensityModels W (CoordInputs.ofStaged hℓ hSt companion hodd J hJB).labelData
  /-- the selection's normalization reads the data's `L_*` -/
  hC : C₀.Lstar = W.Lstar
  /-- the support of the selection lies in the even label support -/
  hS : finalSupport ℓ Sold Tr hstar A.k ⊆ (CoordInputs.ofStaged hℓ hSt companion hodd J hJB).T
  /-- the budget of the seed inputs -/
  Bp : ℕ
  /-- the even density models of every genuine source on `T` normalized like `W` -/
  models : ∀ (C : CentralNormalization (Ecurve ℓ)) (hk : W.kfin < 0)
    (G : GenuineEvenSource C hk (CoordInputs.ofStaged hℓ hSt companion hodd J hJB).T),
    C.Lstar = W.Lstar →
      EvenDensityModels W (CoordInputs.ofStaged hℓ hSt companion hodd J hJB).labelData
        (RevGen (CoordInputs.ofStaged hℓ hSt companion hodd J hJB).T G.r)
  /-- the seed inputs of every genuine source on `T` normalized like `W` -/
  seeds : ∀ (C : CentralNormalization (Ecurve ℓ)) (hk : W.kfin < 0)
    (G : GenuineEvenSource C hk (CoordInputs.ofStaged hℓ hSt companion hodd J hJB).T),
    C.Lstar = W.Lstar →
      Nonempty (SeedInputs (CoordInputs.ofStaged hℓ hSt companion hodd J hJB).labelData G Bp)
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
  S : Set (HeightOneSpectrum (𝓞 ↥(quadField (sqrtQbar W.toRCData.kfin))))
  /-- `E[2^∞]` is rational over the support (tex 2747–2781) -/
  [full : HasFullTwoTorsion ↥(quadField (sqrtQbar W.toRCData.kfin)) S
    ((Ecurve ℓ).baseChange ↥(quadField (sqrtQbar W.toRCData.kfin)))]
  /-- the address packages over the derived coefficient datum, ultrafilter and character -/
  addr : CompanionAddressDataSeven W (companionFactSeven_of_companionLeaf companion hodd) hS2N
    serre cmj hℓ frobTrace milne iwasawa S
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

/-- **The even inputs from the selection** (`evenInputs_of_selection`): the leaves
`PostLeavesGB` give `PostLeavesGA`. Kind: definition. -/
def PostLeavesGB.toPostLeavesGA {ℓ : ℕ} {W : WData ℓ} {hℓ : 0 < ℓ} {hodd : ¬ W.OddEmptyUnit}
    {hS2N : ∀ p : ℕ, p.Prime → p ∣ 2 * newformLevel (Ecurve ℓ) → p ∈ W.toRCData.S}
    {c : CompanionLeaf W} {hSt : StageSupport W} {C₀ : CentralNormalization (Ecurve ℓ)}
    {Sold Tr : Finset ℕ} {hstar : ℤ} {A : Selection C₀ Sold Tr hstar} {hkA : W.kfin = A.k}
    (p : PostLeavesGB W hℓ hodd hS2N c hSt A hkA) : PostLeavesGA W hℓ hodd hS2N c hSt :=
  haveI := p.elliptic
  haveI := p.full
  { elliptic := p.elliptic
    J := p.J
    hJB := p.hJB
    oddModels := p.oddModels
    evenInputs := evenInputs_of_selection _ A hkA p.hC p.hS p.models p.seeds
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

/-- The post predicate over the selection chosen by `kSelection C₀ T`: for every `0 < ℓ`, the
branch hypothesis, `hS2N`, companion leaf, `StageSupport`, the selection branch `hA` and
`W.kfin = k` of the chosen selection, the leaves `PostLeavesGB`. Kind: definition. -/
abbrev PostGB (C₀ : ∀ ℓ : ℕ, CentralNormalization (Ecurve ℓ)) (T : ℕ → ℤ → Finset ℕ)
    (ℓ : ℕ) (W : WData ℓ) : Prop :=
  ∀ (hℓ : 0 < ℓ) (hodd : ¬ W.OddEmptyUnit)
    (hS2N : ∀ p : ℕ, p.Prime → p ∣ 2 * newformLevel (Ecurve ℓ) → p ∈ W.toRCData.S)
    (c : CompanionLeaf W) (hSt : StageSupport W)
    (hA : Nonempty (Selection (C₀ ℓ) (oldSupport ℓ) (T ℓ W.hstar) W.hstar))
    (hkA : W.kfin = (Classical.choice hA).k),
    Nonempty (PostLeavesGB W hℓ hodd hS2N c hSt (Classical.choice hA) hkA)

/-- **The leaves with `PostGA` from the leaves with `PostGB` over
`canonDataK D₀ (kSelection C₀ T)`**: the selection branch from `exists_selection_kSelection` (root number `−1` from
`rootNumberNode_proof`, `ModularNewform` from the global fields, Hasse's bound PROVED), and
`W.kfin = k` from `kSelection_of_nonempty`. Kind: definition. -/
def rcLeavesBrGA_of_leavesGB (P : Prints) (hBFH : Nonvanishing.BFHNonvanishing)
    (hWN : PrintsAnalytic.WaldspurgerNonvanishing) (hW : PrintsAnalytic.WaldspurgerCor2)
    (hR : AppE.RamseyAlgebraicModel) (D₀ : ∀ ℓ : ℕ, ℤ → WData ℓ)
    (C₀ : ∀ ℓ : ℕ, CentralNormalization (Ecurve ℓ)) (T : ℕ → ℤ → Finset ℕ)
    (h9 : ∀ ℓ : ℕ, Adm ℓ → EvenLowerBound (Ecurve ℓ) (C₀ ℓ))
    (hT : ∀ ℓ : ℕ, ∀ h : ℤ, ∀ p ∈ T ℓ h, p.Prime) (L : RCLeavesBr (PostGB C₀ T))
    (hdata : L.data = canonDataK D₀ (kSelection C₀ T)) : RCLeavesBr PostGA where
  hlPrint := L.hlPrint
  shimuraEmbeddings := L.shimuraEmbeddings
  carayolEulerFactors := L.carayolEulerFactors
  faltingsRigidity := L.faltingsRigidity
  data := L.data
  pre := L.pre
  post := fun ℓ hadm hSel h hG δ hδ hU hℓ hodd hS2N c hSt => by
    obtain ⟨hA, hkS, -⟩ := exists_selection_kSelection (C₀ := C₀) (T := T) (h := h) hadm.1
      (rootNumberNode_proof P ℓ hadm hSel)
      (modularNewform_of_fields P L.shimuraEmbeddings L.carayolEulerFactors L.faltingsRigidity)
      ZInQ.Contrib.CloudB3RC53.Hasse.hasseConvergence_proved hBFH hWN hW hR (h9 ℓ hadm) (hT ℓ h)
    have hkA : ((L.data ℓ h).withChoices h δ).kfin = (Classical.choice hA).k := by
      rw [hdata]
      exact hkS
    obtain ⟨p⟩ := L.post ℓ hadm hSel h hG δ hδ hU hℓ hodd hS2N c hSt hA hkA
    exact ⟨p.toPostLeavesGA⟩

/-- **Theorem 5.3 over `canonDataK D₀ (kSelection C₀ T)`, with the companion leaf plugged in,
the address field from `postAddress_of_selection`'s chain and the selection from
`exists_selection_kSelection`** (PROVED). -/
theorem restrictedConverseGenuine_of_leavesGB_selection (P : Prints)
    (hBFH : Nonvanishing.BFHNonvanishing) (hWN : PrintsAnalytic.WaldspurgerNonvanishing)
    (hW : PrintsAnalytic.WaldspurgerCor2) (hR : AppE.RamseyAlgebraicModel)
    (D₀ : ∀ ℓ : ℕ, ℤ → WData ℓ) (C₀ : ∀ ℓ : ℕ, CentralNormalization (Ecurve ℓ))
    (T : ℕ → ℤ → Finset ℕ) (h9 : ∀ ℓ : ℕ, Adm ℓ → EvenLowerBound (Ecurve ℓ) (C₀ ℓ))
    (hT : ∀ ℓ : ℕ, ∀ h : ℤ, ∀ p ∈ T ℓ h, p.Prime) (L : RCLeavesBr (PostGB C₀ T))
    (hdata : L.data = canonDataK D₀ (kSelection C₀ T)) : RestrictedConverseGenuine :=
  restrictedConverseGenuine_of_leavesGA_selection P hWN hW hR D₀ C₀ T
    (rcLeavesBrGA_of_leavesGB P hBFH hWN hW hR D₀ C₀ T h9 hT L hdata) hdata

end ZInQ.Contrib.OneProof.GenuineSelmerW
