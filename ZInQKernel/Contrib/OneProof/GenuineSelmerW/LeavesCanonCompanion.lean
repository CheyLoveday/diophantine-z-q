import ZInQKernel.Contrib.OneProof.GenuineSelmerW.LeavesCanon
import ZInQKernel.Contrib.OneProof.RCKernelFields.Selection

/-!
# Theorem 5.3 over the canonical data, with the companion leaf plugged in

Manuscript `diophantine_zq.tex`, the final companion (tex 2595–2603) and the post leaves of
Theorem 5.3 (tex 2595–5645).

In `restrictedConverseGenuine_of_leavesGC_canon` the per-datum field `companion : CompanionLeaf W`
of `PostLeavesGS` is still an input. For the canonical data `canonDataK D₀ kSel` with `KSpec kSel`
the existing companion leaf `companionLeaf_of_preLeavesK` supplies it, from `Prints`, the global
fields of the leaves (Hoffstein–Luo, the twist sign and the root numbers, obtained as in
`rcLeavesKernelK`) and the odd staged instance of the pre leaves. Here:

* **`PostLeavesGK W hℓ hodd hS2N c`** (definition, data): the fields of `PostLeavesGS` without
  `companion`, which is the parameter `c`;
* `PostLeavesGK.toPostLeavesGS` (definition);
* `PostGK ℓ W := ∀ hℓ hodd hS2N (c : CompanionLeaf W), Nonempty (PostLeavesGK W hℓ hodd hS2N c)`;
* `companionLeaf_of_leavesCanon` (PROVED): the companion leaf at every final datum of leaves
  over `canonDataK D₀ kSel`, for `KSpec kSel`;
* `rcLeavesBrGS_of_leavesGK` (definition): the leaves with `PostGS` from those with `PostGK`;
* **`restrictedConverseGenuine_of_leavesGK_canon`** (PROVED): Theorem 5.3 from `Prints`,
  `KSpec kSel` and the leaves `L : RCLeavesBr PostGK` over `canonDataK D₀ kSel`;
* **`restrictedConverseGenuine_of_leavesGK_selection`** (PROVED): the same for the
  selection-based choice `kSelection C₀ T`, where `KSpec` is `kSelection_kSpec` (BCDT from
  `Prints`, Hasse's bound PROVED), so it is not an input;
* `restrictedConverseGenuine_of_leavesGK_kChoice` (PROVED): the same for `kChoice`.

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

/-- **The post leaves without the companion leaf**: the fields of `PostLeavesGS` other than
`companion`, which is the parameter `companion`. Kind: definition (data). -/
structure PostLeavesGK {ℓ : ℕ} (W : WData ℓ) (hℓ : 0 < ℓ) (hodd : ¬ W.OddEmptyUnit)
    (hS2N : ∀ p : ℕ, p.Prime → p ∣ 2 * newformLevel (Ecurve ℓ) → p ∈ W.toRCData.S)
    (companion : CompanionLeaf W) : Type 1 where
  /-- `E_ℓ` is elliptic (definition) -/
  [elliptic : (Ecurve ℓ).IsElliptic]
  /-- as `PostLeavesGS.address` (tex 2588–2593, 10268–10270) -/
  address : ¬ W.OddEmptyUnit → ZInQ.Manuscript.RC.AddressGenuine.AddressDensityLeaf W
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

/-- **The leaves without the companion leaf, at a companion leaf, are the leaves `PostLeavesGS`**.
Kind: definition. -/
def PostLeavesGK.toPostLeavesGS {ℓ : ℕ} {W : WData ℓ} {hℓ : 0 < ℓ} {hodd : ¬ W.OddEmptyUnit}
    {hS2N : ∀ p : ℕ, p.Prime → p ∣ 2 * newformLevel (Ecurve ℓ) → p ∈ W.toRCData.S}
    {c : CompanionLeaf W} (p : PostLeavesGK W hℓ hodd hS2N c) : PostLeavesGS W hℓ hodd hS2N :=
  haveI := p.elliptic
  haveI := p.full
  { elliptic := p.elliptic
    companion := c
    address := p.address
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

/-- The post predicate without the companion leaf: for every `0 < ℓ`, the branch hypothesis,
`hS2N` and companion leaf `c`, the leaves `PostLeavesGK`. Kind: definition. -/
abbrev PostGK (ℓ : ℕ) (W : WData ℓ) : Prop :=
  ∀ (hℓ : 0 < ℓ) (hodd : ¬ W.OddEmptyUnit)
    (hS2N : ∀ p : ℕ, p.Prime → p ∣ 2 * newformLevel (Ecurve ℓ) → p ∈ W.toRCData.S)
    (c : CompanionLeaf W), Nonempty (PostLeavesGK W hℓ hodd hS2N c)

/-- **The companion leaf at every final datum of leaves over the canonical data** (PROVED):
`companionLeaf_of_preLeavesK` with the pre leaves of `L`, and Hoffstein–Luo, the twist sign and
the root numbers from the global fields of `L` and `Prints`, as in `rcLeavesKernelK`. -/
theorem companionLeaf_of_leavesCanon {Post : (ℓ : ℕ) → WData ℓ → Prop} (P : Prints)
    (D₀ : ∀ ℓ : ℕ, ℤ → WData ℓ) {kSel : ℕ → ℤ → ℤ} (hK : KSpec kSel) (L : RCLeavesBr Post)
    (hdata : L.data = canonDataK D₀ kSel) {ℓ : ℕ} (hadm : Adm ℓ)
    (hSel : SelmerCorankOne (Ecurve ℓ)) {h : ℤ} (hG : IsGenusPartner ℓ h) (δ : ℤ) :
    CompanionLeaf ((L.data ℓ h).withChoices h δ) := by
  have hp := L.pre ℓ hadm hSel h hG
  rw [hdata] at hp ⊢
  exact companionLeaf_of_preLeavesK D₀ hK P
    (Nonvanishing.FromRC8.hoffsteinLuo_of_curve
      (TwistDictionary.hoffsteinLuoCurve_of_print L.hlPrint
        (modularNewform_of_fields P L.shimuraEmbeddings L.carayolEulerFactors L.faltingsRigidity)
        ZInQ.Contrib.CloudB3RC53.Hasse.hasseConvergence_proved))
    (Nonvanishing.FromRC8.bfhTwistSign_of_curve
      (TwistDictionary.twistedRootNumberCurve_of_print
        PrintsAnalytic.twistedFunctionalEquation_proved
        (modularNewform_of_fields P L.shimuraEmbeddings L.carayolEulerFactors L.faltingsRigidity)
        ZInQ.Contrib.CloudB3RC53.Hasse.hasseConvergence_proved)
      (GlueSweep.Ana.levelSupport_of_modularNewform
        (modularNewform_of_fields P L.shimuraEmbeddings L.carayolEulerFactors L.faltingsRigidity)))
    (fun _ hA => PrintsAnalytic.exists_rootNumber
      (modularNewform_of_fields P L.shimuraEmbeddings L.carayolEulerFactors L.faltingsRigidity)
      ZInQ.Contrib.CloudB3RC53.Hasse.hasseConvergence_proved hA)
    hadm hSel hG hp δ

/-- **The leaves with `PostGS` from the leaves with `PostGK` over the canonical data**: the
companion leaf is `companionLeaf_of_leavesCanon`. Kind: definition. -/
def rcLeavesBrGS_of_leavesGK (P : Prints) (D₀ : ∀ ℓ : ℕ, ℤ → WData ℓ) {kSel : ℕ → ℤ → ℤ}
    (hK : KSpec kSel) (L : RCLeavesBr PostGK) (hdata : L.data = canonDataK D₀ kSel) :
    RCLeavesBr PostGS where
  hlPrint := L.hlPrint
  shimuraEmbeddings := L.shimuraEmbeddings
  carayolEulerFactors := L.carayolEulerFactors
  faltingsRigidity := L.faltingsRigidity
  data := L.data
  pre := L.pre
  post := fun ℓ hadm hSel h hG δ hδ hU hℓ hodd hS2N =>
    let ⟨p⟩ := L.post ℓ hadm hSel h hG δ hδ hU hℓ hodd hS2N
      (companionLeaf_of_leavesCanon P D₀ hK L hdata hadm hSel hG δ)
    ⟨p.toPostLeavesGS⟩

/-- **Theorem 5.3 over the canonical data, with the companion leaf plugged in** (PROVED):
`restrictedConverseGenuine_of_leavesGC_canon` at `rcLeavesBrGS_of_leavesGK`. Inputs: `P`, `D₀`,
`kSel`, `KSpec kSel`, `L : RCLeavesBr PostGK`, `hdata`. -/
theorem restrictedConverseGenuine_of_leavesGK_canon (P : Prints) (D₀ : ∀ ℓ : ℕ, ℤ → WData ℓ)
    (kSel : ℕ → ℤ → ℤ) (hK : KSpec kSel) (L : RCLeavesBr PostGK)
    (hdata : L.data = canonDataK D₀ kSel) : RestrictedConverseGenuine :=
  restrictedConverseGenuine_of_leavesGC_canon P D₀ kSel (rcLeavesBrGS_of_leavesGK P D₀ hK L hdata)
    hdata

/-- **Theorem 5.3 over the selection-based canonical data, with the companion leaf plugged in**
(PROVED): `KSpec (kSelection C₀ T)` is `kSelection_kSpec` with BCDT from `Prints` and Hasse's
bound. Inputs: `P`, `D₀`, `C₀`, `T`, `L : RCLeavesBr PostGK`, `hdata`. -/
theorem restrictedConverseGenuine_of_leavesGK_selection (P : Prints) (D₀ : ∀ ℓ : ℕ, ℤ → WData ℓ)
    (C₀ : ∀ ℓ : ℕ, ZInQ.Manuscript.RC.Even.CentralNormalization (Ecurve ℓ))
    (T : ℕ → ℤ → Finset ℕ) (L : RCLeavesBr PostGK)
    (hdata : L.data = canonDataK D₀ (kSelection C₀ T)) : RestrictedConverseGenuine :=
  restrictedConverseGenuine_of_leavesGK_canon P D₀ (kSelection C₀ T)
    (kSelection_kSpec P.bcdt ZInQ.Contrib.CloudB3RC53.Hasse.hasseConvergence_proved C₀ T) L hdata

/-- **Theorem 5.3 over `canonDataK D₀ kChoice`, with the companion leaf plugged in** (PROVED):
`KSpec kChoice` is `kChoice_kSpec`. -/
theorem restrictedConverseGenuine_of_leavesGK_kChoice (P : Prints) (D₀ : ∀ ℓ : ℕ, ℤ → WData ℓ)
    (L : RCLeavesBr PostGK) (hdata : L.data = canonDataK D₀ kChoice) :
    RestrictedConverseGenuine :=
  restrictedConverseGenuine_of_leavesGK_canon P D₀ kChoice kChoice_kSpec L hdata

end ZInQ.Contrib.OneProof.GenuineSelmerW
