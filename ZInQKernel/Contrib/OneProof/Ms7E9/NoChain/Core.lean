import ZInQKernel.Contrib.OneProof.Ms7E9.NoChain.Model

/-!
# The address cores with the no-chain cores pinned to the genuine model of `C_∅`

Manuscript `diophantine_zq.tex`, Lemma `ex:arith-common-coordinate` (tex 4142–4194; tex 4150:
when `U_x = ∅` there is no chain), Lemma `ex:limits-inner-limit` (tex 4385–4451).

MS6's core family `Ms6Final.EmptyChain.CoreFamily6` has, at an address with `U_x = ∅`, a no-chain
core that the zero chain fills. Here:

* `CoreSlotGenuine` (data): at a no-chain core slot, the genuine pin `NoChainGenuine` of its core
  over the slot's base datum and family character; at a chain slot nothing new (the address core
  is unchanged);
* **`CoreGenuine9 core`** (data): the pin at every core slot of the family;
* `CoreGenuine9.noChain` (definition): the pin at a no-chain slot;
* **`CoreGenuine9.limitChain_eq`** (PROVED): at every no-chain core slot, the limit model is the
  limit of the genuine models of `C_∅` (and hence, by `NoChainGenuine.limCxL_eq`, so is the model
  of the start configuration of its slot).

The core family itself is MS6's: the adapter into MS6's no-chain core is the identity (the pin is
an added input on the same `core`).

Kinds: definitions, data and PROVED.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms7E9

open NumberField IsDedekindDomain Filter
open ZInQ.Manuscript ZInQ.Manuscript.RC ZInQ.Manuscript.RC.Wiring ZInQ.Contrib.CloudB3RC53
open ZInQ.Manuscript.RC.TateWiring ZInQ.Contrib.CloudB3E1RingClass
open ZInQ.Manuscript.RC.PrintsArith (SerreThm3 CMjInteger)
open ZInQ.Contrib.OneProof.GenuineSelmer ZInQ.Contrib.OneProof.GenuineSelmerW
open ZInQ.Contrib.OneProof.CommonCoordinateLeaf
open ZInQ.Contrib.OneProof.Ms2Final ZInQ.Contrib.OneProof.Ms4Address ZInQ.Contrib.OneProof.Ms4Final
open ZInQ.Contrib.OneProof.MsFinalGlue ZInQ.Contrib.OneProof.MsRetarget
open ZInQ.Contrib.OneProof.Ms3Interface ZInQ.Contrib.OneProof.Ms4Repair
open ZInQ.Manuscript.RC.Wiring.KernelFields
open ZInQ.Manuscript.RC.Limits (MilneADT_I_2_8)
open ZInQ.Manuscript.RC.Local (IwasawaGenerators)
open ZInQ.Manuscript.RC.Uniform (Lambda)
open ZInQ.Contrib.OneProof.Ms6Final.EmptyChain (CoreSlot CoreFamily6 idxDataK NoChainCore)

section Slot

variable {ℓ : ℕ} [(Ecurve ℓ).IsElliptic] {C : TateCoef (Ecurve ℓ)} {D : RCData ℓ} {F : Family}
  {x : Addr F.b} {Ψ : GenuineFamilyMovingCharacter C.K ℓ F.Q} {U : Ultrafilter ℕ}
  {hU : (U : Filter ℕ) ≤ cofinite} {h28 : MilneADT_I_2_8} {hI : IwasawaGenerators}

/-- **The genuine pin of a core slot** (tex 4150, 4385–4451): at a no-chain slot the genuine model
of `C_∅` behind its core (over the slot's base datum and family character); at a chain slot no new
datum. Kind: definition (data). -/
def CoreSlotGenuine : CoreSlot C D F x Ψ U hU h28 hI → Type 1
  | .chain _ _ => PUnit
  | .noChain Nc => NoChainGenuine D Ψ Nc

end Slot

section Family

variable {D₀ : ∀ ℓ : ℕ, ℤ → WData ℓ} {kSel : ℕ → ℤ → ℤ} {serre : SerreThm3} {cmj : CMjInteger}
  {milne : MilneADT_I_2_8} {iwasawa : IwasawaGenerators}

/-- **The genuine pins of the cores** (tex 4150, 4385–4451): at every admissible index with the
companion fact, every admissible family carrying a character and every address, the genuine pin of
the core slot. Kind: definition (data). -/
def CoreGenuine9 (core : CoreFamily6 D₀ kSel serre cmj milne iwasawa) : Type 1 :=
  ∀ (ℓ : ℕ) (h : ℤ) (hadm : Adm ℓ) (hcf : CompanionFact (idxDataK D₀ kSel ℓ h).toRCData)
    (F : Family)
    (hFa : F.Admissible (idxDataK D₀ kSel ℓ h).toRCData.S (idxDataK D₀ kSel ℓ h).toRCData.kfin)
    (hc : CharOver serre cmj hadm.1 (idxDataK D₀ kSel ℓ h).toRCData.kfin F) (x : Addr F.b),
    letI := pkg2_elliptic hadm.1
    letI := pkg2_full (postSupport3 D₀ kSel ℓ h 0) (postSupport3_six hadm.1)
    CoreSlotGenuine (core ℓ h hadm hcf F hFa hc x)

namespace CoreGenuine9

variable {core : CoreFamily6 D₀ kSel serre cmj milne iwasawa}

/-- **The pin at a no-chain core slot** (definition). -/
def noChain (gen : CoreGenuine9 core) {ℓ : ℕ} {h : ℤ} {hadm : Adm ℓ}
    {hcf : CompanionFact (idxDataK D₀ kSel ℓ h).toRCData} {F : Family}
    {hFa : F.Admissible (idxDataK D₀ kSel ℓ h).toRCData.S (idxDataK D₀ kSel ℓ h).toRCData.kfin}
    {hc : CharOver serre cmj hadm.1 (idxDataK D₀ kSel ℓ h).toRCData.kfin F} {x : Addr F.b}
    {Nc : letI := pkg2_elliptic hadm.1
      letI := pkg2_full (postSupport3 D₀ kSel ℓ h 0) (postSupport3_six hadm.1)
      NoChainCore (companionCoef ℓ (idxDataK D₀ kSel ℓ h).toRCData.kfin
        (postSupport3 D₀ kSel ℓ h 0)) F x famU famU_le}
    (hN : letI := pkg2_elliptic hadm.1
      letI := pkg2_full (postSupport3 D₀ kSel ℓ h 0) (postSupport3_six hadm.1)
      core ℓ h hadm hcf F hFa hc x = CoreSlot.noChain Nc) :
    letI := pkg2_elliptic hadm.1
    letI := pkg2_full (postSupport3 D₀ kSel ℓ h 0) (postSupport3_six hadm.1)
    NoChainGenuine (idxDataK D₀ kSel ℓ h).toRCData
      (Classical.choose hc).toGenuineFamilyMovingCharacter Nc :=
  letI := pkg2_elliptic hadm.1
  letI := pkg2_full (postSupport3 D₀ kSel ℓ h 0) (postSupport3_six hadm.1)
  by
    have g := gen ℓ h hadm hcf F hFa hc x
    rw [hN] at g
    exact g

/-- **At every no-chain core slot the limit model is the limit of the genuine models of `C_∅`**
(PROVED). -/
theorem limitChain_eq (gen : CoreGenuine9 core) {ℓ : ℕ} {h : ℤ} {hadm : Adm ℓ}
    {hcf : CompanionFact (idxDataK D₀ kSel ℓ h).toRCData} {F : Family}
    {hFa : F.Admissible (idxDataK D₀ kSel ℓ h).toRCData.S (idxDataK D₀ kSel ℓ h).toRCData.kfin}
    {hc : CharOver serre cmj hadm.1 (idxDataK D₀ kSel ℓ h).toRCData.kfin F} {x : Addr F.b}
    {Nc : letI := pkg2_elliptic hadm.1
      letI := pkg2_full (postSupport3 D₀ kSel ℓ h 0) (postSupport3_six hadm.1)
      NoChainCore (companionCoef ℓ (idxDataK D₀ kSel ℓ h).toRCData.kfin
        (postSupport3 D₀ kSel ℓ h 0)) F x famU famU_le}
    (hN : letI := pkg2_elliptic hadm.1
      letI := pkg2_full (postSupport3 D₀ kSel ℓ h 0) (postSupport3_six hadm.1)
      core ℓ h hadm hcf F hFa hc x = CoreSlot.noChain Nc) :
    letI := pkg2_elliptic hadm.1
    letI := pkg2_full (postSupport3 D₀ kSel ℓ h 0) (postSupport3_six hadm.1)
    limitChain Nc.c famU = limitChain (gen.noChain hN).genMats famU :=
  letI := pkg2_elliptic hadm.1
  letI := pkg2_full (postSupport3 D₀ kSel ℓ h 0) (postSupport3_six hadm.1)
  (gen.noChain hN).limitChain_eq

end CoreGenuine9

end Family

end ZInQ.Contrib.OneProof.Ms7E9
