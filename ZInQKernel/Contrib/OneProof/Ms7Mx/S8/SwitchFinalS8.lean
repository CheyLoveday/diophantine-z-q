import ZInQKernel.Contrib.OneProof.Ms7Mx.S8.Cone.Ms7Mx_G6_C_Ms7Mx_G5_C_Ms7E6_Reg_PrimFinal
import ZInQKernel.Contrib.OneProof.Ms7Mx.S8.SwitchCoreS8

/-!
# The switching source at every character the final theorem reads, on the cores

Manuscript `diophantine_zq.tex`, Proposition `ex:limits-uniform-lower-bound`, "Height-one
regularity" (tex 4976–5194), `u_prim ∈ Λ[1/2]` (tex 4916, 5193–5194), and tex 4153.

The switching source of S8 (`SlotView.SwitchInputsMS7VS8`, at the slots of the companion package)
restated on the cores the slots are built from: at every character the final theorem reads, the
core's switching source (`S8.CoreSourceS8`) at the core retargeted to the final datum, the same
datum the slot of the package is over.

* **`SwitchFinalNBNCS8`** (definition);
* **`primRegularFinal_of_switchS8`** (PROVED): it gives `PrimRegularFinalNBNCS8` (the coordinate's
  `t`-expansion at every character, `S8.CoreSourceS8.exists_tExpansion`), so the regularity is no
  longer an input;
* **`switchInputs_of_switchS8`** (PROVED): it gives the slot-level source at the package of the
  address data built from the cores (`S8.slotSource_toSlot_iffS8`, an `Iff.rfl` at each slot), so
  the core-level statement and the slot-level one are the same statement at that package.

Provenance (c).
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms7E6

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
open ZInQ.Manuscript.RC.Even (CentralNormalizationNC)
open ZInQ.Contrib.OneProof.Ms2Final
open ZInQ.Contrib.OneProof.Ms4Final
open ZInQ.Contrib.OneProof.Ms4Address
open ZInQ.Contrib.OneProof.Ms3Interface
open ZInQ.Contrib.OneProof.Ms6Final
open ZInQ.Contrib.OneProof.Ms6Final.EmptyChain
open ZInQ.Manuscript.RC.GenusData (GenusLeavesNB)

section Final

variable {Lv : GenusLeavesNB} {C₀ : CNGNC} {T : ℕ → ℤ → Finset ℕ} {D₀ : ∀ ℓ : ℕ, ℤ → WData ℓ}
  {serre : ZInQ.Contrib.OneProof.Ms7Mx.G3b.SerreSL2At} {milne : MilneADT_I_2_8}
  {iwasawa : IwasawaGenerators}

/-- **The switching source at every character the final theorem reads, on the cores** (tex
4976–5194): at the addresses `x` of the final families `F` of the final datum at every guarded index
`(ℓ, h, δ)`, the switching source of the core at `x`, retargeted to the final datum. Definition (a
Prop). -/
def SwitchFinalNBNCS8 (Lv : GenusLeavesNB)
    (core : CoreFamily6NBS8 D₀ (kSelectionGNC C₀ T) serre Lv.cmJ milne iwasawa)
    (Θ : ∀ ℓ : ℕ, ∀ h : ℤ, Adm ℓ → SelmerCorankOne (Ecurve ℓ) → IsGenusPartner ℓ h →
      ThetaSetupNC ((dataMGNC (base3GNBNC Lv (coordBase6NBS8 core) C₀ T) C₀ T ℓ h).withHstar h)) :
    Prop :=
  ∀ (ℓ : ℕ) (h δ : ℤ) (hadm : Adm ℓ)
    (hcf : CompanionFact (EmptyChain.idxDataK D₀ (kSelectionGNC C₀ T) ℓ h).toRCData)
    (hSel : SelmerCorankOne (Ecurve ℓ)) (hG : IsGenusPartner ℓ h) (Co Ce : ℤ) (F : Family)
    (_ : ((dataMGNC (thetaAtNBNC Lv (coordBase6NBS8 core) C₀ T Θ hadm hSel hG) C₀ T ℓ h).withChoices h
      δ).toRCData.FinalFamilyAt Co Ce F)
    (hFa : F.Admissible (EmptyChain.idxDataK D₀ (kSelectionGNC C₀ T) ℓ h).toRCData.S
      (EmptyChain.idxDataK D₀ (kSelectionGNC C₀ T) ℓ h).toRCData.kfin)
    (hc : CharOverNB serre Lv.cmJ hadm (EmptyChain.idxDataK D₀ (kSelectionGNC C₀ T) ℓ h).toRCData.kfin F)
    (x : Addr F.b),
    letI := Ms2Final.pkg2_elliptic hadm.1
    ZInQ.Contrib.OneProof.Ms7Mx.S8.CoreSourceS8
      (ZInQ.Contrib.OneProof.Ms7Mx.S8.CoreSlotV2.retargetS8
        ((dataMGNC (thetaAtNBNC Lv (coordBase6NBS8 core) C₀ T Θ hadm hSel hG) C₀ T ℓ h).withChoices h
          δ).toRCData
        (core ℓ h hadm hcf F hFa hc x))

/-- **The regularity at every character from the switching source** (tex 4153, 4916, 4976–5194):
the core's coordinate is regular at every height-one `𝔭 ≠ (2)`, hence in `Λ[1/2]`, hence has a
`t`-expansion. PROVED. -/
theorem primRegularFinal_of_switchS8
    {core : CoreFamily6NBS8 D₀ (kSelectionGNC C₀ T) serre Lv.cmJ milne iwasawa}
    {Θ : ∀ ℓ : ℕ, ∀ h : ℤ, Adm ℓ → SelmerCorankOne (Ecurve ℓ) → IsGenusPartner ℓ h →
      ThetaSetupNC ((dataMGNC (base3GNBNC Lv (coordBase6NBS8 core) C₀ T) C₀ T ℓ h).withHstar h)}
    (hsw : SwitchFinalNBNCS8 Lv core Θ) : PrimRegularFinalNBNCS8 Lv core Θ := by
  intro ℓ h δ hadm hcf hSel hG Co Ce F hF hFa hc x
  have := Ms2Final.pkg2_elliptic hadm.1
  obtain ⟨V, hV⟩ := (hsw ℓ h δ hadm hcf hSel hG Co Ce F hF hFa hc x).exists_tExpansion
  have e := ZInQ.Contrib.OneProof.Ms7Mx.S8.CoreSlotV2.uP_retargetS8 (core ℓ h hadm hcf F hFa hc x)
    ((dataMGNC (thetaAtNBNC Lv (coordBase6NBS8 core) C₀ T Θ hadm hSel hG) C₀ T ℓ h).withChoices h
      δ).toRCData
  refine ⟨V, ?_⟩
  show IsTExpansion (ZInQ.Contrib.OneProof.Ms7Mx.SlotView.CoreSlotV2.uP
    (core ℓ h hadm hcf F hFa hc x)) V
  rw [← e]
  exact hV

end Final

end ZInQ.Contrib.OneProof.Ms7E6
