import ZInQKernel.Contrib.OneProof.Ms6Final.Final
import ZInQKernel.Contrib.OneProof.Ms7E6.Reg.PrimChar

/-!
# The slot address data and Theorem 5.3 with regularity asked only at the characters read

Manuscript `diophantine_zq.tex`, Lemma `ex:arith-common-coordinate` (tex 4142–4156; tex
4153–4154: "At any character where the primitive coordinate is regular at `t = 0`, this identity
preserves its central valuation and vanishing"), Lemma `ex:limits-inner-limit` (tex 4385–4451),
Proposition `ex:limits-uniform-lower-bound` (tex 4909–4926, 4976–5194), Theorem 5.3
(tex 2403–2446).

The consumers of the core-level `CorePrimRegular6` are `coreRegular6_of_unit` (through
`coordBase6_uPrim`, `coordBase6_uTilde`), `w6hAddrData_ofCore6`, `ms6_postAddr` and the final
theorem. Each reads the regularity of a core only at the characters where it builds a slot: the
addresses `x` of the FINAL families `F` (`FinalFamilyAt`) of the final datum at an index
`(ℓ, h, δ)`. Here:

* **`w6hAddrData_ofCore6R`** (definition): the slot address data from the cores, with the
  regularity and the unit identity asked only at the characters of the final families of the
  datum (`CorePrimRegularAt`, `CoreUnitAt`);
* `PrimRegularFinal`, `UnitFinal` (Props): those per-character hypotheses at every guarded index;
  `primRegularFinal_of_corePrimRegular6`, `unitFinal_of_coreUnitIdentity6` (PROVED): they follow
  from the core-level ones; `primRegularFinal_of_mem_lambdaHalf` (PROVED): from `u_prim ∈ Λ[1/2]`
  at those characters (tex 4916);
* **`restrictedConverseGenuine_of_leavesMS6R`** (PROVED): Theorem 5.3 with `hP`, `hε` replaced by
  the per-character `PrimRegularFinal`, `UnitFinal`;
* **`restrictedConverseGenuine_of_leavesMS6_viaR`** (PROVED): the binders of the MS6 theorem give
  those of the new edition with the SAME leaves `L` (the slot data agree definitionally), so the
  new edition is not stronger.

Kinds: definitions and PROVED.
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
open ZInQ.Manuscript.RC.Uniform (Lambda lambdaHalfToFrac)
open ZInQ.Manuscript.RC.Even (CentralNormalization)
open ZInQ.Contrib.OneProof.Ms2Final
open ZInQ.Contrib.OneProof.Ms4Final
open ZInQ.Contrib.OneProof.Ms4Address
open ZInQ.Contrib.OneProof.Ms3Interface
open ZInQ.Contrib.OneProof.Ms6Final
open ZInQ.Contrib.OneProof.Ms6Final.EmptyChain
open ZInQ.Manuscript.RC.GenusData (GenusLeaves)

/-! ## The slot address data with per-character regularity -/

section Addr

variable {D₀ : ∀ ℓ : ℕ, ℤ → WData ℓ} {kSel : ℕ → ℤ → ℤ} {serre : SerreThm3} {cmj : CMjInteger}
  {milne : MilneADT_I_2_8} {iwasawa : IwasawaGenerators}

/-- **The slot address data from the cores, with regularity at the characters read** (tex
3877–3892, 4142–4194, 4385–4451): as `w6hAddrData_ofCore6`, with the core-level regularity
replaced by the regularity (`hP`) and the unit identity at the characters with an unused prime
(`hε`), asked only at the addresses of the final families of the datum. Kind: definition. -/
def w6hAddrData_ofCore6R (core : CoreFamily6 D₀ kSel serre cmj milne iwasawa)
    {D : ∀ ℓ : ℕ, ℤ → WData ℓ} {ℓ : ℕ} {h δ : ℤ}
    (hDp : (D ℓ h).uPrim = (coordBase6 core ℓ h).uPrim)
    (hDt : (D ℓ h).uTilde = (coordBase6 core ℓ h).uTilde) (hadm : Adm ℓ)
    (hcf : CompanionFact (EmptyChain.idxDataK D₀ kSel ℓ h).toRCData)
    (hP : ∀ (Co Ce : ℤ) (F : Family)
      (_ : ((canonDataK D kSel ℓ h).withChoices h δ).toRCData.FinalFamilyAt Co Ce F)
      (hFa : F.Admissible (EmptyChain.idxDataK D₀ kSel ℓ h).toRCData.S (EmptyChain.idxDataK D₀ kSel ℓ h).toRCData.kfin)
      (hc : CharOver serre cmj hadm.1 (EmptyChain.idxDataK D₀ kSel ℓ h).toRCData.kfin F) (x : Addr F.b),
      CorePrimRegularAt core ℓ h hadm hcf F hFa hc x)
    (hε : ∀ (Co Ce : ℤ) (F : Family)
      (_ : ((canonDataK D kSel ℓ h).withChoices h δ).toRCData.FinalFamilyAt Co Ce F)
      (hFa : F.Admissible (EmptyChain.idxDataK D₀ kSel ℓ h).toRCData.S (EmptyChain.idxDataK D₀ kSel ℓ h).toRCData.kfin)
      (hc : CharOver serre cmj hadm.1 (EmptyChain.idxDataK D₀ kSel ℓ h).toRCData.kfin F) (x : Addr F.b),
      (unusedAt F x).Nonempty → CoreUnitAt core ℓ h hadm hcf F hFa hc x)
    (hodd : ¬ ((canonDataK D kSel ℓ h).withChoices h δ).OddEmptyUnit)
    (hS2N : ∀ p : ℕ, p.Prime → p ∣ 2 * newformLevel (Ecurve ℓ) →
      p ∈ ((canonDataK D kSel ℓ h).withChoices h δ).toRCData.S)
    (companion : CompanionLeaf ((canonDataK D kSel ℓ h).withChoices h δ))
    (hES : EichlerShimuraReduction) :
    letI := pkg2_elliptic hadm.1
    letI := pkg2_full (postSupport3 D kSel ℓ h δ) (postSupport3_six hadm.1)
    W6hAddrDataE ((canonDataK D kSel ℓ h).withChoices h δ)
      (companionFactSeven_of_companionLeaf companion hodd) hS2N serre cmj hadm.1
      (frobTrace3 hES ℓ) milne iwasawa (postSupport3 D kSel ℓ h δ) :=
  letI := pkg2_elliptic hadm.1
  letI := pkg2_full (postSupport3 D kSel ℓ h δ) (postSupport3_six hadm.1)
  fun Co Ce F hF x =>
    have hc : CharOver serre cmj hadm.1 (EmptyChain.idxDataK D₀ kSel ℓ h).toRCData.kfin F :=
      w6h_exists_charT_over (companionFactSeven_of_companionLeaf companion hodd) hS2N hF.1 serre
        cmj hadm.1 (frobTrace3 hES ℓ)
    ((core ℓ h hadm hcf F hF.1 hc x).retarget
        ((canonDataK D kSel ℓ h).withChoices h δ).toRCData).toSlot
      (by
        have key := coordBase6_uPrim_at core h hadm hcf hF.1 hc x (hP Co Ce F hF hF.1 hc x)
        rw [← hDp] at key
        change IsTExpansion (core ℓ h hadm hcf F hF.1 hc x).uP ((D ℓ h).uPrim F x) at key
        rw [← CoreSlot.uP_retarget (core ℓ h hadm hcf F hF.1 hc x)
          ((canonDataK D kSel ℓ h).withChoices h δ).toRCData] at key
        exact key)
      (by
        have hu : CoreUnitAt core ℓ h hadm hcf F hF.1 hc x := by
          by_cases hne : (unusedAt F x).Nonempty
          · exact hε Co Ce F hF hF.1 hc x hne
          · exact coreUnitAt_of_nil core (Finset.not_nonempty_iff_eq_empty.mp hne)
        have key := coordBase6_uTilde_at core h hadm hcf hF.1 hc x (hP Co Ce F hF hF.1 hc x) hu
        rw [← hDt] at key
        change IsTExpansion (core ℓ h hadm hcf F hF.1 hc x).uT ((D ℓ h).uTilde F x) at key
        rw [← CoreSlot.uT_retarget (core ℓ h hadm hcf F hF.1 hc x)
          ((canonDataK D kSel ℓ h).withChoices h δ).toRCData] at key
        exact key)

end Addr

/-! ## The per-character hypotheses of the final theorem -/

section Final

variable {Lv : GenusLeaves} {C₀ : CNG} {T : ℕ → ℤ → Finset ℕ} {D₀ : ∀ ℓ : ℕ, ℤ → WData ℓ}
  {serre : SerreThm3} {milne : MilneADT_I_2_8} {iwasawa : IwasawaGenerators}

/-- **Regularity at `t = 0` at every character the final theorem reads** (the hypothesis of tex
4153 at the addresses `x` of the final families `F` of the final datum at every guarded index
`(ℓ, h, δ)`). Definition (a Prop). -/
def PrimRegularFinal (Lv : GenusLeaves)
    (core : CoreFamily6 D₀ (kSelectionG C₀ T) serre Lv.cmJ milne iwasawa)
    (Θ : ∀ ℓ : ℕ, ∀ h : ℤ, Adm ℓ → SelmerCorankOne (Ecurve ℓ) → IsGenusPartner ℓ h →
      ThetaSetup ((dataMG (base3G Lv (coordBase6 core) C₀ T) C₀ T ℓ h).withHstar h)) : Prop :=
  ∀ (ℓ : ℕ) (h δ : ℤ) (hadm : Adm ℓ)
    (hcf : CompanionFact (EmptyChain.idxDataK D₀ (kSelectionG C₀ T) ℓ h).toRCData)
    (hSel : SelmerCorankOne (Ecurve ℓ)) (hG : IsGenusPartner ℓ h) (Co Ce : ℤ) (F : Family)
    (_ : ((dataMG (thetaAt Lv (coordBase6 core) C₀ T Θ hadm hSel hG) C₀ T ℓ h).withChoices h
      δ).toRCData.FinalFamilyAt Co Ce F)
    (hFa : F.Admissible (EmptyChain.idxDataK D₀ (kSelectionG C₀ T) ℓ h).toRCData.S
      (EmptyChain.idxDataK D₀ (kSelectionG C₀ T) ℓ h).toRCData.kfin)
    (hc : CharOver serre Lv.cmJ hadm.1 (EmptyChain.idxDataK D₀ (kSelectionG C₀ T) ℓ h).toRCData.kfin F)
    (x : Addr F.b),
    CorePrimRegularAt core ℓ h hadm hcf F hFa hc x

/-- **The unit identity at every character the final theorem reads with an unused prime**
(tex 4150–4152). Definition (a Prop). -/
def UnitFinal (Lv : GenusLeaves)
    (core : CoreFamily6 D₀ (kSelectionG C₀ T) serre Lv.cmJ milne iwasawa)
    (Θ : ∀ ℓ : ℕ, ∀ h : ℤ, Adm ℓ → SelmerCorankOne (Ecurve ℓ) → IsGenusPartner ℓ h →
      ThetaSetup ((dataMG (base3G Lv (coordBase6 core) C₀ T) C₀ T ℓ h).withHstar h)) : Prop :=
  ∀ (ℓ : ℕ) (h δ : ℤ) (hadm : Adm ℓ)
    (hcf : CompanionFact (EmptyChain.idxDataK D₀ (kSelectionG C₀ T) ℓ h).toRCData)
    (hSel : SelmerCorankOne (Ecurve ℓ)) (hG : IsGenusPartner ℓ h) (Co Ce : ℤ) (F : Family)
    (_ : ((dataMG (thetaAt Lv (coordBase6 core) C₀ T Θ hadm hSel hG) C₀ T ℓ h).withChoices h
      δ).toRCData.FinalFamilyAt Co Ce F)
    (hFa : F.Admissible (EmptyChain.idxDataK D₀ (kSelectionG C₀ T) ℓ h).toRCData.S
      (EmptyChain.idxDataK D₀ (kSelectionG C₀ T) ℓ h).toRCData.kfin)
    (hc : CharOver serre Lv.cmJ hadm.1 (EmptyChain.idxDataK D₀ (kSelectionG C₀ T) ℓ h).toRCData.kfin F)
    (x : Addr F.b),
    (unusedAt F x).Nonempty → CoreUnitAt core ℓ h hadm hcf F hFa hc x

/-- The core-level regularity gives the per-character one. PROVED. -/
theorem primRegularFinal_of_corePrimRegular6
    {core : CoreFamily6 D₀ (kSelectionG C₀ T) serre Lv.cmJ milne iwasawa}
    {Θ : ∀ ℓ : ℕ, ∀ h : ℤ, Adm ℓ → SelmerCorankOne (Ecurve ℓ) → IsGenusPartner ℓ h →
      ThetaSetup ((dataMG (base3G Lv (coordBase6 core) C₀ T) C₀ T ℓ h).withHstar h)}
    (hP : CorePrimRegular6 core) : PrimRegularFinal Lv core Θ :=
  fun ℓ h _ hadm hcf _ _ _ _ F _ hFa hc x => hP ℓ h hadm hcf F hFa hc x

/-- The core-level unit identity gives the per-character one. PROVED. -/
theorem unitFinal_of_coreUnitIdentity6
    {core : CoreFamily6 D₀ (kSelectionG C₀ T) serre Lv.cmJ milne iwasawa}
    {Θ : ∀ ℓ : ℕ, ∀ h : ℤ, Adm ℓ → SelmerCorankOne (Ecurve ℓ) → IsGenusPartner ℓ h →
      ThetaSetup ((dataMG (base3G Lv (coordBase6 core) C₀ T) C₀ T ℓ h).withHstar h)}
    (hε : CoreUnitIdentity6 core) : UnitFinal Lv core Θ :=
  fun ℓ h _ hadm hcf _ _ _ _ F _ hFa hc x hne => hε ℓ h hadm hcf F hFa hc x hne

/-- **The per-character regularity from `u_prim ∈ Λ[1/2]` at the characters read** (tex 4916,
the conclusion of the height-one regularity, tex 5191–5194). PROVED. -/
theorem primRegularFinal_of_mem_lambdaHalf
    {core : CoreFamily6 D₀ (kSelectionG C₀ T) serre Lv.cmJ milne iwasawa}
    {Θ : ∀ ℓ : ℕ, ∀ h : ℤ, Adm ℓ → SelmerCorankOne (Ecurve ℓ) → IsGenusPartner ℓ h →
      ThetaSetup ((dataMG (base3G Lv (coordBase6 core) C₀ T) C₀ T ℓ h).withHstar h)}
    (hmem : ∀ (ℓ : ℕ) (h δ : ℤ) (hadm : Adm ℓ)
      (hcf : CompanionFact (EmptyChain.idxDataK D₀ (kSelectionG C₀ T) ℓ h).toRCData)
      (hSel : SelmerCorankOne (Ecurve ℓ)) (hG : IsGenusPartner ℓ h) (Co Ce : ℤ) (F : Family)
      (_ : ((dataMG (thetaAt Lv (coordBase6 core) C₀ T Θ hadm hSel hG) C₀ T ℓ h).withChoices h
        δ).toRCData.FinalFamilyAt Co Ce F)
      (hFa : F.Admissible (EmptyChain.idxDataK D₀ (kSelectionG C₀ T) ℓ h).toRCData.S
        (EmptyChain.idxDataK D₀ (kSelectionG C₀ T) ℓ h).toRCData.kfin)
      (hc : CharOver serre Lv.cmJ hadm.1 (EmptyChain.idxDataK D₀ (kSelectionG C₀ T) ℓ h).toRCData.kfin F)
      (x : Addr F.b),
      core.uP ℓ h hadm hcf F hFa hc x ∈ lambdaHalfToFrac.range) :
    PrimRegularFinal Lv core Θ :=
  fun ℓ h δ hadm hcf hSel hG Co Ce F hF hFa hc x =>
    corePrimRegularAt_of_mem_lambdaHalf core (hmem ℓ h δ hadm hcf hSel hG Co Ce F hF hFa hc x)

end Final

/-- **Theorem 5.3 with regularity asked only at the characters read** (PROVED): as
`Ms6Final.restrictedConverseGenuine_of_leavesMS6`, with `hP : CorePrimRegular6 core` and
`hε : CoreUnitIdentity6 core` replaced by `PrimRegularFinal` and `UnitFinal` (the addresses of the
final families of the final datum at every guarded index), and the slot address data built by
`w6hAddrData_ofCore6R`. -/
theorem restrictedConverseGenuine_of_leavesMS6R (Lv : GenusLeaves)
    (hBFH : Nonvanishing.BFHNonvanishing)
    (hWN : PrintsAnalytic.WaldspurgerNonvanishing) (hW : PrintsAnalytic.WaldspurgerCor2)
    (hR : AppE.RamseyAlgebraicModel)
    (C₀ : ∀ ℓ : ℕ, 0 < ℓ → CentralNormalization (Ecurve ℓ)) (T : ℕ → ℤ → Finset ℕ)
    (D₀ : ∀ ℓ : ℕ, ℤ → WData ℓ)
    (serre : SerreThm3) (milne : MilneADT_I_2_8) (iwasawa : IwasawaGenerators)
    (hES : EichlerShimuraReduction)
    (core : CoreFamily6 D₀ (kSelectionG C₀ T) serre Lv.cmJ milne iwasawa)
    (Θ : ∀ ℓ : ℕ, ∀ h : ℤ, Adm ℓ → SelmerCorankOne (Ecurve ℓ) → IsGenusPartner ℓ h →
      ThetaSetup ((dataMG (base3G Lv (coordBase6 core) C₀ T) C₀ T ℓ h).withHstar h))
    (hP : PrimRegularFinal Lv core Θ) (hε : UnitFinal Lv core Θ)
    (pins : SetupPins3G Lv (coordBase6 core) C₀ T Θ)
    (hTa : ∀ ℓ : ℕ, ∀ h : ℤ, T ℓ h ⊆ avoidSet ℓ h)
    (L : RCLeavesMS6 Lv hWN hW hR (coordBase6 core) C₀ T Θ pins serre milne iwasawa hES
      (fun ℓ h δ hadm hcf hSel hG hodd hS2N c =>
        w6hAddrData_ofCore6R core
          (D := pinLstarG (thetaAt Lv (coordBase6 core) C₀ T Θ hadm hSel hG) C₀)
          rfl rfl hadm hcf (hP ℓ h δ hadm hcf hSel hG) (hε ℓ h δ hadm hcf hSel hG)
          hodd hS2N c hES)) :
    RestrictedConverseGenuine :=
  restrictedConverseGenuine_of_leavesMS6gen Lv hBFH hWN hW hR (coordBase6 core)
    C₀ T Θ pins hTa serre milne iwasawa hES _ L

/-- **The new edition is not stronger** (PROVED): the binders of
`Ms6Final.restrictedConverseGenuine_of_leavesMS6`, with the SAME leaves `L`, give the conclusion
through `restrictedConverseGenuine_of_leavesMS6R` (the per-character hypotheses from the
core-level ones; the two slot address data agree definitionally, their pins being proofs). -/
theorem restrictedConverseGenuine_of_leavesMS6_viaR (Lv : GenusLeaves)
    (hBFH : Nonvanishing.BFHNonvanishing)
    (hWN : PrintsAnalytic.WaldspurgerNonvanishing) (hW : PrintsAnalytic.WaldspurgerCor2)
    (hR : AppE.RamseyAlgebraicModel)
    (C₀ : ∀ ℓ : ℕ, 0 < ℓ → CentralNormalization (Ecurve ℓ)) (T : ℕ → ℤ → Finset ℕ)
    (D₀ : ∀ ℓ : ℕ, ℤ → WData ℓ)
    (serre : SerreThm3) (milne : MilneADT_I_2_8) (iwasawa : IwasawaGenerators)
    (hES : EichlerShimuraReduction)
    (core : CoreFamily6 D₀ (kSelectionG C₀ T) serre Lv.cmJ milne iwasawa)
    (hP : CorePrimRegular6 core) (hε : CoreUnitIdentity6 core)
    (Θ : ∀ ℓ : ℕ, ∀ h : ℤ, Adm ℓ → SelmerCorankOne (Ecurve ℓ) → IsGenusPartner ℓ h →
      ThetaSetup ((dataMG (base3G Lv (coordBase6 core) C₀ T) C₀ T ℓ h).withHstar h))
    (pins : SetupPins3G Lv (coordBase6 core) C₀ T Θ)
    (hTa : ∀ ℓ : ℕ, ∀ h : ℤ, T ℓ h ⊆ avoidSet ℓ h)
    (L : RCLeavesMS6 Lv hWN hW hR (coordBase6 core) C₀ T Θ pins serre milne
      iwasawa hES
      (fun ℓ h δ hadm hcf hSel hG hodd hS2N c =>
        ms6_postAddr (ℓ := ℓ) (h := h) (δ := δ) Lv core
          (coreRegular6_of_unit core hP hε) Θ hadm hcf hSel hG hodd hS2N c hES)) :
    RestrictedConverseGenuine :=
  restrictedConverseGenuine_of_leavesMS6R Lv hBFH hWN hW hR C₀ T D₀ serre milne iwasawa hES core
    Θ (primRegularFinal_of_corePrimRegular6 (Lv := Lv) (Θ := Θ) hP)
    (unitFinal_of_coreUnitIdentity6 (Lv := Lv) (Θ := Θ) hε) pins hTa L

end ZInQ.Contrib.OneProof.Ms7E6
