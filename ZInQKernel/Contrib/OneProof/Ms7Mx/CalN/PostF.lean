import ZInQKernel.Contrib.OneProof.Ms7Mx.CalN.Post
import ZInQKernel.Contrib.OneProof.Ms7Mx.CalN.AddressF

/-!
# The post leaves of edition MS7.5 on `RIPrintsM`, with Milne's identity under the finiteness of Ш

Manuscript `diophantine_zq.tex`, Theorem 5.3 (tex 2403–2446), the calibration (tex 3987–4141).

The field `cal` of `Ms7Mx.CalN.PostLeavesMS75MN` asks at every address the per-address inputs
`Ms6AddressInputs`, whose Milne identity is asserted without the finiteness of Ш. Here:

* `PostLeavesMS75MF` (definition, data): the binders and fields of `PostLeavesMS75MN`, with `cal`
  asking `Ms7Mx.CalN.Ms6AddressInputsF` (Milne's identity under the finiteness of
  `Ш(E^{(h_x)})[2^∞]` and `Ш(E^{(h_x k)})[2^∞]`);
* **`PostLeavesMS75MF.toMN`** (definition): the post leaves `PostLeavesMS75MN`, `cal` through
  `Ms6AddressInputsF.toM` (the finiteness supplied at each address from the prints `Pr` and the
  address's analytic ranks);
* `PostLeavesMS75MN.toF` (definition) and **`PostLeavesMS75MN.toF_toMN`** (PROVED): the post
  leaves of G2′ give the new ones, and back.

Kinds: definitions and PROVED.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms7Mx.CalN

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
open ZInQ.Manuscript.RC.AddressGenuine (OddDensityModels EvenDensityModels KSplitSeed)
open ZInQ.Manuscript.RC.CompanionUnit (Selection finalSupport)
open ZInQ.Manuscript.RC.Even (CentralNormalization)
open ZInQ.Manuscript.RC.PrintsAnalytic (ModularNewform)
open ZInQ.Contrib.RC53Assist.DiskOrders (MordellWeilNumberFieldPrint)
open ZInQ.Manuscript.RC.Ms2Constituents (ModularGaloisLeaves)
open ZInQ.Manuscript.RC.CalibrationLeaf
open ZInQ.Contrib.OneProof.Ms2Calibration (cEE)
open ZInQ.Contrib.OneProof.Ms2Calibration.Blocks (FrobeniusTateTracePrint TateInertiaTrivialPrint)
open ZInQ.Contrib.OneProof.Ms2Final
open ZInQ.Contrib.OneProof.Ms3Interface
open ZInQ.Contrib.OneProof.Ms3OddMin
open ZInQ.Contrib.OneProof.Ms3Calibration (TwistTorsionUniform ms3_rankOne
  KcEmbeddingComparison KcPlaceComparisonS)
open ZInQ.Contrib.OneProof.Ms3HalfWeight (ThetaMultiplierLaw ShimuraUnaryTheta)
open ZInQ.Contrib.OneProof.Ms4Final
open ZInQ.Contrib.OneProof.Ms6Final.EmptyChain
open ZInQ.Contrib.OneProof.Ms7Final
open ZInQ.Contrib.OneProof.Ms75Final (BaseZeroLeafE9Mx)
open ZInQ.Contrib.OneProof.Ms7Mx.RSV (RIPrintsM PostLeavesMS75M)

section Post

variable {D : ∀ ℓ : ℕ, ℤ → WData ℓ} {kSel : ℕ → ℤ → ℤ} {ℓ : ℕ} {h δ : ℤ}

/-- **The post leaves of edition MS7.5 on `RIPrintsM`, with Milne's identity under the
finiteness of Ш** (definition, data): the binders and the fields of `PostLeavesMS75MN`, with
the per-address calibration inputs `Ms6AddressInputsF` (`cal`). -/
structure PostLeavesMS75MF (mgl : ModularGaloisLeaves) (hℓ : 0 < ℓ)
    (hodd : ¬ ((canonDataK D kSel ℓ h).withChoices h δ).OddEmptyUnit)
    (hS2N : ∀ p : ℕ, p.Prime → p ∣ 2 * newformLevel (Ecurve ℓ) →
      p ∈ ((canonDataK D kSel ℓ h).withChoices h δ).toRCData.S)
    (companion : CompanionLeaf ((canonDataK D kSel ℓ h).withChoices h δ))
    (J : OddStagedInstance ((canonDataK D kSel ℓ h).withChoices h δ))
    (hJB : supportOfK kSel ℓ h ⊆ J.B) {C₀ : CentralNormalization (Ecurve ℓ)}
    {Sold Tr : Finset ℕ} {hstar : ℤ} (A : Selection C₀ Sold Tr hstar)
    (hkA : ((canonDataK D kSel ℓ h).withChoices h δ).kfin = A.k)
    (hS : finalSupport ℓ Sold Tr hstar A.k ⊆ supportOfK kSel ℓ h)
    (hM : ModularNewform) (hadm : Adm ℓ) (Pr : Prints)
    (serre : ZInQ.Manuscript.RC.PrintsArith.SerreThm3)
    (cmj : ZInQ.Manuscript.RC.PrintsArith.CMjInteger)
    (milne : MilneADT_I_2_8) (iwasawa : IwasawaGenerators) (hMW : MordellWeilNumberFieldPrint)
    (riPrints : RIPrintsM) (hES : EichlerShimuraReduction)
    (hK1 : ZInQ.Manuscript.RC.KummerCorankOneGlue) (B : CalibrationBookProps)
    (addr : letI := pkg2_elliptic hℓ
      letI := pkg2_full (postSupport3 D kSel ℓ h δ) (postSupport3_six hℓ)
      W6hAddrDataE ((canonDataK D kSel ℓ h).withChoices h δ)
        (companionFactSeven_of_companionLeaf companion hodd) hS2N serre cmj hℓ (frobTrace3 hES ℓ)
        milne iwasawa (postSupport3 D kSel ℓ h δ)) :
    Type 1 where
  /-- MANUSCRIPT (Lemma 9.7, Proposition 9.8, tex 5208–5645): the clearing inputs over the slot
  package (the source, the budget (5.7) and the transport), for some budget constants -/
  clrIn : letI := pkg2_elliptic hℓ
    letI := pkg2_full (postSupport3 D kSel ℓ h δ) (postSupport3_six hℓ)
    ∃ dK hK tK : ℕ, Ms7Mx.E3.ClearingInputsE3
      (w6hPkgE (companionFactSeven_of_companionLeaf companion hodd) hS2N serre cmj hℓ
        (frobTrace3 hES ℓ) milne iwasawa (postSupport3 D kSel ℓ h δ) addr)
      (cEE serre cmj hℓ) dK hK tK
  /-- base zero at every final family at the slot of the address `0`, with the stage comparisons
  at chain slots built from the cited leaf (tex 4330–4376) -/
  rep : letI := pkg2_elliptic hℓ
    letI := pkg2_full (postSupport3 D kSel ℓ h δ) (postSupport3_six hℓ)
    BaseZeroLeafE9Mx
      (w6hPkgE (companionFactSeven_of_companionLeaf companion hodd) hS2N serre cmj hℓ
        (frobTrace3 hES ℓ) milne iwasawa (postSupport3 D kSel ℓ h δ) addr)
      (companionFactSeven_of_companionLeaf companion hodd)
      (Ms7Mx.Small.levelSupport3_of_modularNewform hM) hadm
  /-- MANUSCRIPT (Proposition 9.6, tex 4976–5199): as in `PostLeavesMS7` -/
  sw : letI := pkg2_elliptic hℓ
    letI := pkg2_full (postSupport3 D kSel ℓ h δ) (postSupport3_six hℓ)
    SwitchInputsMS7
      (w6hPkgE (companionFactSeven_of_companionLeaf companion hodd) hS2N serre cmj hℓ
        (frobTrace3 hES ℓ) milne iwasawa (postSupport3 D kSel ℓ h δ) addr)
  /-- the valuation of the fixed multiplier -/
  vL : ℤ
  /-- it is nonnegative -/
  hvL : 0 ≤ vL
  /-- the per-address calibration inputs (tex 3987–4141), Milne's identity under the finiteness
  of Ш -/
  cal : letI := pkg2_elliptic hℓ
    letI := pkg2_full (postSupport3 D kSel ℓ h δ) (postSupport3_six hℓ)
    ∀ Co Ce : ℤ, ∀ F : Family,
      ∀ hF : ((canonDataK D kSel ℓ h).withChoices h δ).toRCData.FinalFamilyAt Co Ce F,
      ∀ x : Addr F.b, ∀ h1 : AnalyticRank (Etw ℓ (F.h x)) 1,
      ∀ h0 : AnalyticRank (Etw ℓ (F.h x *
        ((canonDataK D kSel ℓ h).withChoices h δ).toRCData.kfin)) 0,
        Nonempty (Ms6AddressInputsF
          (w6hPkgE (companionFactSeven_of_companionLeaf companion hodd) hS2N serre cmj hℓ
            (frobTrace3 hES ℓ) milne iwasawa (postSupport3 D kSel ℓ h δ) addr) B
          (companionFacts_of_companionFactSeven (companionFactSeven_of_companionLeaf companion
            hodd))
          vL (cEE serre cmj hℓ) (cal2_hN hM hadm)
          (w6hPkgE_movingTraceBound (cal2_hN hM hadm)) w6hPkgE_presentations hℓ Pr hK1 hMW
          hF x h1 h0)

variable {mgl : ModularGaloisLeaves} {hℓ : 0 < ℓ}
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
  {hES : EichlerShimuraReduction}
  {hK1 : ZInQ.Manuscript.RC.KummerCorankOneGlue} {B : CalibrationBookProps}
  {addr : letI := pkg2_elliptic hℓ
    letI := pkg2_full (postSupport3 D kSel ℓ h δ) (postSupport3_six hℓ)
    W6hAddrDataE ((canonDataK D kSel ℓ h).withChoices h δ)
      (companionFactSeven_of_companionLeaf companion hodd) hS2N serre cmj hℓ (frobTrace3 hES ℓ)
      milne iwasawa (postSupport3 D kSel ℓ h δ)}

/-- **The post leaves of G2′ from the new ones** (definition): `cal` through
`Ms6AddressInputsF.toM`, every other field copied. -/
def PostLeavesMS75MF.toMN {riPrints : RIPrintsM}
    (p : PostLeavesMS75MF mgl hℓ hodd hS2N companion J hJB A hkA hS hM hadm Pr serre cmj milne
      iwasawa hMW riPrints hES hK1 B addr) :
    PostLeavesMS75MN mgl hℓ hodd hS2N companion J hJB A hkA hS hM hadm Pr serre cmj milne
      iwasawa hMW riPrints hES hK1 B addr where
  clrIn := p.clrIn
  rep := p.rep
  sw := p.sw
  vL := p.vL
  hvL := p.hvL
  cal :=
    letI := pkg2_elliptic hℓ
    letI := pkg2_full (postSupport3 D kSel ℓ h δ) (postSupport3_six hℓ)
    fun Co Ce F hF x h1 h0 => (p.cal Co Ce F hF x h1 h0).map Ms6AddressInputsF.toM

/-- **The post leaves of G2′ give the new ones** (definition): `cal` through
`Ms6AddressInputs.toF`, every other field copied. -/
def PostLeavesMS75MN.toF {riPrints : RIPrintsM}
    (p : PostLeavesMS75MN mgl hℓ hodd hS2N companion J hJB A hkA hS hM hadm Pr serre cmj milne
      iwasawa hMW riPrints hES hK1 B addr) :
    PostLeavesMS75MF mgl hℓ hodd hS2N companion J hJB A hkA hS hM hadm Pr serre cmj milne
      iwasawa hMW riPrints hES hK1 B addr where
  clrIn := p.clrIn
  rep := p.rep
  sw := p.sw
  vL := p.vL
  hvL := p.hvL
  cal :=
    letI := pkg2_elliptic hℓ
    letI := pkg2_full (postSupport3 D kSel ℓ h δ) (postSupport3_six hℓ)
    fun Co Ce F hF x h1 h0 => (p.cal Co Ce F hF x h1 h0).map
      ZInQ.Contrib.OneProof.Ms6Final.EmptyChain.Ms6AddressInputs.toF

/-- **Fit**: the post leaves of G2′, through the new ones, are themselves. Kind: PROVED. -/
theorem PostLeavesMS75MN.toF_toMN {riPrints : RIPrintsM}
    (p : PostLeavesMS75MN mgl hℓ hodd hS2N companion J hJB A hkA hS hM hadm Pr serre cmj milne
      iwasawa hMW riPrints hES hK1 B addr) :
    p.toF.toMN = p :=
  rfl

end Post

end ZInQ.Contrib.OneProof.Ms7Mx.CalN
