import ZInQKernel.Contrib.OneProof.Ms2Final.Final
import ZInQKernel.Contrib.OneProof.Ms3HalfWeight.ThetaJ
import ZInQKernel.Contrib.OneProof.Ms3HalfWeight.KSplitBlocks

/-!
# Adapters: which inputs of `restrictedConverseGenuine_of_leavesMS2` this lane replaces

At every final datum the final theorem asks (`PostLeavesMS2`) for
* `even : W7cEvenInputs` at every genuine even source, whose fields `hB : BUForm` and
  `hJ : ThetaJForm i` are manuscript inputs (tex 9470–9554, 9606–9625), and
* `half : W7cHalfBlocks` (the `HalfIntegralBlocks` at every fresh `K`-split prime; tex 9500–9548,
  9618–9625, 9757–9760, 10336–10366).

Here they are replaced by the two printed leaves `ThetaMultiplierLaw` (Shimura 1973 §1;
Serre–Stark §1) and `ShimuraUnaryTheta` (Shimura 1973 §2), both UNREAD:
* `W7cEvenInputs.ofLeaves`: `hB := buForm_of_thetaLaw`, `hJ := thetaJForm_of_leaves` at the parity
  `i = 0` (the parity the manuscript chooses for the positive-twist source, tex 10358); the
  remaining fields (the place, its phase scalars, the coefficient field `R` (INFRA) and `phase`)
  stay inputs (`EvenPlaceInputs`).
* `w7cHalfBlocks_of_leaves`: `half` is PROVED.
* `PostLeavesMS3` / `RCLeavesMS3`: the leaves of the final theorem with `even` replaced by
  `EvenPlaceInputs` and `half` removed; `restrictedConverseGenuine_of_leavesMS3` is the final
  theorem over them and the two printed leaves.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms3HalfWeight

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
open ZInQ.Manuscript.RC.LambdaCoef (HasFullTwoTorsion)
open ZInQ.Manuscript.RC.Wiring.KernelFields
open ZInQ.Manuscript.RC.AddressGenuine (OddDensityModels EvenDensityModels)
open ZInQ.Manuscript.RC.CompanionUnit (Selection finalSupport)
open ZInQ.Manuscript.RC.Even (CentralNormalization EvenLowerBound)
open ZInQ.Manuscript.RC.EvenReading (GenuineEvenSource RevGen)
open ZInQ.Manuscript.RC.ThetaBound (withTheta)
open ZInQ.Manuscript.RC.PrintsAnalytic (ModularNewform)
open ZInQ.Contrib.OneProof.MsProp96 (SwitchPrimesRegular)
open ZInQ.Contrib.OneProof.MsCalibration (PackageMovingTraceBound PackagePresentations)
open ZInQ.Contrib.RC53Assist.DiskOrders (MordellWeilNumberFieldPrint)
open ZInQ.Contrib.OneProof.Ms2Retained (RIPrints)
open ZInQ.Manuscript.RC.MsAppFLocal (MiyakeThm4617)
open ZInQ.Manuscript.RC.Ms2AppFLocal (CasselmanOldspacePS)
open ZInQ.Contrib.OneProof.Ms2Calibration (CompanionAddressDataSevenT cEE)
open ZInQ.Manuscript.RC.Ms2Constituents (ModularGaloisLeaves)
open ZInQ.Contrib.OneProof.MsHeegnerStages (BaseZeroLeafGS)

open ZInQ.Contrib.OneProof.Ms2Final

/-! ## The even inputs and the half-integral blocks -/

section Pieces

variable {ℓ : ℕ} {W : WData ℓ} {L : CentralNormalization (Ecurve ℓ)} {hk : W.kfin < 0}
  {S : Finset ℕ}

/-- **The fields of `W7cEvenInputs` that stay inputs**: the place, its phase scalars, the
coefficient field (INFRA) and the order provenance. Kind: definition (data). -/
structure EvenPlaceInputs (D : ZInQ.Manuscript.RC.AddressGenuine.LabelData W)
    (G : GenuineEvenSource L hk S) : Type 1 where
  F : IntermediateField ℚ ℂ
  [nf : NumberField F]
  V : ZInQ.Manuscript.RC.EvenPlace.Place F
  H : ZInQ.Manuscript.RC.EvenPlace.PhaseScalarsAt G.P V
  R : Ms2Constituents.Even.CoeffRealization V
  phase : ZInQ.Manuscript.RC.EvenPlace.PhaseOrigin G.P

/-- **`W7cEvenInputs` from the printed leaves** (definition): `hB` and `hJ` PROVED, `i = 0`. -/
def W7cEvenInputs.ofLeaves (hθ : ThetaMultiplierLaw) (hU : ShimuraUnaryTheta)
    {D : ZInQ.Manuscript.RC.AddressGenuine.LabelData W} {G : GenuineEvenSource L hk S}
    (E : EvenPlaceInputs D G) (hS : D.m₂.primeFactors = S)
    (hlow : ∀ n, ZInQ.Manuscript.RC.Even.S0Filter S 1 n → G.r n ≠ 0 →
      (ZInQ.Manuscript.RC.Even.omegaN n : ℤ) ≤ padicValRat 2 (G.r n)) :
    W7cEvenInputs D G hS hlow :=
  haveI := E.nf
  { F := E.F
    V := E.V
    H := E.H
    R := E.R
    i := 0
    phase := E.phase
    hB := buForm_of_thetaLaw D G E.V E.H hS hlow hθ
    hJ := thetaJForm_of_leaves D G E.V E.H hS hθ hU }

/-- **`W7cHalfBlocks` is PROVED** from the printed leaves. -/
theorem w7cHalfBlocks_of_leaves (hθ : ThetaMultiplierLaw) (hU : ShimuraUnaryTheta)
    (D : ZInQ.Manuscript.RC.AddressGenuine.LabelData W) (G : GenuineEvenSource L hk S)
    (hS : D.m₂.primeFactors = S) : W7cHalfBlocks D G := by
  intro p hp hpS hpm _
  refine halfIntegralBlocks_of_leaves hθ hU G D.m₂_pos.ne' (fun q hq => ?_) hp hpS hpm
  rw [← hS] at hq
  exact (Nat.mem_primeFactors.1 hq).2.1

end Pieces

/-! ## The post leaves without `even`/`half` -/

section Post

variable {D : ∀ ℓ : ℕ, ℤ → WData ℓ} {kSel : ℕ → ℤ → ℤ} (hK : KSpec kSel) {ℓ : ℕ} {h δ : ℤ}

/-- **`PostLeavesMS2` with `even` replaced by `EvenPlaceInputs` and `half` removed.** Kind:
definition (data). -/
structure PostLeavesMS3 (mgl : ModularGaloisLeaves) (hℓ : 0 < ℓ)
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
    (milne : MilneADT_I_2_8) (iwasawa : IwasawaGenerators) (hMW : MordellWeilNumberFieldPrint)
    (riPrints : RIPrints) :
    Type 1 where
  /-- the place data of the even constituent model, for every genuine even source -/
  evenPlace : ∀ (hk : ((canonDataK D kSel ℓ h).withChoices h δ).kfin < 0)
    (G : GenuineEvenSource C₀ hk (canonCoordInputsK D hK hℓ companion hodd J hJB).T),
    EvenPlaceInputs (canonCoordInputsK D hK hℓ companion hodd J hJB).labelData G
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
  moving character over the companion `w6hFamΨ` -/
  addr : letI := pkg2_elliptic hℓ
    letI := pkg2_full S hS6
    W6hAddrData ((canonDataK D kSel ℓ h).withChoices h δ)
      (companionFactSeven_of_companionLeaf companion hodd) hS2N serre cmj hℓ frobTrace milne
      iwasawa S
  /-- the stagewise clearing data at `c_E = cEE`, the retained sources chosen by Lemma 9.1 and the
  central comparison on the repaired route (`w8a_clearingInputs_L9`, then `pkg2_clearing`) -/
  clr : letI := pkg2_elliptic hℓ
    letI := pkg2_full S hS6
    W8aClearingInputsL9 riPrints
      (w6hPkg (companionFactSeven_of_companionLeaf companion hodd) hS2N serre cmj hℓ frobTrace
        milne iwasawa S addr)
      (cEE serre cmj hℓ)
  /-- the base-zero inputs at every final family: the Heegner-stage route with the Lemma 8.8
  fields from the repaired central fibre (`W6hBaseZeroInputs.toLeaf`; `InputsOverCompanion`
  PROVED for this package) -/
  rep : letI := pkg2_elliptic hℓ
    letI := pkg2_full S hS6
    SelmerCorankOneOverK ℓ ((canonDataK D kSel ℓ h).withChoices h δ).toRCData.kfin →
      AnalyticRank (Etw ℓ ((canonDataK D kSel ℓ h).withChoices h δ).toRCData.kfin) 0 →
      ∀ Co Ce : ℤ, ∀ F : Family,
        ∀ hF : ((canonDataK D kSel ℓ h).withChoices h δ).toRCData.FinalFamilyAt Co Ce F,
          Nonempty (W6hInputsRep
            (w6hPkg (companionFactSeven_of_companionLeaf companion hodd) hS2N serre cmj hℓ
              frobTrace milne iwasawa S addr) hF
            (companionFactSeven_of_companionLeaf companion hodd)
            (w6h_inputsOverCompanion Co Ce F hF))
  /-- built switching configurations at the switch primes
  (`switchPrimesRegular_of_builtSwitchConfigs`, then `pkg2_prim_regular_of_switchPrimesRegular`) -/
  sw : letI := pkg2_elliptic hℓ
    letI := pkg2_full S hS6
    Ms2Switches.BuiltSwitchConfigs (GenuineSelmerPackageK.toGenuineSelmerPackage
      (w6hPkg (companionFactSeven_of_companionLeaf companion hodd) hS2N serre cmj hℓ frobTrace
        milne iwasawa S addr))
  /-- the statements behind `rank_one` over `ℚ(√k)` (`cal2_leafGW_of_core`) -/
  rankOne : Cal2RankOneInputs ((canonDataK D kSel ℓ h).withChoices h δ).toRCData.kfin
  /-- the calibration models with the moving data from the package, at the two PROVED package
  statements (`packageMovingTraceBound_of_companionSevenT`,
  `packagePresentations_of_companionSevenT`) -/
  hmod : letI := pkg2_elliptic hℓ
    letI := pkg2_full S hS6
    cal2ModelLeafCore
      (w6hPkg (companionFactSeven_of_companionLeaf companion hodd) hS2N serre cmj hℓ frobTrace
        milne iwasawa S addr)
      (companionFacts_of_companionFactSeven (companionFactSeven_of_companionLeaf companion hodd))
      (cEE serre cmj hℓ) (cal2_hN hM hadm)
      (w6h_packageMovingTraceBound (cal2_hN hM hadm))
      w6h_packagePresentations

/-- **`PostLeavesMS2` from `PostLeavesMS3` and the printed leaves** (definition): `even` by
`W7cEvenInputs.ofLeaves`, `half` by `w7cHalfBlocks_of_leaves`, all other fields copied. -/
def PostLeavesMS3.toPostLeavesMS2 (hθ : ThetaMultiplierLaw) (hU : ShimuraUnaryTheta)
    {mgl : ModularGaloisLeaves} {hℓ : 0 < ℓ}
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
    {riPrints : RIPrints}
    (p : PostLeavesMS3 hK mgl hℓ hodd hS2N companion J hJB A hkA hS hM hadm Pr serre cmj milne
      iwasawa hMW riPrints) :
    PostLeavesMS2 hK mgl hℓ hodd hS2N companion J hJB A hkA hS hM hadm Pr serre cmj milne
      iwasawa hMW riPrints where
  even hk G := W7cEvenInputs.ofLeaves hθ hU (p.evenPlace hk G) _ _
  half _ G := w7cHalfBlocks_of_leaves hθ hU _ G
    (even2_m₂_primeFactors (canonCoordInputsK D hK hℓ companion hodd J hJB))
  frobTrace := p.frobTrace
  S := p.S
  hS6 := p.hS6
  addr := p.addr
  clr := p.clr
  rep := p.rep
  sw := p.sw
  rankOne := p.rankOne
  hmod := p.hmod

end Post

/-! ## The leaves of the final theorem without `even`/`half` -/

/-- **`RCLeavesMS2` with the post leaves `PostLeavesMS3`** (no `BUForm`, `ThetaJForm`,
`HalfIntegralBlocks` among the inputs). Kind: definition (data). -/
structure RCLeavesMS3 (P : Prints) (hWN : PrintsAnalytic.WaldspurgerNonvanishing)
    (hW : PrintsAnalytic.WaldspurgerCor2) (hR : AppE.RamseyAlgebraicModel)
    (shim : ZInQ.Contrib.RC53Assist.NewformGlueG0.Descent.Shimura1973EmbeddedEigenforms)
    (car : ZInQ.Contrib.RC53Assist.NewformGlueG0.Descent.Carayol1986RationalNewformEulerFactors)
    (fal : ZInQ.Contrib.RC53Assist.NewformGlueG0.Descent.Faltings1983EulerFactorRigidityQ)
    (D₀ : ∀ ℓ : ℕ, ℤ → WData ℓ) (C₀ : ∀ ℓ : ℕ, CentralNormalization (Ecurve ℓ))
    (T : ℕ → ℤ → Finset ℕ) (Θ : ∀ ℓ : ℕ, ∀ h : ℤ, ThetaSetup ((dataM D₀ C₀ T ℓ h).withHstar h)) :
    Type 1 where
  /-- PRINT: Hoffstein–Luo -/
  hlPrint : PrintsAnalytic.HoffsteinLuoTheorem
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
  /-- PRINT: the Milne and Silverman statements of the retained models (Lemma 9.1) -/
  riPrints : RIPrints
  /-- PRINT (and standard infrastructure): the modular Galois representations of the constituent
  models (`ModularGaloisLeaves`) -/
  mgl : ModularGaloisLeaves
  /-- PRINT: Miyake, Theorem 4.6.17 -/
  miyake : MiyakeThm4617
  /-- PRINT: Casselman's oldspace statement for principal series -/
  oldspacePS : CasselmanOldspacePS
  /-- the inputs of the genuine Appendix E chain at the level `N₀ ℓ` (gives (3.2) and `h9`,
  `w8a_scalar32`; the level is nonzero by `ms2_level`) -/
  appE : ∀ (ℓ : ℕ) (hadm : Adm ℓ),
    @ZInQ.Manuscript.Ms2AppE.AppEGenuineInputs (Ecurve ℓ) (pre2_isElliptic hadm)
      (EvenUpperText.N₀ ℓ) (ms2_level P ℓ hadm) (C₀ ℓ)
  /-- the theta-side leaves with constructed rows at every genus partner -/
  rows : ∀ ℓ : ℕ, ∀ hadm : Adm ℓ, SelmerCorankOne (Ecurve ℓ) → ∀ h : ℤ, IsGenusPartner ℓ h →
    Ms2OddRowLeaves P (modularNewform_of_fields P shim car fal) hadm (Θ ℓ h)
  /-- the fixed support lies in the exclusion of the stage setups -/
  hB : ∀ (ℓ : ℕ) (_ : Adm ℓ) (_ : SelmerCorankOne (Ecurve ℓ)) (h : ℤ) (_ : IsGenusPartner ℓ h),
    supportOfK (kSelection C₀ T) ℓ h ⊆ (Θ ℓ h).s.B
  /-- the partition bridge at the canonical pre data (`pre2Gap_partition`) -/
  partition : ∀ (ℓ : ℕ) (hadm : Adm ℓ) (h : ℤ), IsGenusPartner ℓ h →
    pre2Gap_partition ((dataM (fun ℓ h => withTheta (D₀ ℓ h) (Θ ℓ h).rep) C₀ T ℓ h).withHstar h)
      (pre2_supportSpec (fun ℓ h => withTheta (D₀ ℓ h) (Θ ℓ h).rep) C₀ T hadm.1 h)
  /-- the stagewise (3.5) inputs with the package from Lemma 9.1 and the central comparison on the
  repaired route, at every genus partner (`w8a_eq35Inputs`) -/
  eq35 : ∀ (ℓ : ℕ) (hadm : Adm ℓ), SelmerCorankOne (Ecurve ℓ) → ∀ h : ℤ, IsGenusPartner ℓ h →
    @W8aEq35Inputs ℓ (pre2_isElliptic hadm)
      ((dataM (fun ℓ h => withTheta (D₀ ℓ h) (Θ ℓ h).rep) C₀ T ℓ h).withHstar h)
  /-- the post leaves and the App F inputs of the odd models at every final datum -/
  post : ∀ (ℓ : ℕ) (hadm : Adm ℓ) (hSel : SelmerCorankOne (Ecurve ℓ)) (h : ℤ)
    (hG : IsGenusPartner ℓ h) (δ : ℤ),
    IsLeast (dataM (fun ℓ h => withTheta (D₀ ℓ h) (Θ ℓ h).rep) C₀ T ℓ h).depthSet δ →
    ∀ (hodd : ¬ ((dataM (fun ℓ h => withTheta (D₀ ℓ h) (Θ ℓ h).rep) C₀ T ℓ h).withChoices h
        δ).OddEmptyUnit) (hℓ : 0 < ℓ)
      (hS2N : ∀ p : ℕ, p.Prime → p ∣ 2 * newformLevel (Ecurve ℓ) →
        p ∈ ((dataM (fun ℓ h => withTheta (D₀ ℓ h) (Θ ℓ h).rep) C₀ T ℓ h).withChoices h
          δ).toRCData.S)
      (c : CompanionLeaf
        ((dataM (fun ℓ h => withTheta (D₀ ℓ h) (Θ ℓ h).rep) C₀ T ℓ h).withChoices h δ))
      (hA : Nonempty (Selection (C₀ ℓ) (oldSupport ℓ) (T ℓ h) h))
      (hkA : ((dataM (fun ℓ h => withTheta (D₀ ℓ h) (Θ ℓ h).rep) C₀ T ℓ h).withChoices h
        δ).kfin = (Classical.choice hA).k)
      (hS : finalSupport ℓ (oldSupport ℓ) (T ℓ h) h (Classical.choice hA).k ⊆
        supportOfK (kSelection C₀ T) ℓ h),
      Nonempty (PostLeavesMS3 (kSpecM P C₀ T) mgl hℓ hodd hS2N c
        (oddStagedWithChoices δ (odd2_odd P (modularNewform_of_fields P shim car fal) shim car
          fal D₀ C₀ T Θ (fun ℓ hadm hSel h hG => (rows ℓ hadm hSel h hG).toOdd2Leaves) ℓ hadm hSel h
          hG))
        (odd2_odd_B P (modularNewform_of_fields P shim car fal) shim car fal D₀ C₀ T Θ
          (fun ℓ hadm hSel h hG => (rows ℓ hadm hSel h hG).toOdd2Leaves) hB ℓ
          hadm hSel h hG)
        (Classical.choice hA) hkA hS (modularNewform_of_fields P shim car fal) hadm P serre cmj
        milne iwasawa hMW riPrints) ∧
      Nonempty (W4OAppF (P := P) (hM := modularNewform_of_fields P shim car fal) (shim := shim)
        (car := car) (fal := fal) (D₀ := D₀) (C₀ := C₀) (T := T) (Θ := Θ)
        (kSpecM P C₀ T) (fun ℓ hadm hSel h hG => (rows ℓ hadm hSel h hG).toOdd2Leaves) hB hadm
        hSel hG hodd hℓ c)


variable {P : Prints} {hWN : PrintsAnalytic.WaldspurgerNonvanishing}
  {hW : PrintsAnalytic.WaldspurgerCor2} {hR : AppE.RamseyAlgebraicModel}
  {shim : ZInQ.Contrib.RC53Assist.NewformGlueG0.Descent.Shimura1973EmbeddedEigenforms}
  {car : ZInQ.Contrib.RC53Assist.NewformGlueG0.Descent.Carayol1986RationalNewformEulerFactors}
  {fal : ZInQ.Contrib.RC53Assist.NewformGlueG0.Descent.Faltings1983EulerFactorRigidityQ}
  {D₀ : ∀ ℓ : ℕ, ℤ → WData ℓ} {C₀ : ∀ ℓ : ℕ, CentralNormalization (Ecurve ℓ)}
  {T : ℕ → ℤ → Finset ℕ} {Θ : ∀ ℓ : ℕ, ∀ h : ℤ, ThetaSetup ((dataM D₀ C₀ T ℓ h).withHstar h)}

/-- **`RCLeavesMS2` from `RCLeavesMS3` and the printed leaves** (definition). -/
def RCLeavesMS3.toRCLeavesMS2 (hθ : ThetaMultiplierLaw) (hU : ShimuraUnaryTheta)
    (L : RCLeavesMS3 P hWN hW hR shim car fal D₀ C₀ T Θ) :
    RCLeavesMS2 P hWN hW hR shim car fal D₀ C₀ T Θ where
  hlPrint := L.hlPrint
  serre := L.serre
  cmj := L.cmj
  milne := L.milne
  iwasawa := L.iwasawa
  hMW := L.hMW
  riPrints := L.riPrints
  mgl := L.mgl
  miyake := L.miyake
  oldspacePS := L.oldspacePS
  appE := L.appE
  rows := L.rows
  hB := L.hB
  partition := L.partition
  eq35 := L.eq35
  post ℓ hadm hSel h hG δ hδ hodd hℓ hS2N c hA hkA hS := by
    obtain ⟨⟨p⟩, o⟩ := L.post ℓ hadm hSel h hG δ hδ hodd hℓ hS2N c hA hkA hS
    exact ⟨⟨p.toPostLeavesMS2 _ hθ hU⟩, o⟩

/-- **Theorem 5.3 over `RCLeavesMS3` and the two printed leaves of this lane** (PROVED):
`restrictedConverseGenuine_of_leavesMS2` at `RCLeavesMS3.toRCLeavesMS2`. Compared with
`restrictedConverseGenuine_of_leavesMS2`, the inputs `BUForm`, `ThetaJForm` and
`HalfIntegralBlocks` are gone; `ThetaMultiplierLaw` and `ShimuraUnaryTheta` (printed, UNREAD) are
new. -/
theorem restrictedConverseGenuine_of_leavesMS3 (P : Prints)
    (hBFH : Nonvanishing.BFHNonvanishing)
    (hWN : PrintsAnalytic.WaldspurgerNonvanishing) (hW : PrintsAnalytic.WaldspurgerCor2)
    (hR : AppE.RamseyAlgebraicModel)
    (shim : ZInQ.Contrib.RC53Assist.NewformGlueG0.Descent.Shimura1973EmbeddedEigenforms)
    (car : ZInQ.Contrib.RC53Assist.NewformGlueG0.Descent.Carayol1986RationalNewformEulerFactors)
    (fal : ZInQ.Contrib.RC53Assist.NewformGlueG0.Descent.Faltings1983EulerFactorRigidityQ)
    (D₀ : ∀ ℓ : ℕ, ℤ → WData ℓ) (C₀ : ∀ ℓ : ℕ, CentralNormalization (Ecurve ℓ))
    (T : ℕ → ℤ → Finset ℕ) (Θ : ∀ ℓ : ℕ, ∀ h : ℤ, ThetaSetup ((dataM D₀ C₀ T ℓ h).withHstar h))
    (hTa : ∀ ℓ : ℕ, ∀ h : ℤ, T ℓ h ⊆ avoidSet ℓ h)
    (hθ : ThetaMultiplierLaw) (hU : ShimuraUnaryTheta)
    (L : RCLeavesMS3 P hWN hW hR shim car fal D₀ C₀ T Θ) : RestrictedConverseGenuine :=
  restrictedConverseGenuine_of_leavesMS2 P hBFH hWN hW hR shim car fal D₀ C₀ T Θ hTa
    (L.toRCLeavesMS2 hθ hU)

end ZInQ.Contrib.OneProof.Ms3HalfWeight
