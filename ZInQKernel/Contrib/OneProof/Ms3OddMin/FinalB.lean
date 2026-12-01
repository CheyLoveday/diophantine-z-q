import ZInQKernel.Contrib.OneProof.Ms3OddMin.Canonical

/-!
# Theorem 5.3 with `δ_o` the minimum over the intrinsic odd filter

Manuscript `diophantine_zq.tex`, Theorem 5.3 (tex 2403–2446, 2584–2603) and Appendix G
(Propositions `ex:app-odd-minimum`, tex 10151–10206, and `ex:app-final-family`, tex 10792–10861).

`restrictedConverseGenuine_of_leavesMS3b` is `Ms3Interface.restrictedConverseGenuine_of_leavesMS3all`
without the interface statement `hmin : Ms3OddAppF.Ms3Gap_oddMinimum` (the field `hx` of the odd
App F inputs). It runs the add-only assembly `restrictedConverseGenuine_of_leavesBrO`, in which
`δ_o` is the least visible depth over the intrinsic odd filter `oddI_canon` (the manuscript's
order: the filter is that of the original odd source, its unit support `avoidSet ℓ h` omits the
primes of `k`, and the minimum exists from (F.5) on that filter before any minimum is chosen,
tex 10155–10158). App G's final family is run on the same filter
(`finalFamilyTarget_of_intrinsic`), so no comparison of two minima is needed.

Relative to `RCLeavesMS3all`:
* `oddPre` (new, at every genus partner, before `δ_o`): (F.3) and (3.5) on the intrinsic filter,
  the fields `A`, `CE`, `CR`, `h33`, `h35` of `Ms3OddAppFLeaves3` moved before the minimum (tex
  10155–10158: "(3.5), the native comparisons (3.4), and Proposition `ex:app-rough-companion`
  give (F.4)–(F.5) before any odd minimum is chosen"; they do not involve `δ_o`);
* `post` is asked at every `δ` that is the least visible depth over the intrinsic filter; its odd
  App F leaves `Ms3OddAppFLeavesB` keep only `refsOdd` and `hdata` (no `hmin`).

* `OddPreLeaves3`, `Ms3OddAppFLeavesB`, `RCLeavesMS3b` (definitions, data);
* `RCLeavesMS3b.X`, `RCLeavesMS3b.auxEven`, `RCLeavesMS3b.toRCLeavesBrO` (definitions);
* **`restrictedConverseGenuine_of_leavesMS3b`** (PROVED).
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms3OddMin

open NumberField IsDedekindDomain
open ZInQ ZInQ.Manuscript ZInQ.Manuscript.RC ZInQ.Manuscript.RC.TateWiring ZInQ.Manuscript.RC.Wiring
open ZInQ.Manuscript.SelmerTwoPower ZInQ.Contrib.CloudB3RC53
open ZInQ.Manuscript.RC.PrintsArith (SerreThm3 CMjInteger)
open ZInQ.Contrib.CloudB3RC53.CST (newformLevel)
open ZInQ.Contrib.OneProof.CommonCoordinateLeaf
open ZInQ.Contrib.OneProof.GenuineSelmer
open ZInQ.Contrib.OneProof.MsFinalGlue
open ZInQ.Contrib.OneProof.MsRetarget
open ZInQ.Manuscript.RC.Limits (MilneADT_I_2_8)
open ZInQ.Manuscript.RC.Local (IwasawaGenerators)
open ZInQ.Manuscript.RC.Wiring.KernelFields
open ZInQ.Manuscript.RC.CompanionUnit (Selection finalSupport)
open ZInQ.Manuscript.RC.Even (CentralNormalization)
open ZInQ.Manuscript.RC.ThetaBound (withTheta neZero_newformLevel neZero_level isElliptic_EcurveZ)
open ZInQ.Contrib.OneProof.GenuineSelmerW (hS2N_of_avoidSet_subset)
open ZInQ.Contrib.RC53Assist.DiskOrders (MordellWeilNumberFieldPrint)
open ZInQ.Contrib.OneProof.Ms2Retained (RIPrints)
open ZInQ.Manuscript.RC.MsAppFLocal (MiyakeThm4617)
open ZInQ.Manuscript.RC.Ms2AppFLocal (CasselmanOldspacePS)
open ZInQ.Manuscript.RC.Ms2Constituents (ModularGaloisLeaves)
open ZInQ.Manuscript.RC.GenusData (GenusLeaves)
open ZInQ.Contrib.OneProof.Ms2Final
open ZInQ.Contrib.OneProof.Ms3Interface
open ZInQ.Contrib.OneProof.Ms3OddAppF (RefsOdd extraRows_hSunit SievedConstituentInputs
  intrinsicData)

/-! ## The leaves -/

/-- **(F.3) and (3.5) on the intrinsic filter, before the odd minimum** (tex 10140–10145,
2441–2447, 10155–10158): constants `A`, `C_E`, `C_R` and the two estimates on
`intrinsicData W Su`. Kind: definition (data). -/
structure OddPreLeaves3 {ℓ : ℕ} (W : WData ℓ) (Su : Finset ℕ) : Type where
  /-- the budget of the rough companion -/
  A : ℕ
  /-- the constant of (F.3) -/
  CE : ℤ
  /-- the constant of (3.5) -/
  CR : ℤ
  /-- (F.3) on the intrinsic odd filter (tex 10140–10145) -/
  h33 : F3At (intrinsicData W Su) A CE
  /-- (3.5) on the intrinsic odd filter (tex 2441–2447) -/
  h35 : Eq35At (intrinsicData W Su) A CR

section OddLeaves

variable {P : Prints} {hM : PrintsAnalytic.ModularNewform}
  {shim : ZInQ.Contrib.RC53Assist.NewformGlueG0.Descent.Shimura1973EmbeddedEigenforms}
  {car : ZInQ.Contrib.RC53Assist.NewformGlueG0.Descent.Carayol1986RationalNewformEulerFactors}
  {fal : ZInQ.Contrib.RC53Assist.NewformGlueG0.Descent.Faltings1983EulerFactorRigidityQ}
  {D : ∀ ℓ : ℕ, ℤ → WData ℓ} {C₀ : ∀ ℓ : ℕ, CentralNormalization (Ecurve ℓ)}
  {T : ℕ → ℤ → Finset ℕ}
  {Θ' : ∀ ℓ : ℕ, ∀ h : ℤ, ThetaSetup ((dataM D C₀ T ℓ h).withHstar h)}

/-- **The odd App F leaves at the final datum, without the minimum statement**: the row references
at the extra indices and the constituent inputs of the sieved lift (the fields `refsOdd`, `hdata`
of `Ms3Interface.Ms3OddAppFLeaves3`). Kind: definition (data). -/
structure Ms3OddAppFLeavesB (hK : KSpec (kSelection C₀ T))
    (X : ∀ ℓ : ℕ, ∀ hadm : Adm ℓ, SelmerCorankOne (Ecurve ℓ) → ∀ h : ℤ, IsGenusPartner ℓ h →
      Odd2Leaves P hM hadm.1 (Θ' ℓ h))
    (hB : ∀ (ℓ : ℕ) (_ : Adm ℓ) (_ : SelmerCorankOne (Ecurve ℓ)) (h : ℤ) (_ : IsGenusPartner ℓ h),
      supportOfK (kSelection C₀ T) ℓ h ⊆ (Θ' ℓ h).s.B)
    {ℓ : ℕ} (hadm : Adm ℓ) (hSel : SelmerCorankOne (Ecurve ℓ)) {h : ℤ}
    (hG : IsGenusPartner ℓ h) {δ : ℤ}
    (hodd : ¬ ((dataM (fun ℓ h => withTheta (D ℓ h) (Θ' ℓ h).rep) C₀ T ℓ h).withChoices h
      δ).OddEmptyUnit) (hℓ : 0 < ℓ)
    (c : CompanionLeaf
      ((dataM (fun ℓ h => withTheta (D ℓ h) (Θ' ℓ h).rep) C₀ T ℓ h).withChoices h δ))
    (selOdd : ∀ i (n : ℕ), Stages.positivePrepared (avoidSet ℓ h) (n : ℤ) →
      Stages.stageTest (Θ' ℓ h).s.q i (n : ℤ) → ((Θ' ℓ h).I.selG (n : ℤ)).isSome) :
    Type 1 where
  /-- the extended row references at the extra indices -/
  refsOdd : @RefsOdd ℓ _ _ _ _ (neZero_newformLevel P hadm.1) (neZero_level P hadm.1)
    (isElliptic_EcurveZ hadm.1) (odd2_faithful (X ℓ hadm hSel h hG)) (avoidSet ℓ h)
    (extraRows_hSunit X hadm hSel hG) selOdd
  /-- the constituent inputs of the sieved lift, eventually on the ultrafilter for every cutoff -/
  hdata : ∀ Wc : ℕ, ∀ᶠ θ in (((dataM (fun ℓ h => withTheta (D ℓ h)
      (Θ' ℓ h).rep) C₀ T ℓ h).withChoices h δ).stages : Filter ℕ),
    Nonempty (SievedConstituentInputs (avoidSet ℓ h) (fun q hq => avoidSet_prime q hq)
      ((dataM (fun ℓ h => withTheta (D ℓ h) (Θ' ℓ h).rep) C₀ T ℓ h).withChoices h δ)
      (canonCoordInputsK (pinLstar (fun ℓ h => withTheta (D ℓ h) (Θ' ℓ h).rep) C₀) hK hℓ c hodd
        (oddStagedWithChoices δ (odd2_odd P hM shim car fal D C₀ T Θ' X ℓ hadm hSel h hG))
        (odd2_odd_B P hM shim car fal D C₀ T Θ' X hB ℓ hadm hSel h hG)).labelData Wc θ
      (odd2_stage (X ℓ hadm hSel h hG) θ))

end OddLeaves

/-- **The leaves of Theorem 5.3 with `δ_o` on the intrinsic filter**: the fields of
`RCLeavesMS3all` up to `eq35`; `oddPre` ((F.3) and (3.5) on the intrinsic filter at every genus
partner, before the minimum); and at every `δ` that is the least visible depth over the intrinsic
filter `oddI_canon`, the post leaves `PostLeavesMS3` and the odd App F leaves `Ms3OddAppFLeavesB`
(at the PROVED selection `selOdd3`). Kind: definition (data). -/
structure RCLeavesMS3b (Lv : GenusLeaves) (hWN : PrintsAnalytic.WaldspurgerNonvanishing)
    (hW : PrintsAnalytic.WaldspurgerCor2) (hR : AppE.RamseyAlgebraicModel)
    (D₀ : ∀ ℓ : ℕ, ℤ → WData ℓ) (C₀ : ∀ ℓ : ℕ, CentralNormalization (Ecurve ℓ))
    (T : ℕ → ℤ → Finset ℕ)
    (Θ : ∀ ℓ : ℕ, ∀ h : ℤ, ThetaSetup ((dataM (base3 Lv D₀ C₀ T) C₀ T ℓ h).withHstar h))
    (pins : SetupPins3 Lv D₀ C₀ T Θ) : Type 1 where
  /-- PRINT: Hoffstein–Luo -/
  hlPrint : PrintsAnalytic.HoffsteinLuoTheorem
  /-- PRINT: Serre's Theorem 3 -/
  serre : SerreThm3
  /-- PRINT (paraphrased): Milne, ADT I.2.8 -/
  milne : MilneADT_I_2_8
  /-- GLUE: Iwasawa 1955 -/
  iwasawa : IwasawaGenerators
  /-- PRINT: Mordell–Weil over number fields -/
  hMW : MordellWeilNumberFieldPrint
  /-- PRINT: the Milne and Silverman statements of the retained models (Lemma 9.1) -/
  riPrints : RIPrints
  /-- PRINT: the modular Galois representations of the constituent models -/
  mgl : ModularGaloisLeaves
  /-- PRINT: Miyake, Theorem 4.6.17 -/
  miyake : MiyakeThm4617
  /-- PRINT: Casselman's oldspace statement for principal series -/
  oldspacePS : CasselmanOldspacePS
  /-- as `RCLeavesMS3all.hES` -/
  hES : EichlerShimuraReduction
  /-- as `RCLeavesMS3all.hK1` -/
  hK1 : ZInQ.Manuscript.RC.KummerCorankOneGlue
  /-- as `RCLeavesMS3all.appE` -/
  appE : ∀ (ℓ : ℕ) (hadm : Adm ℓ),
    @ZInQ.Manuscript.Ms2AppE.AppEGenuineInputs (Ecurve ℓ) (pre2_isElliptic hadm)
      (EvenUpperText.N₀ ℓ) (ms2_level Lv.P ℓ hadm) (C₀ ℓ)
  /-- as `RCLeavesMS3all.rows` -/
  rows : ∀ ℓ : ℕ, ∀ hadm : Adm ℓ, SelmerCorankOne (Ecurve ℓ) → ∀ h : ℤ,
    ∀ hG : IsGenusPartner ℓ h,
    Ms3OddRowLeaves Lv.P (hM3 Lv) hadm (Θ ℓ h) (hr3 Lv.P pins hadm.1 hG)
      (sel3 Lv.P pins hadm.1 hG) (@tame3 Lv D₀ C₀ T Θ pins ℓ h (neZero_level Lv.P hadm.1))
  /-- as `RCLeavesMS3all.eq35` -/
  eq35 : ∀ (ℓ : ℕ) (hadm : Adm ℓ), SelmerCorankOne (Ecurve ℓ) → ∀ h : ℤ, IsGenusPartner ℓ h →
    @Eq35InputsAll ℓ (pre2_isElliptic hadm)
      ((dataM (fun ℓ h => withTheta (base3 Lv D₀ C₀ T ℓ h) (Θ ℓ h).rep) C₀ T ℓ h).withHstar h)
      riPrints (Ms3Eq35.level_ne_zero_of_prints Lv.P hadm)
  /-- (F.3) and (3.5) on the intrinsic odd filter at every genus partner, before the odd minimum
  (tex 10155–10158) -/
  oddPre : ∀ (ℓ : ℕ) (_ : Adm ℓ), SelmerCorankOne (Ecurve ℓ) → ∀ h : ℤ, IsGenusPartner ℓ h →
    OddPreLeaves3
      ((dataM (fun ℓ h => withTheta (base3 Lv D₀ C₀ T ℓ h) (Θ ℓ h).rep) C₀ T ℓ h).withHstar h)
      (avoidSet ℓ h)
  /-- the post leaves and the odd App F leaves at every `δ` that is the least visible depth over
  the intrinsic odd filter -/
  post : ∀ (ℓ : ℕ) (hadm : Adm ℓ) (hSel : SelmerCorankOne (Ecurve ℓ)) (h : ℤ)
    (hG : IsGenusPartner ℓ h) (δ : ℤ),
    IsLeast (AppGEndpoints.DepthSet
      ((dataM (fun ℓ h => withTheta (base3 Lv D₀ C₀ T ℓ h) (Θ ℓ h).rep) C₀ T ℓ h).withHstar h).stages
      ((dataM (fun ℓ h => withTheta (base3 Lv D₀ C₀ T ℓ h) (Θ ℓ h).rep) C₀ T ℓ h).withHstar h).Mθ
      (fun θ Dd => vZ (((dataM (fun ℓ h => withTheta (base3 Lv D₀ C₀ T ℓ h) (Θ ℓ h).rep) C₀ T ℓ
        h).withHstar h).aθ θ Dd))
      (oddI_canon Lv.P (hM3 Lv) Lv.shimuraEmbeddings Lv.carayolEulerFactors Lv.faltingsRigidity
        (base3 Lv D₀ C₀ T) C₀ T Θ
        (fun ℓ hadm hSel h hG => ((rows ℓ hadm hSel h hG).toMs2 Lv.elkik).toOdd2Leaves)
        ℓ hadm hSel h hG)) δ →
    ∀ (hodd : ¬ ((dataM (fun ℓ h => withTheta (base3 Lv D₀ C₀ T ℓ h) (Θ ℓ h).rep) C₀ T ℓ
        h).withChoices h δ).OddEmptyUnit) (hℓ : 0 < ℓ)
      (hS2N : ∀ p : ℕ, p.Prime → p ∣ 2 * newformLevel (Ecurve ℓ) →
        p ∈ ((dataM (fun ℓ h => withTheta (base3 Lv D₀ C₀ T ℓ h) (Θ ℓ h).rep) C₀ T ℓ
          h).withChoices h δ).toRCData.S)
      (c : CompanionLeaf
        ((dataM (fun ℓ h => withTheta (base3 Lv D₀ C₀ T ℓ h) (Θ ℓ h).rep) C₀ T ℓ h).withChoices h
          δ))
      (hA : Nonempty (Selection (C₀ ℓ) (oldSupport ℓ) (T ℓ h) h))
      (hkA : ((dataM (fun ℓ h => withTheta (base3 Lv D₀ C₀ T ℓ h) (Θ ℓ h).rep) C₀ T ℓ
        h).withChoices h δ).kfin = (Classical.choice hA).k)
      (hS : finalSupport ℓ (oldSupport ℓ) (T ℓ h) h (Classical.choice hA).k ⊆
        supportOfK (kSelection C₀ T) ℓ h),
      Nonempty (PostLeavesMS3 (kSpecM Lv.P C₀ T) mgl hℓ hodd hS2N c
        (oddStagedWithChoices δ (odd2_odd Lv.P (hM3 Lv) Lv.shimuraEmbeddings
          Lv.carayolEulerFactors Lv.faltingsRigidity (base3 Lv D₀ C₀ T) C₀ T Θ
          (fun ℓ hadm hSel h hG => ((rows ℓ hadm hSel h hG).toMs2 Lv.elkik).toOdd2Leaves) ℓ hadm
          hSel h hG))
        (odd2_odd_B Lv.P (hM3 Lv) Lv.shimuraEmbeddings Lv.carayolEulerFactors
          Lv.faltingsRigidity (base3 Lv D₀ C₀ T) C₀ T Θ
          (fun ℓ hadm hSel h hG => ((rows ℓ hadm hSel h hG).toMs2 Lv.elkik).toOdd2Leaves)
          (fun ℓ _ _ h _ => hB3 pins ℓ h) ℓ hadm hSel h hG)
        (Classical.choice hA) hkA hS (hM3 Lv) hadm Lv.P serre Lv.cmJ milne iwasawa hMW
        riPrints hES hK1) ∧
      Nonempty (Ms3OddAppFLeavesB (P := Lv.P) (hM := hM3 Lv) (shim := Lv.shimuraEmbeddings)
        (car := Lv.carayolEulerFactors) (fal := Lv.faltingsRigidity) (D := base3 Lv D₀ C₀ T)
        (C₀ := C₀) (T := T) (Θ' := Θ) (kSpecM Lv.P C₀ T)
        (fun ℓ hadm hSel h hG => ((rows ℓ hadm hSel h hG).toMs2 Lv.elkik).toOdd2Leaves)
        (fun ℓ _ _ h _ => hB3 pins ℓ h) hadm hSel hG hodd hℓ c
        (selOdd3 Lv.P pins hadm.1 hG))

variable {Lv : GenusLeaves} {D₀ : ∀ ℓ : ℕ, ℤ → WData ℓ}
  {C₀ : ∀ ℓ : ℕ, CentralNormalization (Ecurve ℓ)} {T : ℕ → ℤ → Finset ℕ}
  {hWN : PrintsAnalytic.WaldspurgerNonvanishing}
  {hW : PrintsAnalytic.WaldspurgerCor2} {hR : AppE.RamseyAlgebraicModel}
  {Θ : ∀ ℓ : ℕ, ∀ h : ℤ, ThetaSetup ((dataM (base3 Lv D₀ C₀ T) C₀ T ℓ h).withHstar h)}
  {pins : SetupPins3 Lv D₀ C₀ T Θ}

/-- The theta-side leaves of `Odd2Leaves` from the rows (definition, as `RCLeavesMS3all.X`). -/
def RCLeavesMS3b.X (L : RCLeavesMS3b Lv hWN hW hR D₀ C₀ T Θ pins) :
    ∀ ℓ : ℕ, ∀ hadm : Adm ℓ, SelmerCorankOne (Ecurve ℓ) → ∀ h : ℤ, IsGenusPartner ℓ h →
      Odd2Leaves Lv.P (hM3 Lv) hadm.1 (Θ ℓ h) :=
  fun ℓ hadm hSel h hG => ((L.rows ℓ hadm hSel h hG).toMs2 Lv.elkik).toOdd2Leaves

/-- The inputs of the auxiliary factor and the even upper estimate (definition, as
`RCLeavesMS3all.auxEven`). -/
def RCLeavesMS3b.auxEven (L : RCLeavesMS3b Lv hWN hW hR D₀ C₀ T Θ pins) :
    W2fInputs (fun ℓ h => withTheta (base3 Lv D₀ C₀ T ℓ h) (Θ ℓ h).rep) C₀ T where
  prints := Lv.P
  modular := hM3 Lv
  waldNV := hWN
  waldCor := hW
  ramsey := hR
  scalar32 := w8a_scalar32 (ms2_level Lv.P) L.appE
  joint := L.mgl.carayol
  miyake := L.miyake
  oldspacePS := L.oldspacePS
  partition := fun _ hadm h _ => partition3 Lv D₀ C₀ T Θ hadm.1 h

/-- **The leaves of the assembly with `δ_o` on the intrinsic filter, from `RCLeavesMS3b`**
(definition): the pre leaves as in `RCLeavesMS3all.toRCLeavesBrT`; the intrinsic filter
`oddI_canon`; the stage support inside it (`oddI_canon_sub`); (F.5) on it from `oddPre`
(`f5_intrinsic_at`); at the minimum `δ` over it, the post leaves from `PostLeavesMS3.toPostLeavesT`
with the odd models `oddModels_intrinsic`, and the App G inputs on the intrinsic filter: (O.8)
(`vis_intrinsic_at`), squarefree indices, and the address leaf at the canonical label data
(`addressDensityLeafI_at`). -/
def RCLeavesMS3b.toRCLeavesBrO (L : RCLeavesMS3b Lv hWN hW hR D₀ C₀ T Θ pins)
    (hBFH : Nonvanishing.BFHNonvanishing)
    (hTa : ∀ ℓ : ℕ, ∀ h : ℤ, T ℓ h ⊆ avoidSet ℓ h) :
    RCLeavesBrO Eq35LeafS3 (fun _ W => PostLeavesT Ms3Clearing.ClrLeafS3 W) where
  hlPrint := L.hlPrint
  shimuraEmbeddings := Lv.shimuraEmbeddings
  carayolEulerFactors := Lv.carayolEulerFactors
  faltingsRigidity := Lv.faltingsRigidity
  data := dataM (fun ℓ h => withTheta (base3 Lv D₀ C₀ T ℓ h) (Θ ℓ h).rep) C₀ T
  pre ℓ hadm hSel h hG :=
    { stage_support := stageSupport_canonDataK
        (pinLstar (fun ℓ h => withTheta (base3 Lv D₀ C₀ T ℓ h) (Θ ℓ h).rep) C₀)
        (kSpecM Lv.P C₀ T) ℓ h
      aux_factor := w2f_aux_factor L.auxEven ℓ hadm hSel h hG
      even_upper := w2f_even_upper L.auxEven ℓ hadm hSel h hG
      odd_staged := ⟨odd2_odd Lv.P (hM3 Lv) Lv.shimuraEmbeddings Lv.carayolEulerFactors
        Lv.faltingsRigidity (base3 Lv D₀ C₀ T) C₀ T Θ L.X ℓ hadm hSel h hG⟩
      eq35 := @Eq35InputsAll.toLeaf ℓ (pre2_isElliptic hadm) _ _ _ (L.eq35 ℓ hadm hSel h hG) }
  oddI := oddI_canon Lv.P (hM3 Lv) Lv.shimuraEmbeddings Lv.carayolEulerFactors
    Lv.faltingsRigidity (base3 Lv D₀ C₀ T) C₀ T Θ L.X
  odd_sub ℓ hadm hSel h hG := oddI_canon_sub L.X hadm hSel hG
  odd_F5 ℓ hadm hSel h hG :=
    ⟨_, f5_intrinsic_at (shim := Lv.shimuraEmbeddings) (car := Lv.carayolEulerFactors)
      (fal := Lv.faltingsRigidity) L.X hadm hSel hG
      ((dataM (fun ℓ h => withTheta (base3 Lv D₀ C₀ T ℓ h) (Θ ℓ h).rep) C₀ T ℓ h).δo) hadm.1
      (L.oddPre ℓ hadm hSel h hG).h33 (L.oddPre ℓ hadm hSel h hG).h35⟩
  post ℓ hadm hSel h hG δ hδ hU := by
    have hM := hM3 Lv
    have c : CompanionLeaf
        ((dataM (fun ℓ h => withTheta (base3 Lv D₀ C₀ T ℓ h) (Θ ℓ h).rep) C₀ T ℓ h).withChoices
          h δ) :=
      companionLeaf_canonDataK
        (pinLstar (fun ℓ h => withTheta (base3 Lv D₀ C₀ T ℓ h) (Θ ℓ h).rep) C₀)
        (kSpecM Lv.P C₀ T)
        (Nonvanishing.FromRC8.hoffsteinLuo_of_curve
          (TwistDictionary.hoffsteinLuoCurve_of_print L.hlPrint hM
            ZInQ.Contrib.CloudB3RC53.Hasse.hasseConvergence_proved))
        (Nonvanishing.FromRC8.bfhTwistSign_of_curve
          (TwistDictionary.twistedRootNumberCurve_of_print
            PrintsAnalytic.twistedFunctionalEquation_proved hM
            ZInQ.Contrib.CloudB3RC53.Hasse.hasseConvergence_proved)
          (GlueSweep.Ana.levelSupport_of_modularNewform hM))
        Lv.P.bcdt
        (fun _ hA => PrintsAnalytic.exists_rootNumber hM
          ZInQ.Contrib.CloudB3RC53.Hasse.hasseConvergence_proved hA)
        hadm.1 (rootNumberNode_proof Lv.P ℓ hadm hSel) hG
        ⟨odd2_odd Lv.P hM Lv.shimuraEmbeddings Lv.carayolEulerFactors Lv.faltingsRigidity
          (base3 Lv D₀ C₀ T) C₀ T Θ L.X ℓ hadm hSel h hG⟩ δ
    have hS2N : ∀ p : ℕ, p.Prime → p ∣ 2 * newformLevel (Ecurve ℓ) →
        p ∈ ((dataM (fun ℓ h => withTheta (base3 Lv D₀ C₀ T ℓ h) (Θ ℓ h).rep) C₀ T ℓ
          h).withChoices h δ).toRCData.S :=
      hS2N_of_avoidSet_subset Lv.P.bcdt hadm.1 (avoidSet_subset_supportOfK (kSelection C₀ T) ℓ h)
    obtain ⟨hA, hkS, -⟩ := exists_selection_kSelection (C₀ := C₀) (T := T) (h := h) hadm.1
      (rootNumberNode_proof Lv.P ℓ hadm hSel) hM
      ZInQ.Contrib.CloudB3RC53.Hasse.hasseConvergence_proved hBFH hWN hW hR
      (pre2_h9 Lv.P (w8a_scalar32 (ms2_level Lv.P) L.appE) ℓ hadm)
      (fun p hp => avoidSet_prime p (hTa ℓ h hp))
    obtain ⟨⟨p⟩, ⟨o⟩⟩ := L.post ℓ hadm hSel h hG δ hδ hU hadm.1 hS2N c hA hkS
      (finalSupport_subset_supportOfK (hTa ℓ h) _ hkS)
    have hmods := oddModels_intrinsic (shim := Lv.shimuraEmbeddings)
      (car := Lv.carayolEulerFactors) (fal := Lv.faltingsRigidity) (kSpecM Lv.P C₀ T) L.X
      (fun ℓ _ _ h _ => hB3 pins ℓ h) hadm hSel hG hU hadm.1 c
      (L.oddPre ℓ hadm hSel h hG).h33 (L.oddPre ℓ hadm hSel h hG).h35 hδ
      (selOdd3 Lv.P pins hadm.1 hG) o.refsOdd o.hdata
    refine ⟨p.toPostLeavesT (kSpecM Lv.P C₀ T) hmods hWN hW hR Lv.P.bcdt rfl, ?_⟩
    exact
      { vis := ⟨0, vis_intrinsic_at (shim := Lv.shimuraEmbeddings) (car := Lv.carayolEulerFactors)
          (fal := Lv.faltingsRigidity) L.X hadm hSel hG δ hadm.1⟩
        sqfree := fun _ _ hd => hd.1.2.1
        address := fun _ =>
          addressDensityLeafI_at hWN hW hR Lv.P.bcdt
            ZInQ.Contrib.CloudB3RC53.Hasse.hasseConvergence_proved
            (GlueSweep.Ana.levelSupport_of_modularNewform hM)
            (canonCoordInputsK (pinLstar (fun ℓ h => withTheta (base3 Lv D₀ C₀ T ℓ h) (Θ ℓ h).rep)
              C₀) (kSpecM Lv.P C₀ T) hadm.1 c hU
              (oddStagedWithChoices δ (odd2_odd Lv.P hM Lv.shimuraEmbeddings
                Lv.carayolEulerFactors Lv.faltingsRigidity (base3 Lv D₀ C₀ T) C₀ T Θ L.X ℓ hadm
                hSel h hG))
              (odd2_odd_B Lv.P hM Lv.shimuraEmbeddings Lv.carayolEulerFactors
                Lv.faltingsRigidity (base3 Lv D₀ C₀ T) C₀ T Θ L.X (fun ℓ _ _ h _ => hB3 pins ℓ h)
                ℓ hadm hSel h hG))
            (C₀ ℓ) rfl c hU hmods
            (fun hk G => ⟨w7c_models (kSpecM Lv.P C₀ T) L.mgl hadm.1 hU c _ _
                (Classical.choice hA) hkS (finalSupport_subset_supportOfK (hTa ℓ h) _ hkS)
                p.even hk G,
              w7c_kSplitSeed (kSpecM Lv.P C₀ T) L.mgl hadm.1 hU c _ _
                (Classical.choice hA) hkS (finalSupport_subset_supportOfK (hTa ℓ h) _ hkS)
                p.half hk G⟩) }

/-- **Theorem 5.3 with `δ_o` the minimum over the intrinsic odd filter, without `hx`** (PROVED):
the assembly `restrictedConverseGenuine_of_leavesBrO` at `RCLeavesMS3b.toRCLeavesBrO`, with the
clearing target from `Ms3Clearing.clrLeafS3_target`, over the canonical base `base3 Lv D₀ C₀ T`
and the pinned stage setups `Θ`. Its leaves are those of
`Ms3Interface.restrictedConverseGenuine_of_leavesMS3all` without the minimum statement `hmin`,
with (F.3) and (3.5) on the intrinsic filter taken before the minimum. -/
theorem restrictedConverseGenuine_of_leavesMS3b (Lv : GenusLeaves)
    (hBFH : Nonvanishing.BFHNonvanishing)
    (hWN : PrintsAnalytic.WaldspurgerNonvanishing) (hW : PrintsAnalytic.WaldspurgerCor2)
    (hR : AppE.RamseyAlgebraicModel)
    (D₀ : ∀ ℓ : ℕ, ℤ → WData ℓ) (C₀ : ∀ ℓ : ℕ, CentralNormalization (Ecurve ℓ))
    (T : ℕ → ℤ → Finset ℕ)
    (Θ : ∀ ℓ : ℕ, ∀ h : ℤ, ThetaSetup ((dataM (base3 Lv D₀ C₀ T) C₀ T ℓ h).withHstar h))
    (pins : SetupPins3 Lv D₀ C₀ T Θ)
    (hTa : ∀ ℓ : ℕ, ∀ h : ℤ, T ℓ h ⊆ avoidSet ℓ h)
    (L : RCLeavesMS3b Lv hWN hW hR D₀ C₀ T Θ pins) : RestrictedConverseGenuine :=
  restrictedConverseGenuine_of_leavesBrO Lv.P (L.toRCLeavesBrO hBFH hTa)
    (fun _ _ h => Eq35LeafS3.toTarget h) (fun ℓ W h h1 => Ms3Clearing.clrLeafS3_target ℓ W h h1)
    (fun _ _ h => h)

end ZInQ.Contrib.OneProof.Ms3OddMin
