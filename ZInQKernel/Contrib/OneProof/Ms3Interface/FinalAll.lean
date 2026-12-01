import ZInQKernel.Contrib.OneProof.Ms3Interface.Base
import ZInQKernel.Contrib.OneProof.Ms3Interface.Rows
import ZInQKernel.Contrib.OneProof.Ms3Interface.Post
import ZInQKernel.Contrib.OneProof.Ms3Interface.Eq35
import ZInQKernel.Contrib.OneProof.Ms3OddAppF.Leaves
import ZInQKernel.Contrib.OneProof.Ms3OddAppF.ExtraRowsSel

/-!
# Theorem 5.3 with the interface fixes, the corrected clearing and the sieved odd route

Manuscript `diophantine_zq.tex`, Theorem 5.3 (tex 2403–2446, 2584–2603).

`restrictedConverseGenuine_of_leavesMS3all` is the successor of
`Ms2Final.restrictedConverseGenuine_of_leavesMS2` that combines three routes, by the same generic
assembly (`restrictedConverseGenuine_of_leavesBrT`) with the construction of
`RCLeavesMS2.toRCLeavesBrT`:

* the interface fixes (this directory): the canonical base `base3` (partition certificate and
  genus indices installed), the pinned stage setups (`SetupPins3`), so that `hB`, `partition`,
  `rows.hr`, `rows.sel`, `rows.R.tame` are PROVED and `rows.R.elkik`, `cmj` come from the genus
  leaves; the pinned support of the coefficient datum (`hS6` PROVED); `frobTrace` from the global
  `EichlerShimuraReduction`; the faithful calibration orders and the cohomology shape
  (`cal3ModelLeafCore`);
* the corrected clearing leaf `Ms3Clearing.ClearingLeafS3` in place of `W8aClearingInputsL9`
  (whose field `full` cannot hold);
* the switching leaves of Proposition 9.6 on the empty chain support (`Ms3Switches.SwitchLeaves`,
  inside `PostLeavesMS3.sw`) in place of `BuiltSwitchConfigs`;
* the reduced (3.5) inputs (`Ms3Eq35`) with the repair matrices pinned to the stage models and the
  comparisons to the stage composites (`CentralComparisonRep3`), and the outer input of the text
  (`OuterPinnedLarge`: the starting models the package's on an outer-large set of each sequence)
  in place of `OuterPinnedNoGen`; the (3.5) leaf is `Eq35LeafS3` (`Eq35InputsAll`);
* the odd App F inputs at the sieved stage with the corrected package
  (`Ms3OddAppF.Ms3OddAppFLeaves`: (F.5) and (O.7) at the extra indices PROVED from their leaves);
  its field `selOdd` is PROVED here for the pinned setups (`selOdd3`, from the genus instance of
  the printed leaves), so the leaves are taken at that proof (`Ms3OddAppFLeaves3`).

* `selOdd3` (PROVED); `Ms3OddAppFLeaves3`, `Ms3OddAppFLeaves3.toLeaves` (definitions);
* `RCLeavesMS3all` (definition, data); `RCLeavesMS3all.toRCLeavesBrT` (definition);
* **`restrictedConverseGenuine_of_leavesMS3all`** (PROVED).

Kinds: definitions and PROVED.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms3Interface

open NumberField IsDedekindDomain
open ZInQ ZInQ.Manuscript ZInQ.Manuscript.RC ZInQ.Manuscript.RC.TateWiring ZInQ.Manuscript.RC.Wiring
open ZInQ.Manuscript.SelmerTwoPower ZInQ.Contrib.CloudB3RC53
open ZInQ.Manuscript.RC.PrintsArith (SerreThm3 CMjInteger)
open ZInQ.Contrib.CloudB3RC53.CST (newformLevel)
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
open ZInQ.Manuscript.RC.GenusData (GenusLeaves genusData genusOddInstance_of_leaves)
open ZInQ.Contrib.OneProof.Ms2Final
open ZInQ.Contrib.OneProof.Ms3OddAppF (Ms3OddAppFLeaves Ms3Gap_oddMinimum RefsOdd
  extraRows_hSunit SievedConstituentInputs selOdd_genusData)

/-- Modularity in newform form from the genus leaves (PROVED). -/
theorem hM3 (Lv : GenusLeaves) : PrintsAnalytic.ModularNewform :=
  modularNewform_of_fields Lv.P Lv.shimuraEmbeddings Lv.carayolEulerFactors Lv.faltingsRigidity

/-! ## The selection on the intrinsic odd filter -/

/-- A selection property is carried along an identification of instances (PROVED). -/
theorem selG_of_heq {ℓ : ℕ} {W W' : WData ℓ} (e : W' = W) {I : GenusOddInstance W}
    {I' : GenusOddInstance W'} (hI : HEq I I') (Q : ℤ → Prop)
    (h : ∀ n, Q n → (I'.selG n).isSome) : ∀ n, Q n → (I.selG n).isSome := by
  subst e
  obtain rfl := eq_of_heq hI
  exact h

variable {Lv : GenusLeaves} {D₀ : ∀ ℓ : ℕ, ℤ → WData ℓ}
  {C₀ : ∀ ℓ : ℕ, CentralNormalization (Ecurve ℓ)} {T : ℕ → ℤ → Finset ℕ}

/-- **The genus selection of the pinned setups has a value on the intrinsic odd filter**
(PROVED, `selOdd_genusData`): the field `selOdd` of the odd App F leaves. The unit support
`avoidSet ℓ h` contains the primes of `2N` and of `h`. -/
theorem selOdd3 (P : Prints)
    {Θ : ∀ ℓ : ℕ, ∀ h : ℤ, ThetaSetup ((dataM (base3 Lv D₀ C₀ T) C₀ T ℓ h).withHstar h)}
    (pins : SetupPins3 Lv D₀ C₀ T Θ) {ℓ : ℕ} (hℓ : 0 < ℓ) {h : ℤ} (hG : IsGenusPartner ℓ h) :
    ∀ i (n : ℕ), Stages.positivePrepared (avoidSet ℓ h) (n : ℤ) →
      Stages.stageTest (Θ ℓ h).s.q i (n : ℤ) → ((Θ ℓ h).I.selG (n : ℤ)).isSome := by
  intro i n hn _
  refine selG_of_heq (base3_pre_eq Lv D₀ C₀ T (cond3_of_setup P Θ hℓ hG))
    (pins.hI ℓ h (cond3_of_setup P Θ hℓ hG)) (Stages.positivePrepared (avoidSet ℓ h))
    (selOdd_genusData Lv hℓ _ (cond3_of_setup P Θ hℓ hG).2 (C₀ ℓ) ?_ ?_) _ hn
  · intro p hp hd
    rcases hp.dvd_mul.mp hd with h1 | h1
    · exact Finset.mem_union_left _ (Finset.mem_union_left _
        (AddressLeaf.mem_S0_of_dvd_six hp (dvd_trans h1 (by norm_num))))
    · exact Finset.mem_union_right _ (Nat.mem_primeFactors.mpr ⟨hp, h1,
        (Ms2OddSide.newformLevel_eq_level (ℓ := ℓ) ▸ (neZero_level P hℓ).out)⟩)
  · intro p hp hd
    exact Finset.mem_union_left _ (Finset.mem_union_right _
      (Nat.mem_primeFactors.mpr ⟨hp, Int.natCast_dvd.mp hd |>.trans (by rfl), by
        intro h0
        have : (h : ℤ) = 0 := Int.natAbs_eq_zero.mp h0
        exact absurd hG.1 (by omega)⟩))

/-! ## The odd App F leaves at the proved selection -/

section OddLeaves

variable {P : Prints} {hM : PrintsAnalytic.ModularNewform}
  {shim : ZInQ.Contrib.RC53Assist.NewformGlueG0.Descent.Shimura1973EmbeddedEigenforms}
  {car : ZInQ.Contrib.RC53Assist.NewformGlueG0.Descent.Carayol1986RationalNewformEulerFactors}
  {fal : ZInQ.Contrib.RC53Assist.NewformGlueG0.Descent.Faltings1983EulerFactorRigidityQ}
  {D : ∀ ℓ : ℕ, ℤ → WData ℓ}
  {Θ' : ∀ ℓ : ℕ, ∀ h : ℤ, ThetaSetup ((dataM D C₀ T ℓ h).withHstar h)}

/-- **The odd App F leaves at a given selection on the intrinsic odd filter**: the fields of
`Ms3OddAppF.Ms3OddAppFLeaves` other than `selOdd`. Kind: definition (data). -/
structure Ms3OddAppFLeaves3 (hK : KSpec (kSelection C₀ T))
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
  /-- the budget of the rough companion -/
  A : ℕ
  /-- the constant of (F.3) -/
  CE : ℤ
  /-- the constant of (3.5) -/
  CR : ℤ
  /-- (F.3) on the intrinsic odd filter (tex 10140–10145) -/
  h33 : F3At (Ms3OddAppF.intrinsicData ((dataM (fun ℓ h => withTheta (D ℓ h) (Θ' ℓ h).rep) C₀ T ℓ
      h).withChoices h δ) (avoidSet ℓ h)) A CE
  /-- (3.5) on the intrinsic odd filter (tex 2441–2447) -/
  h35 : Eq35At (Ms3OddAppF.intrinsicData ((dataM (fun ℓ h => withTheta (D ℓ h) (Θ' ℓ h).rep) C₀ T
      ℓ h).withChoices h δ) (avoidSet ℓ h)) A CR
  /-- the assembly's `δ` is the manuscript's `δ_o` (isolated interface statement) -/
  hmin : Ms3Gap_oddMinimum (shim := shim) (car := car) (fal := fal) hK X hB hadm hSel hG hodd hℓ c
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

/-- **`Ms3OddAppFLeaves` from the leaves at the selection** (definition). -/
def Ms3OddAppFLeaves3.toLeaves {hK : KSpec (kSelection C₀ T)}
    {X : ∀ ℓ : ℕ, ∀ hadm : Adm ℓ, SelmerCorankOne (Ecurve ℓ) → ∀ h : ℤ, IsGenusPartner ℓ h →
      Odd2Leaves P hM hadm.1 (Θ' ℓ h)}
    {hB : ∀ (ℓ : ℕ) (_ : Adm ℓ) (_ : SelmerCorankOne (Ecurve ℓ)) (h : ℤ) (_ : IsGenusPartner ℓ h),
      supportOfK (kSelection C₀ T) ℓ h ⊆ (Θ' ℓ h).s.B}
    {ℓ : ℕ} {hadm : Adm ℓ} {hSel : SelmerCorankOne (Ecurve ℓ)} {h : ℤ}
    {hG : IsGenusPartner ℓ h} {δ : ℤ}
    {hodd : ¬ ((dataM (fun ℓ h => withTheta (D ℓ h) (Θ' ℓ h).rep) C₀ T ℓ h).withChoices h
      δ).OddEmptyUnit} {hℓ : 0 < ℓ}
    {c : CompanionLeaf
      ((dataM (fun ℓ h => withTheta (D ℓ h) (Θ' ℓ h).rep) C₀ T ℓ h).withChoices h δ)}
    {selOdd : ∀ i (n : ℕ), Stages.positivePrepared (avoidSet ℓ h) (n : ℤ) →
      Stages.stageTest (Θ' ℓ h).s.q i (n : ℤ) → ((Θ' ℓ h).I.selG (n : ℤ)).isSome}
    (L : Ms3OddAppFLeaves3 (shim := shim) (car := car) (fal := fal) hK X hB hadm hSel hG hodd hℓ c
      selOdd) :
    Ms3OddAppFLeaves (shim := shim) (car := car) (fal := fal) hK X hB hadm hSel hG hodd hℓ c where
  A := L.A
  CE := L.CE
  CR := L.CR
  h33 := L.h33
  h35 := L.h35
  hmin := L.hmin
  selOdd := selOdd
  refsOdd := L.refsOdd
  hdata := L.hdata

end OddLeaves

/-! ## The leaves and the theorem -/

/-- **The leaves of Theorem 5.3 with the three routes combined**, over the canonical base
`base3 Lv D₀ C₀ T` and the pinned stage setups `Θ`: the fields of `RCLeavesMS2` without `cmj`,
`hB` and `partition`, with the rows at the PROVED scale, selection and tame exclusion, the two
global statements `hES`, `hK1`, and at every final datum `PostLeavesMS3` (support pinned,
corrected clearing leaf, faithful calibration) and the odd App F leaves at the sieved stage
(`Ms3OddAppFLeaves3`, at the PROVED selection `selOdd3`). Kind: definition (data). -/
structure RCLeavesMS3all (Lv : GenusLeaves) (hWN : PrintsAnalytic.WaldspurgerNonvanishing)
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
  /-- the trace of an arithmetic Frobenius on the Tate module is `r + 1 − #Ẽ(𝔽_r)` at a prime of
  good reduction of the minimal model (Silverman, AEC V.2.3.1, VII.3.1(b), VII.4.1; tex 3509–3512,
  3686): gives `FrobeniusTrace` of every curve -/
  hES : EichlerShimuraReduction
  /-- the rank-one Kummer statement used for the cohomology shape of the calibration models -/
  hK1 : ZInQ.Manuscript.RC.KummerCorankOneGlue
  /-- the inputs of the genuine Appendix E chain at the level `N₀ ℓ` -/
  appE : ∀ (ℓ : ℕ) (hadm : Adm ℓ),
    @ZInQ.Manuscript.Ms2AppE.AppEGenuineInputs (Ecurve ℓ) (pre2_isElliptic hadm)
      (EvenUpperText.N₀ ℓ) (ms2_level Lv.P ℓ hadm) (C₀ ℓ)
  /-- the theta-side leaves with constructed rows at every genus partner, at the PROVED scale,
  selection and tame exclusion of the pinned setups -/
  rows : ∀ ℓ : ℕ, ∀ hadm : Adm ℓ, SelmerCorankOne (Ecurve ℓ) → ∀ h : ℤ,
    ∀ hG : IsGenusPartner ℓ h,
    Ms3OddRowLeaves Lv.P (hM3 Lv) hadm (Θ ℓ h) (hr3 Lv.P pins hadm.1 hG)
      (sel3 Lv.P pins hadm.1 hG) (@tame3 Lv D₀ C₀ T Θ pins ℓ h (neZero_level Lv.P hadm.1))
  /-- the reduced (3.5) inputs with the stage pins and the outer input of the text, at every
  genus partner (`Eq35InputsAll`) -/
  eq35 : ∀ (ℓ : ℕ) (hadm : Adm ℓ), SelmerCorankOne (Ecurve ℓ) → ∀ h : ℤ, IsGenusPartner ℓ h →
    @Eq35InputsAll ℓ (pre2_isElliptic hadm)
      ((dataM (fun ℓ h => withTheta (base3 Lv D₀ C₀ T ℓ h) (Θ ℓ h).rep) C₀ T ℓ h).withHstar h)
      riPrints (Ms3Eq35.level_ne_zero_of_prints Lv.P hadm)
  /-- the post leaves and the odd App F leaves at the sieved stage, at every final datum -/
  post : ∀ (ℓ : ℕ) (hadm : Adm ℓ) (hSel : SelmerCorankOne (Ecurve ℓ)) (h : ℤ)
    (hG : IsGenusPartner ℓ h) (δ : ℤ),
    IsLeast (dataM (fun ℓ h => withTheta (base3 Lv D₀ C₀ T ℓ h) (Θ ℓ h).rep) C₀ T ℓ h).depthSet
      δ →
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
      Nonempty (Ms3OddAppFLeaves3 (P := Lv.P) (hM := hM3 Lv) (shim := Lv.shimuraEmbeddings)
        (car := Lv.carayolEulerFactors) (fal := Lv.faltingsRigidity) (D := base3 Lv D₀ C₀ T)
        (C₀ := C₀) (T := T) (Θ' := Θ) (kSpecM Lv.P C₀ T)
        (fun ℓ hadm hSel h hG => ((rows ℓ hadm hSel h hG).toMs2 Lv.elkik).toOdd2Leaves)
        (fun ℓ _ _ h _ => hB3 pins ℓ h) hadm hSel hG hodd hℓ c
        (selOdd3 Lv.P pins hadm.1 hG))

variable {hWN : PrintsAnalytic.WaldspurgerNonvanishing}
  {hW : PrintsAnalytic.WaldspurgerCor2} {hR : AppE.RamseyAlgebraicModel}
  {Θ : ∀ ℓ : ℕ, ∀ h : ℤ, ThetaSetup ((dataM (base3 Lv D₀ C₀ T) C₀ T ℓ h).withHstar h)}
  {pins : SetupPins3 Lv D₀ C₀ T Θ}

/-- The theta-side leaves of `Odd2Leaves` from the rows (definition). -/
def RCLeavesMS3all.X (L : RCLeavesMS3all Lv hWN hW hR D₀ C₀ T Θ pins) :
    ∀ ℓ : ℕ, ∀ hadm : Adm ℓ, SelmerCorankOne (Ecurve ℓ) → ∀ h : ℤ, IsGenusPartner ℓ h →
      Odd2Leaves Lv.P (hM3 Lv) hadm.1 (Θ ℓ h) :=
  fun ℓ hadm hSel h hG => ((L.rows ℓ hadm hSel h hG).toMs2 Lv.elkik).toOdd2Leaves

/-- The inputs of the auxiliary factor and the even upper estimate (definition): the partition
bridge PROVED (`partition3`). -/
def RCLeavesMS3all.auxEven (L : RCLeavesMS3all Lv hWN hW hR D₀ C₀ T Θ pins) :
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

/-- **The leaves of the generic assembly from `RCLeavesMS3all`** (definition): the construction of
`RCLeavesMS2.toRCLeavesBrT` over the canonical base `base3 Lv D₀ C₀ T`, with the corrected
clearing predicate `Ms3Clearing.ClrLeafS3`, the post leaves from `PostLeavesMS3.toPostLeavesT`
and the odd models from `Ms3OddAppFLeaves.oddModels`. -/
def RCLeavesMS3all.toRCLeavesBrT (L : RCLeavesMS3all Lv hWN hW hR D₀ C₀ T Θ pins)
    (hBFH : Nonvanishing.BFHNonvanishing)
    (hTa : ∀ ℓ : ℕ, ∀ h : ℤ, T ℓ h ⊆ avoidSet ℓ h) :
    RCLeavesBrT Eq35LeafS3 (fun _ W => PostLeavesT Ms3Clearing.ClrLeafS3 W) where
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
    exact p.toPostLeavesT (kSpecM Lv.P C₀ T) (o.toLeaves.oddModels hδ) hWN hW hR Lv.P.bcdt rfl

/-- **Theorem 5.3 with the interface fixes, the corrected clearing and the sieved odd route**
(PROVED): the generic assembly `restrictedConverseGenuine_of_leavesBrT` at
`RCLeavesMS3all.toRCLeavesBrT`, with the clearing target from `Ms3Clearing.clrLeafS3_target`,
over the canonical base `base3 Lv D₀ C₀ T` and the pinned stage setups `Θ`. -/
theorem restrictedConverseGenuine_of_leavesMS3all (Lv : GenusLeaves)
    (hBFH : Nonvanishing.BFHNonvanishing)
    (hWN : PrintsAnalytic.WaldspurgerNonvanishing) (hW : PrintsAnalytic.WaldspurgerCor2)
    (hR : AppE.RamseyAlgebraicModel)
    (D₀ : ∀ ℓ : ℕ, ℤ → WData ℓ) (C₀ : ∀ ℓ : ℕ, CentralNormalization (Ecurve ℓ))
    (T : ℕ → ℤ → Finset ℕ)
    (Θ : ∀ ℓ : ℕ, ∀ h : ℤ, ThetaSetup ((dataM (base3 Lv D₀ C₀ T) C₀ T ℓ h).withHstar h))
    (pins : SetupPins3 Lv D₀ C₀ T Θ)
    (hTa : ∀ ℓ : ℕ, ∀ h : ℤ, T ℓ h ⊆ avoidSet ℓ h)
    (L : RCLeavesMS3all Lv hWN hW hR D₀ C₀ T Θ pins) : RestrictedConverseGenuine :=
  restrictedConverseGenuine_of_leavesBrT Lv.P (L.toRCLeavesBrT hBFH hTa)
    (fun _ _ h => Eq35LeafS3.toTarget h) (fun ℓ W h h1 => Ms3Clearing.clrLeafS3_target ℓ W h h1)
    (fun _ _ h => h)

end ZInQ.Contrib.OneProof.Ms3Interface
