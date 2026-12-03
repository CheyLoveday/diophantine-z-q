import ZInQKernel.Contrib.OneProof.Ms7Mx.CalN.PostF
import ZInQKernel.Contrib.OneProof.Ms7Mx.CCLIQ.Core
import ZInQKernel.Contrib.OneProof.Ms7Mx.G3.Nos
import ZInQKernel.Contrib.OneProof.Ms7E6.Reg.PrimFinal

/-!
# Base zero at the produced package: the witnesses of the narrowed base-zero leaf fixed

Manuscript `diophantine_zq.tex`, base zero (tex 4330–4376); the support conditions read by the
stage comparisons (the character's support, tex 2720–2741, 2729–2730, 4489–4490; full rational
`2`-power torsion, tex 2839, 5276–5277).

The leaf `rep` of the post leaves asks `Ms75Final.BaseZeroLeafE9Mx pkg hcomp hls hadm`: at every
chain slot of the address `0`, `Ms75Final.BaseZeroInputs4LMx`, i.e. some support `S'` with
`S' ⊆ P_K ∪ (places of the chain)` and full `2`-power torsion, the condition
`Ms7Mx.E4.PkInStageSupport A.P A.Gs`, the leaf `Ms7Mx.E4.KummerUnramifiedGoodOdd`, and the inputs
`BaseZeroInputs4LAt` at those choices. Here these five witnesses are fixed:

* `S' := P_K`, `hS'` the inclusion, its full torsion from `P_K = placesTwoN` and
  `Ms2Final.pkg2_full` (`fullTorsion_Pk`), for every address package;
* the Kummer leaf from the division-tower print of the theorem (`hDT`), through
  `Ms7Mx.G3.divTowerUnramifiedGoodOdd_of_divTowers` and
  `Ms7Mx.E4.kummerUnramifiedGoodOdd_of_divTower`
  (`kummerUnramifiedGoodOdd_of_divTowersAll`);
* `PkInStageSupport` is a hypothesis of the narrowed inputs; it holds at the produced package:
  the chain slots of `CCLIQ.coreFamily6G` are `Ms4Repair.addrCoreOf I M …`, whose presentation is
  `Ms4Address.stagedPresentationOf I` (`Ms7Mx.E4.pkInStageSupport_stagedPresentationOf`), and
  `CoreSlot.retarget`, `CoreSlot.toSlot` keep the presentation's `P_K`, `S₀` and the stages.

Definitions and results:

* `BaseZeroInputs4LMxP`, `SlotBaseZero9AtMxP`, `BaseZeroLeafE9MxP` (definitions, `Prop`): the
  narrowed inputs, slot leaf and leaf with the witnesses fixed;
* `SlotPk`, `PackageSlotPk`, `CoreSlotPk`, `CoreFamilyPk` (definitions, `Prop`): the condition
  `PkInStageSupport` at the chain slots;
* **`BaseZeroLeafE9MxP.toMx`** (PROVED): at a package whose address-`0` chain slots satisfy
  `PkInStageSupport`, the new leaf gives `Ms75Final.BaseZeroLeafE9Mx` (new ⇒ old);
* **`coreFamilyPk_coreMS77`**, **`slotPk_w6hAddrData_ofCore6R`**, **`packageSlotPk_ofCoreMS77`**
  (PROVED): the condition at the produced package of the theorem.

Change record (interface narrowing of the leaf field `rep`): old type — the existential of the
five witnesses `S'`, `hS'`, `hFull'`, `hPk0`, `hleaf` in `BaseZeroInputs4LMx`; new type — the
witnesses fixed (`S' := P_K` and its full torsion, and the Kummer leaf from `hDT`, for every address
package; `PkInStageSupport` proved at the produced package); tex 2720–2741, 4489–4490, 2839,
5276–5277; satisfiability — satisfiable at the theorem's instance; the new leaf implies the old one
(`toMx`), so witnesses are removed and no content is added.

Kinds: definitions and PROVED.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms7Mx.MQ

open NumberField IsDedekindDomain Filter
open ZInQ.Manuscript ZInQ.Manuscript.RC ZInQ.Manuscript.RC.Wiring
open ZInQ.Contrib.CloudB3RC53
open ZInQ.Manuscript.RC.Limits (MilneADT_I_2_8)
open ZInQ.Manuscript.RC.Local (IwasawaGenerators)
open ZInQ.Manuscript.RC.CoefModules (FullTorsion)
open ZInQ.Manuscript.RC.BaseZeroLeaf (curveOver)
open ZInQ.Contrib.OneProof.GenuineSelmer (AddressPackage)
open ZInQ.Contrib.OneProof.GenuineSelmerW (CompanionFactSeven)
open ZInQ.Contrib.OneProof.Ms2Heegner (InputsOver)
open ZInQ.Contrib.OneProof.Ms5Final.EmptyChain (AddrSlot GenuineSelmerPackageE)
open ZInQ.Contrib.OneProof.Ms6Final.EmptyChain (BaseZeroSlotModel CoreSlot CoreFamily6)

/-- The division-tower print of the theorem at `ℓ`, at every number field (the binder
`hDT ℓ hadm`). Kind: definition (`Prop`). -/
abbrev DivTowersAll (ℓ : ℕ) [(Ecurve ℓ).IsElliptic] : Prop :=
  ∀ (K : Type) [Field K] [NumberField K],
    Ms7Mx.G3.DivTowersUnramifiedGoodOdd ((Ecurve ℓ).baseChange K)

section Slot

variable {ℓ : ℕ} [(Ecurve ℓ).IsElliptic] {W : WData ℓ} {C : TateCoef (Ecurve ℓ)} {F : Family}
  {Ψ : GenuineFamilyMovingCharacter C.K ℓ F.Q} {U : Ultrafilter ℕ}
  {hU : (U : Filter ℕ) ≤ cofinite} {h28 : MilneADT_I_2_8} {hI : IwasawaGenerators}

/-- **Full `2`-power torsion on `P_K`** at every address package (`P_K = placesTwoN`,
`Ms2Final.pkg2_full`). Kind: PROVED. -/
theorem fullTorsion_Pk (A : AddressPackage C W.toRCData F 0 Ψ U hU h28 hI)
    (hls : Ms7E1.LevelSupport3) (hadm : Adm ℓ) :
    ∀ n : ℕ, FullTorsion C.K A.P.Pk (curveOver ℓ C.K) (2 ^ n) := by
  intro n
  rw [A.P.hPk]
  exact (Ms2Final.pkg2_full (placesTwoN C.K ℓ) (fun v hv =>
    Ms4Address.mem_placesTwoN_of_sixEll hadm.1 (Ms7Mx.E4.h3_of_levelSupport3 hls hadm) v hv)).full n

/-- **The Kummer leaf from the division-tower print**. Kind: PROVED. -/
theorem kummerUnramifiedGoodOdd_of_divTowersAll (hDT : DivTowersAll ℓ)
    {S : Set (HeightOneSpectrum (𝓞 C.K))}
    (hFull : ∀ n : ℕ, FullTorsion C.K S (curveOver ℓ C.K) (2 ^ n)) :
    Ms7Mx.E4.KummerUnramifiedGoodOdd ((Ecurve ℓ).baseChange C.K) hFull :=
  Ms7Mx.E4.kummerUnramifiedGoodOdd_of_divTower _ hFull
    (Ms7Mx.G3.divTowerUnramifiedGoodOdd_of_divTowers _ (hDT C.K))

/-- **The base-zero inputs at a chain slot, with the witnesses fixed** (tex 4330–4376): given
`PkInStageSupport`, the inputs `BaseZeroInputs4LAt` at the support `P_K ∪ (places of the chain)` and
the stage comparisons built from `S' := P_K`, its full torsion and the Kummer leaf from `hDT`.
Kind: definition (`Prop`). -/
def BaseZeroInputs4LMxP (A : AddressPackage C W.toRCData F 0 Ψ U hU h28 hI)
    (hcomp : CompanionFactSeven W.toRCData) (hM : InputsOver W.toRCData.kfin Ψ)
    (hls : Ms7E1.LevelSupport3) (hadm : Adm ℓ) (hDT : DivTowersAll ℓ) : Prop :=
  ∀ hPk0 : Ms7Mx.E4.PkInStageSupport A.P A.Gs,
    Nonempty (Ms75Final.BaseZeroInputs4LAt A hcomp hM (A.P.Pk ∪ Set.range A.P.pl)
      (Ms7Mx.E4.fullTorsion_union A.P Set.subset_union_left (fullTorsion_Pk A hls hadm))
      (Ms7Mx.E4.smOfAddressUnionLS A hPk0 Set.subset_union_left (fullTorsion_Pk A hls hadm)
        (kummerUnramifiedGoodOdd_of_divTowersAll hDT
          (Ms7Mx.E4.fullTorsion_union A.P Set.subset_union_left (fullTorsion_Pk A hls hadm)))
        hls hadm))

/-- **The inputs with the witnesses fixed give the narrowed inputs** (PROVED). -/
theorem BaseZeroInputs4LMxP.toMx {A : AddressPackage C W.toRCData F 0 Ψ U hU h28 hI}
    {hcomp : CompanionFactSeven W.toRCData} {hM : InputsOver W.toRCData.kfin Ψ}
    {hls : Ms7E1.LevelSupport3} {hadm : Adm ℓ} {hDT : DivTowersAll ℓ}
    (h : BaseZeroInputs4LMxP A hcomp hM hls hadm hDT)
    (hPk0 : Ms7Mx.E4.PkInStageSupport A.P A.Gs) :
    Ms75Final.BaseZeroInputs4LMx A hcomp hM hls hadm :=
  ⟨A.P.Pk, Set.subset_union_left, fullTorsion_Pk A hls hadm, hPk0,
    kummerUnramifiedGoodOdd_of_divTowersAll hDT _, h hPk0⟩

end Slot

section Slots

variable {ℓ : ℕ} [(Ecurve ℓ).IsElliptic] {C : TateCoef (Ecurve ℓ)} {D : RCData ℓ} {F : Family}
  {x : Addr F.b} {Ψ : GenuineFamilyMovingCharacter C.K ℓ F.Q} {U : Ultrafilter ℕ}
  {hU : (U : Filter ℕ) ≤ cofinite} {h28 : MilneADT_I_2_8} {hI : IwasawaGenerators}

/-- **`PkInStageSupport` at a slot**: at a chain slot, for its package; at a no-chain slot, no
condition. Kind: definition (`Prop`). -/
def SlotPk : AddrSlot C D F x Ψ U hU h28 hI → Prop
  | .chain A _ => Ms7Mx.E4.PkInStageSupport A.P A.Gs
  | .noChain _ => True

/-- **`PkInStageSupport` at a core slot**. Kind: definition (`Prop`). -/
def CoreSlotPk : CoreSlot C D F x Ψ U hU h28 hI → Prop
  | .chain A _ => Ms7Mx.E4.PkInStageSupport A.P A.Gs
  | .noChain _ => True

/-- **Retargeting and packaging keep the condition** (`retargetP` keeps `P_K` and `S₀`,
`toPackage` keeps the presentation and the stages). Kind: PROVED. -/
theorem slotPk_toSlot_retarget (D' : RCData ℓ) :
    ∀ (s : CoreSlot C D F x Ψ U hU h28 hI), CoreSlotPk s → ∀ hp ht,
      SlotPk ((s.retarget D').toSlot hp ht)
  | .chain _ _, hs, _, _ => hs
  | .noChain _, _, _, _ => trivial

end Slots

section Leaf

variable {ℓ : ℕ} [(Ecurve ℓ).IsElliptic] {W : WData ℓ}

/-- **Base zero at a slot of the address `0`, with the witnesses fixed**. Kind: definition
(`Prop`). -/
def SlotBaseZero9AtMxP {C : TateCoef (Ecurve ℓ)} {F : Family}
    {Ψ : GenuineFamilyMovingCharacter C.K ℓ F.Q} {U : Ultrafilter ℕ}
    {hU : (U : Filter ℕ) ≤ cofinite} {h28 : MilneADT_I_2_8} {hI : IwasawaGenerators}
    (hcomp : CompanionFactSeven W.toRCData) (hls : Ms7E1.LevelSupport3) (hadm : Adm ℓ)
    (hDT : DivTowersAll ℓ) : AddrSlot C W.toRCData F 0 Ψ U hU h28 hI → Prop
  | .chain A _ => ∀ hM : InputsOver W.toRCData.kfin Ψ, BaseZeroInputs4LMxP A hcomp hM hls hadm hDT
  | .noChain N => Nonempty (BaseZeroSlotModel C N.L)

/-- **The slot leaf with the witnesses fixed gives the narrowed slot leaf**, given the condition
at the slot (PROVED). -/
theorem SlotBaseZero9AtMxP.toMx {C : TateCoef (Ecurve ℓ)} {F : Family}
    {Ψ : GenuineFamilyMovingCharacter C.K ℓ F.Q} {U : Ultrafilter ℕ}
    {hU : (U : Filter ℕ) ≤ cofinite} {h28 : MilneADT_I_2_8} {hI : IwasawaGenerators}
    {hcomp : CompanionFactSeven W.toRCData} {hls : Ms7E1.LevelSupport3} {hadm : Adm ℓ}
    {hDT : DivTowersAll ℓ} :
    ∀ {a : AddrSlot C W.toRCData F 0 Ψ U hU h28 hI}, SlotPk a →
      SlotBaseZero9AtMxP hcomp hls hadm hDT a → Ms75Final.SlotBaseZero9AtMx hcomp hls hadm a
  | .chain _ _, hp, h => fun hM => (h hM).toMx hp
  | .noChain _, _, h => h

/-- **The base-zero leaf with the witnesses fixed** (tex 4330–4376): under the rank hypotheses, at
every final family, base zero at the slot of the address `0`. Kind: definition (`Prop`). -/
def BaseZeroLeafE9MxP (pkg : GenuineSelmerPackageE W) (hcomp : CompanionFactSeven W.toRCData)
    (hls : Ms7E1.LevelSupport3) (hadm : Adm ℓ) (hDT : DivTowersAll ℓ) : Prop :=
  SelmerCorankOneOverK ℓ W.toRCData.kfin → AnalyticRank (Etw ℓ W.toRCData.kfin) 0 →
    ∀ Co Ce : ℤ, ∀ F : Family, ∀ hF : W.toRCData.FinalFamilyAt Co Ce F,
      SlotBaseZero9AtMxP hcomp hls hadm hDT ((pkg.fam Co Ce F hF).addr 0)

/-- **The condition at the address-`0` slots of a package**. Kind: definition (`Prop`). -/
def PackageSlotPk (pkg : GenuineSelmerPackageE W) : Prop :=
  ∀ Co Ce : ℤ, ∀ F : Family, ∀ hF : W.toRCData.FinalFamilyAt Co Ce F,
    SlotPk ((pkg.fam Co Ce F hF).addr 0)

/-- **New ⇒ old**: at a package whose address-`0` chain slots satisfy `PkInStageSupport`, the
leaf with the witnesses fixed gives `Ms75Final.BaseZeroLeafE9Mx` (PROVED). -/
theorem BaseZeroLeafE9MxP.toMx {pkg : GenuineSelmerPackageE W}
    {hcomp : CompanionFactSeven W.toRCData} {hls : Ms7E1.LevelSupport3} {hadm : Adm ℓ}
    {hDT : DivTowersAll ℓ} (hP : PackageSlotPk pkg) (h : BaseZeroLeafE9MxP pkg hcomp hls hadm hDT) :
    Ms75Final.BaseZeroLeafE9Mx pkg hcomp hls hadm :=
  fun hSel hk Co Ce F hF => SlotBaseZero9AtMxP.toMx (hP Co Ce F hF) (h hSel hk Co Ce F hF)

end Leaf

section Produced

/-- **`PkInStageSupport` at every chain slot of a core family**. Kind: definition (`Prop`). -/
def CoreFamilyPk {D₀ : ∀ ℓ : ℕ, ℤ → WData ℓ} {kSel : ℕ → ℤ → ℤ}
    {serre : PrintsArith.SerreThm3} {cmj : PrintsArith.CMjInteger} {milne : MilneADT_I_2_8}
    {iwasawa : IwasawaGenerators} (core : CoreFamily6 D₀ kSel serre cmj milne iwasawa) : Prop :=
  ∀ (ℓ : ℕ) (h : ℤ) (hadm : Adm ℓ) hcf F hFa hc x,
    letI := Ms2Final.pkg2_elliptic hadm.1
    letI := Ms2Final.pkg2_full (Ms3Interface.postSupport3 D₀ kSel ℓ h 0)
      (Ms3Interface.postSupport3_six hadm.1)
    CoreSlotPk (core ℓ h hadm hcf F hFa hc x)

/-- **The produced cores satisfy the condition**: the chain slots of `CCLIQ.coreFamily6G` are
`Ms4Repair.addrCoreOf I M …`, whose presentation is `stagedPresentationOf I`. Kind: PROVED. -/
theorem coreFamilyPk_coreMS77 {D₀ : ∀ ℓ : ℕ, ℤ → WData ℓ} {kSel : ℕ → ℤ → ℤ}
    {serre : PrintsArith.SerreThm3} {cmj : PrintsArith.CMjInteger} {milne : MilneADT_I_2_8}
    {bcdt : ZInQ.Manuscript.PoleS12.BCDTThmA} {hM : PrintsAnalytic.ModularNewform}
    {hGD : ZInQ.Contrib.RC53Assist.CalibrationShape.MilneGlobalDimensionTwo}
    {h51 : ZInQ.Contrib.CloudB3RC53.RankCounts.MilneADT_I_5_1_totallyComplex}
    {h23 : ZInQ.Manuscript.RC.Limits.MilneADT_I_2_3_trivial}
    {hlcd : ZInQ.Contrib.RC53Assist.ResidualBounds.MilneLocalDimensionTwo}
    {hloc : ZInQ.Contrib.RC53Assist.InnerLimitArith.MilneLocalFiniteness}
    {hglob : ZInQ.Contrib.RC53Assist.InnerLimitArith.MilneGlobalFiniteness}
    (iwasawa : IwasawaGenerators)
    (K : Ms7Mx.CCLIQ.CoreInputsMS77G D₀ kSel serre cmj milne bcdt hM hGD h51 h23 hlcd hloc hglob) :
    CoreFamilyPk (Ms7Mx.CCLIQ.coreMS77 iwasawa K) := by
  intro ℓ h hadm hcf F hFa hc x
  unfold Ms7Mx.CCLIQ.coreMS77 Ms7Mx.CCLIQ.coreFamily6G
  split
  · have := Ms2Final.pkg2_elliptic hadm.1
    exact Ms7Mx.E4.pkInStageSupport_stagedPresentationOf _ _
  · trivial

section AddrLemma

open ZInQ ZInQ.Manuscript.RC.TateWiring ZInQ.Manuscript.SelmerTwoPower
open ZInQ.Manuscript.RC.PrintsArith (SerreThm3 CMjInteger)
open ZInQ.Contrib.CloudB3RC53.CST (newformLevel)
open ZInQ.Contrib.OneProof.CommonCoordinateLeaf ZInQ.Contrib.OneProof.GenuineSelmer
open ZInQ.Contrib.OneProof.GenuineSelmerW ZInQ.Contrib.OneProof.MsFinalGlue
open ZInQ.Contrib.OneProof.MsRetarget ZInQ.Manuscript.RC.Wiring.KernelFields
open ZInQ.Contrib.OneProof.Ms2Final ZInQ.Contrib.OneProof.Ms4Final ZInQ.Contrib.OneProof.Ms4Address
open ZInQ.Contrib.OneProof.Ms3Interface ZInQ.Contrib.OneProof.Ms6Final
open ZInQ.Contrib.OneProof.Ms6Final.EmptyChain ZInQ.Contrib.OneProof.Ms7E6

/-- **The address data built from a core with the condition satisfy it**, at every address
(PROVED). The binders are those of `Ms7E6.w6hAddrData_ofCore6R`. -/
theorem slotPk_w6hAddrData_ofCore6R {D₀ : ∀ ℓ : ℕ, ℤ → WData ℓ} {kSel : ℕ → ℤ → ℤ}
    {serre : SerreThm3} {cmj : CMjInteger} {milne : MilneADT_I_2_8} {iwasawa : IwasawaGenerators}
    (core : CoreFamily6 D₀ kSel serre cmj milne iwasawa) (hcore : CoreFamilyPk core)
    {D : ∀ ℓ : ℕ, ℤ → WData ℓ} {ℓ : ℕ} {h δ : ℤ}
    (hDp : (D ℓ h).uPrim = (coordBase6 core ℓ h).uPrim)
    (hDt : (D ℓ h).uTilde = (coordBase6 core ℓ h).uTilde) (hadm : Adm ℓ)
    (hcf : CompanionFact (EmptyChain.idxDataK D₀ kSel ℓ h).toRCData)
    (hP : ∀ (Co Ce : ℤ) (F : Family)
      (_ : ((canonDataK D kSel ℓ h).withChoices h δ).toRCData.FinalFamilyAt Co Ce F)
      (hFa : F.Admissible (EmptyChain.idxDataK D₀ kSel ℓ h).toRCData.S
        (EmptyChain.idxDataK D₀ kSel ℓ h).toRCData.kfin)
      (hc : CharOver serre cmj hadm.1 (EmptyChain.idxDataK D₀ kSel ℓ h).toRCData.kfin F)
      (x : Addr F.b), CorePrimRegularAt core ℓ h hadm hcf F hFa hc x)
    (hε : ∀ (Co Ce : ℤ) (F : Family)
      (_ : ((canonDataK D kSel ℓ h).withChoices h δ).toRCData.FinalFamilyAt Co Ce F)
      (hFa : F.Admissible (EmptyChain.idxDataK D₀ kSel ℓ h).toRCData.S
        (EmptyChain.idxDataK D₀ kSel ℓ h).toRCData.kfin)
      (hc : CharOver serre cmj hadm.1 (EmptyChain.idxDataK D₀ kSel ℓ h).toRCData.kfin F)
      (x : Addr F.b), (unusedAt F x).Nonempty → CoreUnitAt core ℓ h hadm hcf F hFa hc x)
    (hodd : ¬ ((canonDataK D kSel ℓ h).withChoices h δ).OddEmptyUnit)
    (hS2N : ∀ p : ℕ, p.Prime → p ∣ 2 * newformLevel (Ecurve ℓ) →
      p ∈ ((canonDataK D kSel ℓ h).withChoices h δ).toRCData.S)
    (companion : CompanionLeaf ((canonDataK D kSel ℓ h).withChoices h δ))
    (hES : EichlerShimuraReduction) :
    letI := pkg2_elliptic hadm.1
    letI := pkg2_full (postSupport3 D kSel ℓ h δ) (postSupport3_six hadm.1)
    ∀ (Co Ce : ℤ) (F : Family)
      (hF : ((canonDataK D kSel ℓ h).withChoices h δ).FinalFamilyAt Co Ce F) (x : Addr F.b),
      SlotPk (w6hAddrData_ofCore6R core hDp hDt hadm hcf hP hε hodd hS2N companion hES
        Co Ce F hF x) := by
  intro Co Ce F hF x
  have := pkg2_elliptic hadm.1
  exact slotPk_toSlot_retarget _ _ (hcore ℓ h hadm hcf F hF.1 _ x) _ _

/-- **The package of the address data has the condition at its address-`0` slots** (the
families of `w6hPkgE` carry the address data unchanged). The binders are those of
`Ms6Final.EmptyChain.w6hPkgE`. Kind: PROVED. -/
theorem packageSlotPk_w6hPkgE {ℓ : ℕ} [(Ecurve ℓ).IsElliptic] {W : WData ℓ}
    {hcomp : CompanionFactSeven W.toRCData}
    {hS2N : ∀ p : ℕ, p.Prime → p ∣ 2 * newformLevel (Ecurve ℓ) → p ∈ W.S}
    {hS : SerreThm3} {hcm : CMjInteger} {hℓ : 0 < ℓ} {hT : FrobeniusTrace (Ecurve ℓ)}
    {h28 : MilneADT_I_2_8} {hI : IwasawaGenerators}
    {S : Set (HeightOneSpectrum (𝓞 (quadField (sqrtQbar W.kfin))))}
    [ZInQ.Manuscript.RC.LambdaCoef.HasFullTwoTorsion (quadField (sqrtQbar W.kfin)) S
      ((Ecurve ℓ).baseChange (quadField (sqrtQbar W.kfin)))]
    (addr : W6hAddrDataE W hcomp hS2N hS hcm hℓ hT h28 hI S)
    (h : ∀ (Co Ce : ℤ) (F : Family) (hF : W.FinalFamilyAt Co Ce F), SlotPk (addr Co Ce F hF 0)) :
    PackageSlotPk (w6hPkgE hcomp hS2N hS hcm hℓ hT h28 hI S addr) :=
  h

/-- **The condition at the produced package of the theorem**: the package of the address data
built from the produced cores `CCLIQ.coreMS77 iwasawa K` (the binders of
`Ms7E6.w6hAddrData_ofCore6R` at that core). Kind: PROVED. -/
theorem packageSlotPk_ofCoreMS77 {D₀ : ∀ ℓ : ℕ, ℤ → WData ℓ} {kSel : ℕ → ℤ → ℤ}
    {serre : SerreThm3} {cmj : CMjInteger} {milne : MilneADT_I_2_8}
    {bcdt : ZInQ.Manuscript.PoleS12.BCDTThmA} {hM : PrintsAnalytic.ModularNewform}
    {hGD : ZInQ.Contrib.RC53Assist.CalibrationShape.MilneGlobalDimensionTwo}
    {h51 : ZInQ.Contrib.CloudB3RC53.RankCounts.MilneADT_I_5_1_totallyComplex}
    {h23 : ZInQ.Manuscript.RC.Limits.MilneADT_I_2_3_trivial}
    {hlcd : ZInQ.Contrib.RC53Assist.ResidualBounds.MilneLocalDimensionTwo}
    {hloc : ZInQ.Contrib.RC53Assist.InnerLimitArith.MilneLocalFiniteness}
    {hglob : ZInQ.Contrib.RC53Assist.InnerLimitArith.MilneGlobalFiniteness}
    (iwasawa : IwasawaGenerators)
    (K : Ms7Mx.CCLIQ.CoreInputsMS77G D₀ kSel serre cmj milne bcdt hM hGD h51 h23 hlcd hloc hglob)
    {D : ∀ ℓ : ℕ, ℤ → WData ℓ} {ℓ : ℕ} {h δ : ℤ}
    (hDp : (D ℓ h).uPrim = (coordBase6 (Ms7Mx.CCLIQ.coreMS77 iwasawa K) ℓ h).uPrim)
    (hDt : (D ℓ h).uTilde = (coordBase6 (Ms7Mx.CCLIQ.coreMS77 iwasawa K) ℓ h).uTilde)
    (hadm : Adm ℓ) (hcf : CompanionFact (EmptyChain.idxDataK D₀ kSel ℓ h).toRCData)
    (hP : ∀ (Co Ce : ℤ) (F : Family)
      (_ : ((canonDataK D kSel ℓ h).withChoices h δ).toRCData.FinalFamilyAt Co Ce F)
      (hFa : F.Admissible (EmptyChain.idxDataK D₀ kSel ℓ h).toRCData.S
        (EmptyChain.idxDataK D₀ kSel ℓ h).toRCData.kfin)
      (hc : CharOver serre cmj hadm.1 (EmptyChain.idxDataK D₀ kSel ℓ h).toRCData.kfin F)
      (x : Addr F.b), CorePrimRegularAt (Ms7Mx.CCLIQ.coreMS77 iwasawa K) ℓ h hadm hcf F hFa hc x)
    (hε : ∀ (Co Ce : ℤ) (F : Family)
      (_ : ((canonDataK D kSel ℓ h).withChoices h δ).toRCData.FinalFamilyAt Co Ce F)
      (hFa : F.Admissible (EmptyChain.idxDataK D₀ kSel ℓ h).toRCData.S
        (EmptyChain.idxDataK D₀ kSel ℓ h).toRCData.kfin)
      (hc : CharOver serre cmj hadm.1 (EmptyChain.idxDataK D₀ kSel ℓ h).toRCData.kfin F)
      (x : Addr F.b), (unusedAt F x).Nonempty →
        CoreUnitAt (Ms7Mx.CCLIQ.coreMS77 iwasawa K) ℓ h hadm hcf F hFa hc x)
    (hodd : ¬ ((canonDataK D kSel ℓ h).withChoices h δ).OddEmptyUnit)
    (hS2N : ∀ p : ℕ, p.Prime → p ∣ 2 * newformLevel (Ecurve ℓ) →
      p ∈ ((canonDataK D kSel ℓ h).withChoices h δ).toRCData.S)
    (companion : CompanionLeaf ((canonDataK D kSel ℓ h).withChoices h δ))
    (hES : EichlerShimuraReduction) :
    letI := pkg2_elliptic hadm.1
    letI := pkg2_full (postSupport3 D kSel ℓ h δ) (postSupport3_six hadm.1)
    PackageSlotPk (w6hPkgE (companionFactSeven_of_companionLeaf companion hodd) hS2N serre cmj
      hadm.1 (frobTrace3 hES ℓ) milne iwasawa (postSupport3 D kSel ℓ h δ)
      (w6hAddrData_ofCore6R (Ms7Mx.CCLIQ.coreMS77 iwasawa K) hDp hDt hadm hcf hP hε hodd hS2N
        companion hES)) :=
  fun Co Ce F hF =>
    slotPk_w6hAddrData_ofCore6R _ (coreFamilyPk_coreMS77 iwasawa K) hDp hDt hadm hcf hP hε hodd
      hS2N companion hES Co Ce F hF 0

end AddrLemma

end Produced

end ZInQ.Contrib.OneProof.Ms7Mx.MQ
