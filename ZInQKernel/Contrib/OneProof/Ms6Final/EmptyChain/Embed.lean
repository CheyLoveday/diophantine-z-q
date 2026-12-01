import ZInQKernel.Contrib.OneProof.Ms6Final.EmptyChain.Post

/-!
# The original post leaves give the post leaves over the slot

Manuscript `diophantine_zq.tex`, tex 4142–4194 (4150: when `U_x = ∅` there is no chain),
tex 4385–4451.

An address package (with its staged presentation and two pad places) carries an inner-limit
datum `A.Q.toSTUS.toLimitSTE`; at an address with no unused prime this datum has no step, so it is
a no-chain slot, and the pads are forgotten. So every address package gives a slot
(`AddrSlot.ofPackage`), every package a package with the slot, every `W6hAddrData` a
`W6hAddrDataE`, and every field of `Ms4Final.PostLeavesMS4` the corresponding field of
`PostLeavesMS6`. The restated leaves are therefore implied by the original ones (they ask no more
than `PostLeavesMS4` wherever a `PostLeavesMS4` exists), while asking no staged presentation at an
address with no unused prime.

* `AddrSlot.ofPackage`, `pkgToE`, `W6hAddrData.toE` (definitions);
  `AddrSlot.ofPackage_uPrim`, `AddrSlot.ofPackage_toLimitSTE` (PROVED);
* `startStageL_ofPackage` (PROVED, `rfl`): the start stage of the package's inner-limit datum is
  `MsProp96.actualStartStage`;
* **`switchLeavesE_of_switchLeaves`**, **`baseZeroLeafE_of_GS`**, **`clearingLeafS6_of_S4`**
  (PROVED), `baseZeroSlotModel_ofGS`, `ms6StageFixed_ofS4`, `ms6AddressInputs_ofMS4`
  (definitions): the adapters of the fields; **`w6hPkgE_toE`** (PROVED, `rfl`);
* **`PostLeavesMS4.toMS6`** (definition): a `PostLeavesMS4` at `addr` gives a `PostLeavesMS6` at
  `W6hAddrData.toE addr`.

Kinds: definitions and PROVED.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms6Final.EmptyChain

open NumberField IsDedekindDomain
open ZInQ ZInQ.Manuscript ZInQ.Manuscript.RC ZInQ.Manuscript.RC.TateWiring ZInQ.Manuscript.RC.Wiring
open ZInQ.Manuscript.SelmerTwoPower ZInQ.Contrib.CloudB3RC53
open ZInQ.Manuscript.RC.PrintsArith (SerreThm3 CMjInteger)
open ZInQ.Contrib.CloudB3RC53.CST (newformLevel)
open ZInQ.Contrib.OneProof.CommonCoordinateLeaf
open ZInQ.Contrib.OneProof.GenuineSelmer
open ZInQ.Contrib.OneProof.GenuineSelmerW
open ZInQ.Contrib.OneProof.MsFinalGlue
open ZInQ.Manuscript.RC.Limits (MilneADT_I_2_8)
open ZInQ.Manuscript.RC.Local (IwasawaGenerators)
open ZInQ.Manuscript.RC.Wiring.KernelFields
open ZInQ.Manuscript.RC.CompanionUnit (Selection finalSupport)
open ZInQ.Manuscript.RC.Even (CentralNormalization)
open ZInQ.Manuscript.RC.PrintsAnalytic (ModularNewform)
open ZInQ.Contrib.RC53Assist.DiskOrders (MordellWeilNumberFieldPrint)
open ZInQ.Contrib.OneProof.Ms2Retained (RIPrints)
open ZInQ.Manuscript.RC.Ms2Constituents (ModularGaloisLeaves)
open ZInQ.Manuscript.RC.CalibrationLeaf
open ZInQ.Contrib.OneProof.Ms2Calibration (cEE)
open ZInQ.Contrib.OneProof.Ms2Final
open ZInQ.Contrib.OneProof.Ms3Interface
open ZInQ.Contrib.OneProof.Ms3Switches
open ZInQ.Contrib.OneProof.Ms2Switches
open ZInQ.Contrib.OneProof.MsHeegnerStages (BaseZeroLeafGS BaseZeroModelGS)
open ZInQ.Contrib.OneProof.Ms4Final
open ZInQ.Contrib.OneProof.Ms5Final.EmptyChain
open ZInQ.Manuscript.RC.Uniform (Lambda)

open scoped Classical in
/-- **The slot of an address package**: the package itself where the address has an unused
prime; its inner-limit datum (no step) where it has none, the pads forgotten. Definition. -/
def AddrSlot.ofPackage {ℓ : ℕ} [(Ecurve ℓ).IsElliptic] {C : TateCoef (Ecurve ℓ)} {D : RCData ℓ}
    {F : Family} {x : Addr F.b} {Ψ : GenuineFamilyMovingCharacter C.K ℓ F.Q} {U : Ultrafilter ℕ}
    {hU : (U : Filter ℕ) ≤ Filter.cofinite} {h28 : MilneADT_I_2_8} {hI : IwasawaGenerators}
    (A : AddressPackage C D F x Ψ U hU h28 hI) : AddrSlot C D F x Ψ U hU h28 hI :=
  if hne : (unusedAt F x).Nonempty then .chain A hne
  else .noChain ⟨Finset.not_nonempty_iff_eq_empty.mp hne, A.Q.toSTUS.toLimitSTE⟩

section Slot

variable {ℓ : ℕ} [(Ecurve ℓ).IsElliptic] {C : TateCoef (Ecurve ℓ)} {D : RCData ℓ} {F : Family}
  {x : Addr F.b} {Ψ : GenuineFamilyMovingCharacter C.K ℓ F.Q} {U : Ultrafilter ℕ}
  {hU : (U : Filter ℕ) ≤ Filter.cofinite} {h28 : MilneADT_I_2_8} {hI : IwasawaGenerators}

/-- The inner-limit datum of the slot of a package is the package's. PROVED. -/
theorem AddrSlot.ofPackage_toLimitSTE (A : AddressPackage C D F x Ψ U hU h28 hI) :
    (AddrSlot.ofPackage A).toLimitSTE = A.Q.toSTUS.toLimitSTE := by
  unfold AddrSlot.ofPackage
  split <;> rfl

/-- The primitive coordinate of the slot of a package is the package's. PROVED. -/
theorem AddrSlot.ofPackage_uPrim (A : AddressPackage C D F x Ψ U hU h28 hI) :
    (AddrSlot.ofPackage A).uPrim = A.uPrimG := by
  unfold AddrSlot.ofPackage
  split <;> rfl

/-- **The start stage of the package's inner-limit datum is the actual start stage.** PROVED
(`rfl`). -/
theorem startStageL_ofPackage (A : AddressPackage C D F x Ψ U hU h28 hI) (P : Ideal Lambda)
    [P.IsPrime] (hP : P.height = 1) (hne : A.uPrimG ≠ 0) :
    startStageL A.Q.toSTUS.toLimitSTE P hP hne = MsProp96.actualStartStage A P hP hne :=
  rfl

/-- **The switching inputs of a package give the switching leaf of its slot.** PROVED. -/
theorem slotSwitchLeaves_ofPackage (A : AddressPackage C D F x Ψ U hU h28 hI)
    (h : SwitchLeavesAt A false) : SlotSwitchLeaves (AddrSlot.ofPackage A) := by
  unfold AddrSlot.ofPackage
  split
  · exact h
  · intro P _ hP h2 hne h1
    rcases h P hP h2 hne h1 with Lv | ⟨S, Lv⟩
    · exact Or.inl ⟨nqChainMapTie (fun _ _ => trivial) Lv.chain⟩
    · exact Or.inr ⟨qChainMapTie (fun _ _ => trivial) (Lv.chain h2)⟩

end Slot

section Pkg

variable {ℓ : ℕ} [(Ecurve ℓ).IsElliptic] {W : WData ℓ}

/-- **The package with the slot of a package** (the pads forgotten). Definition. -/
def pkgToE (pkg : GenuineSelmerPackage W) : GenuineSelmerPackageE W where
  milne := pkg.milne
  iwasawa := pkg.iwasawa
  C := pkg.C
  fam := fun Co Ce F hF =>
    { U := (pkg.fam Co Ce F hF).U
      hU := (pkg.fam Co Ce F hF).hU
      Ψ := (pkg.fam Co Ce F hF).Ψ
      hex := (pkg.fam Co Ce F hF).hex
      addr := fun x => AddrSlot.ofPackage (pkg.at_ hF x) }

/-- **The switching leaf of a package gives the switching leaf over its slot package.** PROVED. -/
theorem switchLeavesE_of_switchLeaves {pkg : GenuineSelmerPackage W}
    (h : SwitchLeaves pkg false) : SwitchLeavesE (pkgToE pkg) :=
  fun _ _ _ hF x => slotSwitchLeaves_ofPackage _ (switchLeavesAt_of_switchLeaves h hF x)

/-- **The base-zero model of a pinned package gives the slot model of its slot package.**
Definition. -/
def baseZeroSlotModel_ofGS {pkg : GenuineSelmerPackageK W} {Co Ce : ℤ} {F : Family}
    {hF : W.toRCData.FinalFamilyAt Co Ce F} (M : BaseZeroModelGS pkg hF) :
    BaseZeroSlotModel (pkgToE pkg.toGenuineSelmerPackage).C
      (((pkgToE pkg.toGenuineSelmerPackage).fam Co Ce F hF).addr 0).toLimitSTE :=
  (AddrSlot.ofPackage_toLimitSTE (pkg.toGenuineSelmerPackage.at_ hF 0)).symm ▸
    ({ P := M.P
       heegner := M.heegner
       S := M.S
       hFull := M.hFull
       hdiv := M.hdiv
       central := M.central
       iota := M.iota
       hcyc := M.hcyc
       hiota := M.hiota
       stages := M.stages
       hkappa := M.hkappa } :
      BaseZeroSlotModel pkg.C (pkg.toGenuineSelmerPackage.at_ hF 0).Q.toSTUS.toLimitSTE)

/-- **The base-zero leaf of a pinned package gives the base-zero leaf over its slot package.**
PROVED. -/
theorem baseZeroLeafE_of_GS {pkg : GenuineSelmerPackageK W} (h : BaseZeroLeafGS pkg) :
    BaseZeroLeafE (pkgToE pkg.toGenuineSelmerPackage) :=
  fun hSel hk Co Ce F hF => (h hSel hk Co Ce F hF).map baseZeroSlotModel_ofGS

/-- **The pinned clearing data of a package give the clearing data over its slot package**
(every field copied; the oddness proofs differ only as proofs). Definition. -/
def ms6StageFixed_ofS4 {pkg : GenuineSelmerPackageK W} {Co Ce : ℤ} {F : Family}
    {hF : W.toRCData.FinalFamilyAt Co Ce F} {dK hK cE tK : ℕ}
    (X : Ms4StageFixed pkg hF dK hK cE tK) :
    Ms6StageFixed (pkgToE pkg.toGenuineSelmerPackage) hF dK hK cE tK where
  S := X.S
  hdisj := X.hdisj
  x := X.x
  S₆ := X.S₆
  h6s := X.h6s
  src := X.src
  hX := X.hX
  core₀ := X.core₀
  eι := X.eι
  hblk := X.hblk
  hC₀ := X.hC₀
  Sk := X.Sk
  h6 := X.h6
  T0 := X.T0
  T1 := X.T1
  T2 := X.T2
  Z := X.Z
  hC0 := X.hC0
  hC1 := X.hC1
  hC2 := X.hC2
  hco := X.hco

/-- **The pinned clearing leaf of a package gives the clearing leaf over its slot package.**
PROVED. -/
theorem clearingLeafS6_of_S4 {pkg : GenuineSelmerPackageK W} {cE : ℕ}
    (h : ClearingLeafS4 pkg cE) : ClearingLeafS6 (pkgToE pkg.toGenuineSelmerPackage) cE := by
  obtain ⟨dK, hK, tK, H⟩ := h
  exact ⟨dK, hK, tK, fun Co Ce F hF => (H Co Ce F hF).map ms6StageFixed_ofS4⟩

end Pkg

section W6h

variable {ℓ : ℕ} [(Ecurve ℓ).IsElliptic] {W : WData ℓ}
  {hcomp : CompanionFactSeven W.toRCData}
  {hS2N : ∀ p : ℕ, p.Prime → p ∣ 2 * newformLevel (Ecurve ℓ) → p ∈ W.toRCData.S}
  {hS : SerreThm3} {hcm : CMjInteger} {hℓ : 0 < ℓ} {hT : FrobeniusTrace (Ecurve ℓ)}
  {h28 : MilneADT_I_2_8} {hI : IwasawaGenerators}
  {S : Set (HeightOneSpectrum (𝓞 ↥(quadField (sqrtQbar W.toRCData.kfin))))}
  [ZInQ.Manuscript.RC.LambdaCoef.HasFullTwoTorsion ↥(quadField (sqrtQbar W.toRCData.kfin)) S
    ((Ecurve ℓ).baseChange ↥(quadField (sqrtQbar W.toRCData.kfin)))]

/-- **The address data over the slot of address data** (the pads forgotten). Definition. -/
def W6hAddrData.toE (addr : W6hAddrData W hcomp hS2N hS hcm hℓ hT h28 hI S) :
    W6hAddrDataE W hcomp hS2N hS hcm hℓ hT h28 hI S :=
  fun Co Ce F hF x => AddrSlot.ofPackage (addr Co Ce F hF x)

/-- **The package over the slot of `addr.toE` is the slot package of `w6hPkg addr`.** PROVED
(`rfl`). -/
theorem w6hPkgE_toE (addr : W6hAddrData W hcomp hS2N hS hcm hℓ hT h28 hI S) :
    w6hPkgE hcomp hS2N hS hcm hℓ hT h28 hI S (W6hAddrData.toE addr) =
      pkgToE (w6hPkg hcomp hS2N hS hcm hℓ hT h28 hI S addr).toGenuineSelmerPackage :=
  rfl

end W6h

section CalAdapter

variable {ℓ : ℕ} [(Ecurve ℓ).IsElliptic] {W : WData ℓ}

/-- **The per-address calibration inputs of a pinned package give those over its slot package**
(every field copied; `hPc` through `AddrSlot.ofPackage_uPrim`). Definition. -/
def ms6AddressInputs_ofMS4 {pkg : GenuineSelmerPackageK W} {B : CalibrationBookProps}
    {hc : CompanionFacts W.toRCData} {vL : ℤ} {cE : ℕ}
    {hN : ∀ q : ℕ, q.Prime → q ∣ 3 * ℓ → q ∣ 2 * CST.newformLevel (Ecurve ℓ)}
    {hT : ZInQ.Contrib.OneProof.MsCalibration.PackageMovingTraceBound pkg cE}
    {hPr : ZInQ.Contrib.OneProof.MsCalibration.PackagePresentations pkg} {hℓ : 0 < ℓ}
    {Pr : Prints} {hK1 : ZInQ.Manuscript.RC.KummerCorankOneGlue}
    {hMW : MordellWeilNumberFieldPrint} {Co Ce : ℤ} {F : Family}
    {hF : W.toRCData.FinalFamilyAt Co Ce F} {x : Addr F.b} {h1 : AnalyticRank (Etw ℓ (F.h x)) 1}
    {h0 : AnalyticRank (Etw ℓ (F.h x * W.toRCData.kfin)) 0}
    (M : Ms4AddressInputs pkg B hc vL cE hN hT hPr hℓ Pr hK1 hMW hF x h1 h0) :
    Ms6AddressInputs (pkgToE pkg.toGenuineSelmerPackage) B hc vL cE hN hT hPr hℓ Pr hK1 hMW hF x
      h1 h0 where
  shaA := M.shaA
  tA := M.tA
  htA := M.htA
  shaA_ne := M.shaA_ne
  aPull := M.aPull
  bPull := M.bPull
  hab := M.hab
  gam := M.gam
  kap := M.kap
  hgam := M.hgam
  hkap := M.hkap
  hmilne := M.hmilne
  nK := M.nK
  DK := M.DK
  zK := M.zK
  wK := M.wK
  uK := M.uK
  hKc := M.hKc
  hadj := M.hadj
  DW := M.DW
  pt := M.pt
  I := M.I
  hTw := M.hTw
  hD := M.hD
  hSel := M.hSel
  hMWr := M.hMWr
  tie := M.tie
  pl := M.pl
  hU := M.hU
  hU' := M.hU'
  hA := M.hA
  hgood := M.hgood
  hgood' := M.hgood'
  hσ := M.hσ
  hσ' := M.hσ'
  hgooda := M.hgooda
  hval := M.hval
  hId := M.hId
  hpres := M.hpres
  hPc := fun u hu => M.hPc u (by
    change IsTExpansion (AddrSlot.ofPackage (pkg.toGenuineSelmerPackage.at_ hF x)).uPrim u at hu
    rwa [AddrSlot.ofPackage_uPrim] at hu)

end CalAdapter

section Post

open ZInQ.Contrib.OneProof.Ms3Calibration (TwistTorsionUniform)

variable {D : ∀ ℓ : ℕ, ℤ → WData ℓ} {kSel : ℕ → ℤ → ℤ} {ℓ : ℕ} {h δ : ℤ}

/-- **A `PostLeavesMS4` gives a `PostLeavesMS6`** at the address data over the slot of its address
data (`W6hAddrData.toE`): every field through the adapters above (`rep` through the PROVED adapter
`BaseZeroInputs4.toO.toModel`). So `PostLeavesMS6` asks no more than `PostLeavesMS4`. Definition. -/
def PostLeavesMS4.toMS6 {mgl : ModularGaloisLeaves} {hℓ : 0 < ℓ}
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
    {riPrints : RIPrints} {hES : EichlerShimuraReduction}
    {hK1 : ZInQ.Manuscript.RC.KummerCorankOneGlue} {B : CalibrationBookProps}
    {addr : letI := pkg2_elliptic hℓ
      letI := pkg2_full (postSupport3 D kSel ℓ h δ) (postSupport3_six hℓ)
      W6hAddrData ((canonDataK D kSel ℓ h).withChoices h δ)
        (companionFactSeven_of_companionLeaf companion hodd) hS2N serre cmj hℓ (frobTrace3 hES ℓ)
        milne iwasawa (postSupport3 D kSel ℓ h δ)}
    (p : PostLeavesMS4 mgl hℓ hodd hS2N companion J hJB A hkA hS hM hadm Pr serre cmj milne
      iwasawa hMW riPrints hES hK1 B addr) :
    letI := pkg2_elliptic hℓ
    letI := pkg2_full (postSupport3 D kSel ℓ h δ) (postSupport3_six hℓ)
    PostLeavesMS6 mgl hℓ hodd hS2N companion J hJB A hkA hS hM hadm Pr serre cmj milne
      iwasawa hMW riPrints hES hK1 B (W6hAddrData.toE addr) :=
  letI := pkg2_elliptic hℓ
  letI := pkg2_full (postSupport3 D kSel ℓ h δ) (postSupport3_six hℓ)
  { clr := clearingLeafS6_of_S4 p.clr4
    rep := baseZeroLeafE_of_GS (W6hBaseZeroInputsO.toLeaf ⟨w6h_inputsOverCompanion,
      fun hs h0 Co Ce F hF => (p.rep hs h0 Co Ce F hF).map (·.toO)⟩)
    sw := switchLeavesE_of_switchLeaves p.sw
    vL := p.vL
    hvL := p.hvL
    c := p.c
    hc := p.hc
    cal := fun Co Ce F hF x h1 h0 => (p.cal Co Ce F hF x h1 h0).map ms6AddressInputs_ofMS4 }

end Post

end ZInQ.Contrib.OneProof.Ms6Final.EmptyChain
