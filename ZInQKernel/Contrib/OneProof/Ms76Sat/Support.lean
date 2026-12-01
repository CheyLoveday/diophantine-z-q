import ZInQKernel.Contrib.OneProof.Ms75Final.Theorem

/-!
# Satisfiability, editions MS7.5/7.6: the stage support and the full torsion of the chain slots

The narrowed base-zero leaf (`Ms75Final.BaseZeroInputs4LMx`, at a chain slot `A` of the address
`0`) asks, jointly, a support `S′ ⊆ P_K ∪ (places of the chain)` with full `2`-power torsion
(`hS′`, `hFull′`) and the supplier condition `hPk0 : PkInStageSupport A.P A.Gs` (the places above
`2N` lie in the support of every retained stage; tex 2729–2731, 4005–4018).

* **`exists_fullTorsion_Pk`** (PROVED): for every staged presentation, `S′ := P_K` (the places
  above `2N`) has full `2`-power torsion (the tree's `Ms2Final.pkg2_full`, from good reduction
  outside the places above `6ℓ`), uniformly in `ℓ`; so `S′`, `hS′`, `hFull′` are inhabited at every
  chain slot of every package.
* `CoreSlotPk`, `SlotPk` (definitions): `PkInStageSupport` at the chain case of a core slot / an
  address slot (`True` at the no-chain case);
* `coreSlotPk_retarget`, `slotPk_toSlot` (PROVED): retargeting and passing to the slot keep it;
* **`coreSlotPk_ofGaps`** (PROVED): every core slot produced by
  `Ms6Final.EmptyChain.coreFamily6_ofGaps` satisfies it (its chain cores are `addrCoreOf` over
  `Ms4Address.stagedPresentationOf`, whose stage supports are the pinned supports
  `placesTwoN ∪ placesOf h ∪ Sr s`, tex 2729–2741);
* **`slotPk_w6hAddrData_ofCore6R`** (PROVED): at every core family satisfying it, every slot of
  the address data `Ms7E6.w6hAddrData_ofCore6R` satisfies `PkInStageSupport` at its chain case;
* **`corePk_coreMS75`** (PROVED): the core family `Ms75Final.coreMS75 iwasawa K` satisfies it, for
  every `K`.

So `hPk0` holds at every chain slot the final theorems consume.

Kinds: definitions and PROVED.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms76Sat

open IsDedekindDomain NumberField
open ZInQ.Manuscript.RC ZInQ.Manuscript.RC.Wiring
open ZInQ.Contrib.OneProof.Ms6Final.EmptyChain ZInQ.Contrib.OneProof.Ms5Final.EmptyChain

section Full

variable {ℓ : ℕ} [(ZInQ.Contrib.CloudB3RC53.Ecurve ℓ).IsElliptic]
  {C : TateCoef (ZInQ.Contrib.CloudB3RC53.Ecurve ℓ)} {D : RCData ℓ} {Fam : Family}
  {x : Addr Fam.b} {Ψ : FamilyMovingCharacter C.K ℓ Fam.Q}

/-- **The support `P_K` of the places above `2N` has full `2`-power torsion** (tex 2729–2731,
4005–4018): at every staged presentation, `S′ := P_K ⊆ P_K ∪ (places of the chain)`, from good
reduction of `E_ℓ` outside the places above `6ℓ` (`Ms2Final.pkg2_full`) and the level support
(`hN`: the primes of `3ℓ` divide `2N`). Kind: PROVED. -/
theorem exists_fullTorsion_Pk (P : StagedPresentation C D Fam x Ψ) (hℓ : 0 < ℓ)
    (hN : ∀ q : ℕ, q.Prime → q ∣ 3 * ℓ →
      q ∣ 2 * ZInQ.Contrib.CloudB3RC53.CST.newformLevel (ZInQ.Contrib.CloudB3RC53.Ecurve ℓ)) :
    ∃ S' : Set (HeightOneSpectrum (𝓞 C.K)), S' ⊆ P.Pk ∪ Set.range P.pl ∧
      ∀ n : ℕ, CoefModules.FullTorsion C.K S' (BaseZeroLeaf.curveOver ℓ C.K) (2 ^ n) := by
  refine ⟨P.Pk, Set.subset_union_left, fun n => ?_⟩
  rw [P.hPk]
  exact (ZInQ.Contrib.OneProof.Ms2Final.pkg2_full (placesTwoN C.K ℓ)
    (ZInQ.Contrib.OneProof.Ms4Address.mem_placesTwoN_of_sixEll hℓ hN)).full n

end Full

section Slot

variable {ℓ : ℕ} [(ZInQ.Contrib.CloudB3RC53.Ecurve ℓ).IsElliptic]
  {C : TateCoef (ZInQ.Contrib.CloudB3RC53.Ecurve ℓ)} {D : RCData ℓ} {F : Family}
  {x : Addr F.b} {Ψ : GenuineFamilyMovingCharacter C.K ℓ F.Q} {U : Ultrafilter ℕ}
  {hU : (U : Filter ℕ) ≤ Filter.cofinite} {h28 : Limits.MilneADT_I_2_8}
  {hI : Local.IwasawaGenerators}

/-- `PkInStageSupport` at the chain case of a core slot. Kind: definition. -/
def CoreSlotPk : CoreSlot C D F x Ψ U hU h28 hI → Prop
  | .chain A _ => ∀ s ∈ A.Gs, A.P.Pk ⊆ A.P.S₀ s
  | .noChain _ => True

/-- `PkInStageSupport` at the chain case of an address slot. Kind: definition. -/
def SlotPk : AddrSlot C D F x Ψ U hU h28 hI → Prop
  | .chain A _ => ZInQ.Contrib.OneProof.Ms7Mx.E4.PkInStageSupport A.P A.Gs
  | .noChain _ => True

/-- Retargeting a core slot keeps `PkInStageSupport` (the stage supports, `P_K` and the retained
stages are copied). Kind: PROVED. -/
theorem coreSlotPk_retarget (D' : RCData ℓ) :
    ∀ cs : CoreSlot C D F x Ψ U hU h28 hI, CoreSlotPk cs → CoreSlotPk (cs.retarget D')
  | .chain _ _, h => h
  | .noChain _, h => h

/-- Passing to the slot keeps `PkInStageSupport`. Kind: PROVED. -/
theorem slotPk_toSlot : ∀ (cs : CoreSlot C D F x Ψ U hU h28 hI)
    (hp : IsTExpansion cs.uP (D.uPrim F x)) (ht : IsTExpansion cs.uT (D.uTilde F x)),
    CoreSlotPk cs → SlotPk (cs.toSlot hp ht)
  | .chain _ _, _, _, h => h
  | .noChain _, _, _, h => h

end Slot

section Core

open ZInQ ZInQ.Manuscript ZInQ.Contrib.CloudB3RC53
open ZInQ.Manuscript.RC.TateWiring ZInQ.Contrib.CloudB3E1RingClass
open ZInQ.Contrib.OneProof.GenuineSelmer ZInQ.Contrib.OneProof.GenuineSelmerW
open ZInQ.Contrib.OneProof.CommonCoordinateLeaf
open ZInQ.Contrib.OneProof.Ms2Final ZInQ.Contrib.OneProof.Ms4Final
open ZInQ.Contrib.OneProof.MsFinalGlue ZInQ.Contrib.OneProof.MsRetarget
open ZInQ.Contrib.OneProof.Ms3Interface ZInQ.Contrib.OneProof.Ms4Repair

variable {D₀ : ∀ ℓ : ℕ, ℤ → WData ℓ} {kSel : ℕ → ℤ → ℤ}
  {serre : ZInQ.Manuscript.RC.PrintsArith.SerreThm3}
  {cmj : ZInQ.Manuscript.RC.PrintsArith.CMjInteger} {milne : Limits.MilneADT_I_2_8}
  {iwasawa : Local.IwasawaGenerators}

/-- `PkInStageSupport` at every chain core of a core family. Kind: definition. -/
def CorePk (core : CoreFamily6 D₀ kSel serre cmj milne iwasawa) : Prop :=
  ∀ (ℓ : ℕ) (h : ℤ) (hadm : Adm ℓ) (hcf : CompanionFact (idxDataK D₀ kSel ℓ h).toRCData)
    (F : Family)
    (hFa : F.Admissible (idxDataK D₀ kSel ℓ h).toRCData.S (idxDataK D₀ kSel ℓ h).toRCData.kfin)
    (hc : CharOver serre cmj hadm.1 (idxDataK D₀ kSel ℓ h).toRCData.kfin F) (x : Addr F.b),
    letI := pkg2_elliptic hadm.1
    letI := pkg2_full (postSupport3 D₀ kSel ℓ h 0) (postSupport3_six hadm.1)
    CoreSlotPk (core ℓ h hadm hcf F hFa hc x)

/-- **The core family of edition MS7.5 satisfies `PkInStageSupport` at its chain cores**: they
are `Ms4Repair.addrCoreOf` over `Ms4Address.stagedPresentationOf`, whose stage supports contain
the places above `2N` (`Ms7Mx.E4.pkInStageSupport_stagedPresentationOf`). Kind: PROVED. -/
theorem corePk_coreMS75 {bcdt : ZInQ.Manuscript.PoleS12.BCDTThmA}
    {hM : ZInQ.Manuscript.RC.PrintsAnalytic.ModularNewform}
    {hGD : ZInQ.Contrib.RC53Assist.CalibrationShape.MilneGlobalDimensionTwo}
    {h51 : ZInQ.Contrib.CloudB3RC53.RankCounts.MilneADT_I_5_1_totallyComplex}
    {h23 : Limits.MilneADT_I_2_3_trivial}
    {hlcd : ZInQ.Contrib.RC53Assist.ResidualBounds.MilneLocalDimensionTwo}
    {hloc : ZInQ.Contrib.RC53Assist.InnerLimitArith.MilneLocalFiniteness}
    {hglob : ZInQ.Contrib.RC53Assist.InnerLimitArith.MilneGlobalFiniteness}
    (iwasawa : Local.IwasawaGenerators)
    (K : ZInQ.Contrib.OneProof.Ms75Final.CoreInputsMS75 D₀ kSel serre cmj milne bcdt hM hGD h51
      h23 hlcd hloc hglob) :
    CorePk (ZInQ.Contrib.OneProof.Ms75Final.coreMS75 iwasawa K) := by
  intro ℓ h hadm hcf F hFa hc x
  simp only [ZInQ.Contrib.OneProof.Ms75Final.coreMS75,
    ZInQ.Contrib.OneProof.Ms71Final.Conj.coreFamily6_ofGapsMS71,
    ZInQ.Contrib.OneProof.Ms7Final.Conj.coreFamily6_ofGapsMS7,
    ZInQ.Contrib.OneProof.Ms7E10.coreFamily6_ofE10, coreFamily6_ofGaps]
  split
  · have := pkg2_elliptic hadm.1
    exact fun s hs => ZInQ.Contrib.OneProof.Ms7Mx.E4.pkInStageSupport_stagedPresentationOf _ _ s hs
  · trivial

/-- **Every slot of the address data from a core family satisfying `CorePk` satisfies
`PkInStageSupport` at its chain case**: the slot is the core slot, retargeted and passed to the
slot (`Ms7E6.w6hAddrData_ofCore6R`). Kind: PROVED. -/
theorem slotPk_w6hAddrData_ofCore6R (core : CoreFamily6 D₀ kSel serre cmj milne iwasawa)
    (hcore : CorePk core) {D : ∀ ℓ : ℕ, ℤ → WData ℓ} {ℓ : ℕ} {h δ : ℤ} (hDp) (hDt)
    (hadm : Adm ℓ) (hcf) (hP) (hε) (hodd) (hS2N) (companion) (hES) (Co Ce : ℤ) (F : Family)
    (hF) (x : Addr F.b) :
    letI := pkg2_elliptic hadm.1
    SlotPk (ZInQ.Contrib.OneProof.Ms7E6.w6hAddrData_ofCore6R core (D := D) (ℓ := ℓ) (h := h)
      (δ := δ) hDp hDt hadm hcf hP hε hodd hS2N companion hES Co Ce F hF x) := by
  have := pkg2_elliptic hadm.1
  unfold ZInQ.Contrib.OneProof.Ms7E6.w6hAddrData_ofCore6R
  exact slotPk_toSlot _ _ _ (coreSlotPk_retarget _ _ (hcore _ _ _ _ _ _ _ _))

/-- **Every slot of the address data of edition MS7.5 satisfies `PkInStageSupport` at its chain
case** (the composite of `slotPk_w6hAddrData_ofCore6R` and `corePk_coreMS75`). Kind: PROVED. -/
theorem slotPk_coreMS75 {bcdt : ZInQ.Manuscript.PoleS12.BCDTThmA}
    {hM : ZInQ.Manuscript.RC.PrintsAnalytic.ModularNewform}
    {hGD : ZInQ.Contrib.RC53Assist.CalibrationShape.MilneGlobalDimensionTwo}
    {h51 : ZInQ.Contrib.CloudB3RC53.RankCounts.MilneADT_I_5_1_totallyComplex}
    {h23 : Limits.MilneADT_I_2_3_trivial}
    {hlcd : ZInQ.Contrib.RC53Assist.ResidualBounds.MilneLocalDimensionTwo}
    {hloc : ZInQ.Contrib.RC53Assist.InnerLimitArith.MilneLocalFiniteness}
    {hglob : ZInQ.Contrib.RC53Assist.InnerLimitArith.MilneGlobalFiniteness}
    (iwasawa : Local.IwasawaGenerators)
    (K : ZInQ.Contrib.OneProof.Ms75Final.CoreInputsMS75 D₀ kSel serre cmj milne bcdt hM hGD h51
      h23 hlcd hloc hglob) {D : ∀ ℓ : ℕ, ℤ → WData ℓ} {ℓ : ℕ} {h δ : ℤ} (hDp) (hDt)
    (hadm : Adm ℓ) (hcf) (hP) (hε) (hodd) (hS2N) (companion) (hES) (Co Ce : ℤ) (F : Family)
    (hF) (x : Addr F.b) :
    letI := pkg2_elliptic hadm.1
    SlotPk (ZInQ.Contrib.OneProof.Ms7E6.w6hAddrData_ofCore6R
      (ZInQ.Contrib.OneProof.Ms75Final.coreMS75 iwasawa K) (D := D) (ℓ := ℓ) (h := h)
      (δ := δ) hDp hDt hadm hcf hP hε hodd hS2N companion hES Co Ce F hF x) :=
  slotPk_w6hAddrData_ofCore6R _ (corePk_coreMS75 iwasawa K) hDp hDt hadm hcf hP hε hodd hS2N
    companion hES Co Ce F hF x

end Core

end ZInQ.Contrib.OneProof.Ms76Sat
