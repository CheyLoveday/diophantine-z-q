import ZInQKernel.Contrib.OneProof.Ms7Mx.E9.Joint.All

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms7Mx.E9.Joint

open ZInQ ZInQ.Manuscript ZInQ.Manuscript.RC ZInQ.Manuscript.RC.Wiring ZInQ.Contrib.CloudB3RC53
open ZInQ.Manuscript.RC.PrintsArith (SerreThm3 CMjInteger)
open ZInQ.Contrib.CloudB3RC53.RankCounts
open ZInQ.Contrib.OneProof.GenuineSelmer ZInQ.Contrib.OneProof.GenuineSelmerW
open ZInQ.Contrib.OneProof.CommonCoordinateLeaf
open ZInQ.Contrib.OneProof.Ms2Final ZInQ.Contrib.OneProof.Ms4Address ZInQ.Contrib.OneProof.Ms4Final
open ZInQ.Contrib.OneProof.Ms4Repair ZInQ.Contrib.OneProof.MsFinalGlue
open ZInQ.Contrib.OneProof.MsRetarget ZInQ.Contrib.OneProof.Ms3Interface
open ZInQ.Manuscript.RC.Wiring.KernelFields
open ZInQ.Manuscript.RC.Limits (MilneADT_I_2_8 MilneADT_I_2_3_trivial)
open ZInQ.Manuscript.RC.Local (IwasawaGenerators)
open ZInQ.Contrib.RC53Assist.ResidualBounds (MilneLocalDimensionTwo)
open ZInQ.Contrib.RC53Assist.InnerLimitArith (MilneLocalFiniteness MilneGlobalFiniteness)
open ZInQ.Contrib.OneProof.CommonCoordinateLeaf.StartShape (MovingPrimesSplit)
open ZInQ.Contrib.OneProof.Ms6Final.EmptyChain (NoChainCore coreCoefK coreCharK idxDataK
  CoreFamily6)
open ZInQ.Contrib.OneProof.Ms71Final.Conj (coreFamily6_ofGapsMS71 producer_hS2N producer_hN)
open ZInQ.Contrib.OneProof.Ms7Final.Conj (h410OfGD)
open ZInQ.Contrib.OneProof.Ms7Mx.E9 (StartPin0 NoChainPrints noChainPresOf coreNCI noChainProducer
  hsplitProved)
open scoped PowerSeries.WithPiTopology

open ZInQ.Contrib.OneProof.Ms7E6 (CorePrimRegularAt CoreUnitAt)

variable {D₀ : ∀ ℓ : ℕ, ℤ → WData ℓ} {kSel : ℕ → ℤ → ℤ} {serre : SerreThm3} {cmj : CMjInteger}
  {milne : MilneADT_I_2_8} {iwasawa : IwasawaGenerators}
  (bcdt : ZInQ.Manuscript.PoleS12.BCDTThmA)
  (hM : ZInQ.Manuscript.RC.PrintsAnalytic.ModularNewform)
  (hGD : ZInQ.Contrib.RC53Assist.CalibrationShape.MilneGlobalDimensionTwo)
  (h51 : MilneADT_I_5_1_totallyComplex)
  (h23 : MilneADT_I_2_3_trivial) (hlcd : MilneLocalDimensionTwo)
  (hloc : MilneLocalFiniteness) (hglob : MilneGlobalFiniteness)
  (ccl : ∀ (ℓ : ℕ) (h : ℤ) (hadm : Adm ℓ), CCLData (coreCoefK D₀ kSel ℓ h hadm.1))
  (σB : ∀ (ℓ : ℕ) (h : ℤ) (hadm : Adm ℓ)
    (hcf : CompanionFact (idxDataK D₀ kSel ℓ h).toRCData) (F : Family)
    (hFa : F.Admissible (idxDataK D₀ kSel ℓ h).toRCData.S (idxDataK D₀ kSel ℓ h).toRCData.kfin)
    (hc : CharOver serre cmj hadm.1 (idxDataK D₀ kSel ℓ h).toRCData.kfin F) (x : Addr F.b)
    (hU : (unusedAt F x).Nonempty),
    letI := pkg2_elliptic hadm.1
    (Fin ((ZInQ.Contrib.OneProof.Ms6Final.EmptyChain.coreMDK (h410OfGD hGD) h51 milne h23 hlcd
        hloc hglob hcf (producer_hS2N bcdt D₀ kSel ℓ h hadm) (producer_hN hM ℓ hadm) hFa
        hc hU (ZInQ.Contrib.OneProof.Ms7E11.hconj_proved D₀ kSel serre cmj ℓ h hadm F hc)).r 0)
        ⊕ Unit) ⊕
      Fin ((ZInQ.Contrib.OneProof.Ms6Final.EmptyChain.coreMDK (h410OfGD hGD) h51 milne h23 hlcd
        hloc hglob hcf (producer_hS2N bcdt D₀ kSel ℓ h hadm) (producer_hN hM ℓ hadm)
        hFa hc hU (ZInQ.Contrib.OneProof.Ms7E11.hconj_proved D₀ kSel serre cmj ℓ h hadm F hc)).r
        2) ≃
    Fin ((ZInQ.Contrib.OneProof.Ms6Final.EmptyChain.coreMDK (h410OfGD hGD) h51 milne h23 hlcd
        hloc hglob hcf (producer_hS2N bcdt D₀ kSel ℓ h hadm) (producer_hN hM ℓ hadm) hFa
        hc hU (ZInQ.Contrib.OneProof.Ms7E11.hconj_proved D₀ kSel serre cmj ℓ h hadm F hc)).r 1)
        ⊕
      (Fin ((ZInQ.Contrib.OneProof.Ms6Final.EmptyChain.coreMDK (h410OfGD hGD) h51 milne h23 hlcd
        hloc hglob hcf (producer_hS2N bcdt D₀ kSel ℓ h hadm) (producer_hN hM ℓ hadm)
        hFa hc hU (ZInQ.Contrib.OneProof.Ms7E11.hconj_proved D₀ kSel serre cmj ℓ h hadm F hc)).r
        3) ⊕ Unit))

/-- **Step-4 sub-gate row, base form** (named input, kind M; tex 3940–3985, 4041–4080, 4142–4194):
for the target central values `c*`, there are start pins at the addresses with no unused prime
and step data at the addresses with one whose core family is regular at `t = 0` at every address,
satisfies the unit identity at every address with an unused prime, and has nonzero central
coordinate `w₀(x)` with `v₂(w₀(x)) ≤ v₂(c*(x))` at every address. -/
def JointBaseRow (c : ∀ (ℓ : ℕ) (h : ℤ) (hadm : Adm ℓ) (_ : CompanionFact (idxDataK D₀ kSel ℓ
    h).toRCData) (F : Family)
      (_ : F.Admissible (idxDataK D₀ kSel ℓ h).toRCData.S (idxDataK D₀ kSel ℓ h).toRCData.kfin)
      (_ : CharOver serre cmj hadm.1 (idxDataK D₀ kSel ℓ h).toRCData.kfin F) (_ : Addr F.b),
          ℚ_[2]) : Prop :=
  ∃ (pins : ∀ (ℓ : ℕ) (h : ℤ) (hadm : Adm ℓ) (hcf : CompanionFact (idxDataK D₀ kSel ℓ h).toRCData)
      (F : Family)
      (hFa : F.Admissible (idxDataK D₀ kSel ℓ h).toRCData.S (idxDataK D₀ kSel ℓ h).toRCData.kfin)
      (hc : CharOver serre cmj hadm.1 (idxDataK D₀ kSel ℓ h).toRCData.kfin F) (x : Addr F.b)
      (h0 : unusedAt F x = ∅),
      letI := pkg2_elliptic hadm.1
      ∀ s, StartPin0 (noChainPresOf (coreNCI bcdt hM ℓ h hadm hcf F hFa hc x h0)) s) (E :
          ZInQ.Contrib.OneProof.Ms7E10.ChainsE10 milne
    (h410OfGD hGD) h51 h23 hlcd hloc hglob (producer_hS2N bcdt D₀ kSel) (producer_hN hM) ccl
    (ZInQ.Contrib.OneProof.Ms7E11.hconj_proved D₀ kSel serre cmj)),
    (∀ (ℓ : ℕ) (h : ℤ) (hadm : Adm ℓ) (hcf : CompanionFact (idxDataK D₀ kSel ℓ h).toRCData) (F :
        Family)
      (hFa : F.Admissible (idxDataK D₀ kSel ℓ h).toRCData.S (idxDataK D₀ kSel ℓ h).toRCData.kfin)
      (hc : CharOver serre cmj hadm.1 (idxDataK D₀ kSel ℓ h).toRCData.kfin F) (x : Addr F.b),
      CorePrimRegularAt (coreFamily6_ofGapsMS71 (iwasawa := iwasawa) bcdt hM hGD h51 h23 hlcd hloc
          hglob ccl E σB
        (noChainProducer bcdt hM (ZInQ.Contrib.OneProof.Ms7Mx.E9.ncPrints hGD h51 milne h23 hlcd
            hloc hglob) ccl hsplitProved pins)) ℓ h hadm hcf F hFa hc x) ∧
    (∀ (ℓ : ℕ) (h : ℤ) (hadm : Adm ℓ) (hcf : CompanionFact (idxDataK D₀ kSel ℓ h).toRCData) (F :
        Family)
      (hFa : F.Admissible (idxDataK D₀ kSel ℓ h).toRCData.S (idxDataK D₀ kSel ℓ h).toRCData.kfin)
      (hc : CharOver serre cmj hadm.1 (idxDataK D₀ kSel ℓ h).toRCData.kfin F) (x : Addr F.b),
      (unusedAt F x).Nonempty → CoreUnitAt (coreFamily6_ofGapsMS71 (iwasawa := iwasawa) bcdt hM
          hGD h51 h23 hlcd hloc hglob ccl E σB
        (noChainProducer bcdt hM (ZInQ.Contrib.OneProof.Ms7Mx.E9.ncPrints hGD h51 milne h23 hlcd
            hloc hglob) ccl hsplitProved pins)) ℓ h hadm hcf F hFa hc x) ∧
    (∀ (ℓ : ℕ) (h : ℤ) (hadm : Adm ℓ) (hcf : CompanionFact (idxDataK D₀ kSel ℓ h).toRCData) (F :
        Family)
      (hFa : F.Admissible (idxDataK D₀ kSel ℓ h).toRCData.S (idxDataK D₀ kSel ℓ h).toRCData.kfin)
      (hc : CharOver serre cmj hadm.1 (idxDataK D₀ kSel ℓ h).toRCData.kfin F) (x : Addr F.b),
      ∀ U : PowerSeries ℚ_[2], IsTExpansion ((coreFamily6_ofGapsMS71 (iwasawa := iwasawa) bcdt hM
          hGD h51 h23 hlcd hloc hglob ccl E σB
        (noChainProducer bcdt hM (ZInQ.Contrib.OneProof.Ms7Mx.E9.ncPrints hGD h51 milne h23 hlcd
            hloc hglob) ccl hsplitProved pins)).uP ℓ h hadm hcf F hFa hc x) U →
        central U ≠ 0 ∧
          (c ℓ h hadm hcf F hFa hc x ≠ 0 → (central U).valuation ≤ (c ℓ h hadm hcf F hFa hc
              x).valuation))

/-- **From the row: start pins and step data reaching the targets** (PROVED, from
`relative_target`). -/
theorem jointBaseRow_target (c : ∀ (ℓ : ℕ) (h : ℤ) (hadm : Adm ℓ) (_ : CompanionFact (idxDataK
    D₀ kSel ℓ h).toRCData) (F : Family)
      (_ : F.Admissible (idxDataK D₀ kSel ℓ h).toRCData.S (idxDataK D₀ kSel ℓ h).toRCData.kfin)
      (_ : CharOver serre cmj hadm.1 (idxDataK D₀ kSel ℓ h).toRCData.kfin F) (_ : Addr F.b),
          ℚ_[2])
    (H : JointBaseRow (iwasawa := iwasawa) bcdt hM hGD h51 h23 hlcd hloc hglob ccl σB c) :
    ∃ (pins : ∀ (ℓ : ℕ) (h : ℤ) (hadm : Adm ℓ) (hcf : CompanionFact (idxDataK D₀ kSel ℓ
        h).toRCData) (F : Family)
      (hFa : F.Admissible (idxDataK D₀ kSel ℓ h).toRCData.S (idxDataK D₀ kSel ℓ h).toRCData.kfin)
      (hc : CharOver serre cmj hadm.1 (idxDataK D₀ kSel ℓ h).toRCData.kfin F) (x : Addr F.b)
      (h0 : unusedAt F x = ∅),
      letI := pkg2_elliptic hadm.1
      ∀ s, StartPin0 (noChainPresOf (coreNCI bcdt hM ℓ h hadm hcf F hFa hc x h0)) s) (E :
          ZInQ.Contrib.OneProof.Ms7E10.ChainsE10 milne
    (h410OfGD hGD) h51 h23 hlcd hloc hglob (producer_hS2N bcdt D₀ kSel) (producer_hN hM) ccl
    (ZInQ.Contrib.OneProof.Ms7E11.hconj_proved D₀ kSel serre cmj)),
      (∀ (ℓ : ℕ) (h : ℤ) (hadm : Adm ℓ) (hcf : CompanionFact (idxDataK D₀ kSel ℓ h).toRCData) (F :
          Family)
      (hFa : F.Admissible (idxDataK D₀ kSel ℓ h).toRCData.S (idxDataK D₀ kSel ℓ h).toRCData.kfin)
      (hc : CharOver serre cmj hadm.1 (idxDataK D₀ kSel ℓ h).toRCData.kfin F) (x : Addr F.b),
        CorePrimRegularAt (coreFamily6_ofGapsMS71 (iwasawa := iwasawa) bcdt hM hGD h51 h23 hlcd
            hloc hglob ccl E σB
        (noChainProducer bcdt hM (ZInQ.Contrib.OneProof.Ms7Mx.E9.ncPrints hGD h51 milne h23 hlcd
            hloc hglob) ccl hsplitProved pins)) ℓ h hadm hcf F hFa hc x) ∧
      (∀ (ℓ : ℕ) (h : ℤ) (hadm : Adm ℓ) (hcf : CompanionFact (idxDataK D₀ kSel ℓ h).toRCData) (F :
          Family)
      (hFa : F.Admissible (idxDataK D₀ kSel ℓ h).toRCData.S (idxDataK D₀ kSel ℓ h).toRCData.kfin)
      (hc : CharOver serre cmj hadm.1 (idxDataK D₀ kSel ℓ h).toRCData.kfin F) (x : Addr F.b),
        (unusedAt F x).Nonempty → CoreUnitAt (coreFamily6_ofGapsMS71 (iwasawa := iwasawa) bcdt hM
            hGD h51 h23 hlcd hloc hglob ccl E σB
        (noChainProducer bcdt hM (ZInQ.Contrib.OneProof.Ms7Mx.E9.ncPrints hGD h51 milne h23 hlcd
            hloc hglob) ccl hsplitProved pins)) ℓ h hadm hcf F hFa hc x) ∧
      (∀ (ℓ : ℕ) (h : ℤ) (hadm : Adm ℓ) (hcf : CompanionFact (idxDataK D₀ kSel ℓ h).toRCData) (F :
          Family)
      (hFa : F.Admissible (idxDataK D₀ kSel ℓ h).toRCData.S (idxDataK D₀ kSel ℓ h).toRCData.kfin)
      (hc : CharOver serre cmj hadm.1 (idxDataK D₀ kSel ℓ h).toRCData.kfin F) (x : Addr F.b),
        ∀ U : PowerSeries ℚ_[2], IsTExpansion ((coreFamily6_ofGapsMS71 (iwasawa := iwasawa) bcdt
            hM hGD h51 h23 hlcd hloc hglob ccl E σB
        (noChainProducer bcdt hM (ZInQ.Contrib.OneProof.Ms7Mx.E9.ncPrints hGD h51 milne h23 hlcd
            hloc hglob) ccl hsplitProved pins)).uP ℓ h hadm hcf F hFa hc x) U → central U = c ℓ h
                hadm hcf F hFa hc x) := by
  obtain ⟨pins, E, hP, hε, hw⟩ := H
  obtain ⟨a, h1, h2, h3⟩ := relative_target bcdt hM hGD h51 h23 hlcd hloc hglob ccl E σB pins c hP
      hε
    hw
  exact ⟨_, _, h1, h2, h3⟩

end ZInQ.Contrib.OneProof.Ms7Mx.E9.Joint
