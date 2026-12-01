import ZInQKernel.Contrib.OneProof.Ms7Mx.E9.Joint.Core
import ZInQKernel.Contrib.OneProof.Ms7Mx.E9.Joint.ChainAddr

/-!
# Joint witness (C)+(D): the core family with scaled retention chains

At an address with an unused prime the core family `Ms71Final.Conj.coreFamily6_ofGapsMS71 … E …`
reads the step data `E` (`Ms7E10.ChainsE10`). Scaling the retention chain of the step data at the
address by `t ∈ Λ` (`scaledE`) scales both the primitive coordinate and the corrected coordinate of
the core family there by `t` (`core_uP_scaleE`, `core_uT_scaleE`); the unit `ε` with
`ũ = ε · u′` is unchanged.

* `scaledE` (definition);
* **`core_uP_scaleE`**, **`core_uT_scaleE`** (PROVED).

Kinds: definitions and PROVED.
-/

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

open ZInQ.Contrib.OneProof.Ms7E10 (StepGap)
open ZInQ.Manuscript.RC.Limits (stageIdeal)

variable {D₀ : ∀ ℓ : ℕ, ℤ → WData ℓ} {kSel : ℕ → ℤ → ℤ} {serre : SerreThm3} {cmj : CMjInteger}
  {milne : MilneADT_I_2_8} {iwasawa : IwasawaGenerators}
  (bcdt : ZInQ.Manuscript.PoleS12.BCDTThmA)
  (hM : ZInQ.Manuscript.RC.PrintsAnalytic.ModularNewform)
  (hGD : ZInQ.Contrib.RC53Assist.CalibrationShape.MilneGlobalDimensionTwo)
  (h51 : MilneADT_I_5_1_totallyComplex)
  (h23 : MilneADT_I_2_3_trivial) (hlcd : MilneLocalDimensionTwo)
  (hloc : MilneLocalFiniteness) (hglob : MilneGlobalFiniteness)
  (ccl : ∀ (ℓ : ℕ) (h : ℤ) (hadm : Adm ℓ), CCLData (coreCoefK D₀ kSel ℓ h hadm.1))
  (E : ZInQ.Contrib.OneProof.Ms7E10.ChainsE10 milne
    (h410OfGD hGD) h51 h23 hlcd hloc hglob (producer_hS2N bcdt D₀ kSel) (producer_hN hM) ccl
    (ZInQ.Contrib.OneProof.Ms7E11.hconj_proved D₀ kSel serre cmj))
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

/-- On a chain the corrected coordinate of an address core is the retained one. PROVED. -/
theorem uTildeLim_of_ne {ℓ : ℕ} {_ : (Ecurve ℓ).IsElliptic} {C : TateCoef (Ecurve ℓ)} {D : RCData ℓ}
    {F : Family} {x : Addr F.b} {Ψ : GenuineFamilyMovingCharacter C.K ℓ F.Q} {U : Ultrafilter ℕ}
    {hU : (U : Filter ℕ) ≤ Filter.cofinite} {h28 : MilneADT_I_2_8} {hI : IwasawaGenerators}
    (A : AddrCore C D F x Ψ U hU h28 hI) (h : A.P.ps ≠ []) : A.uTildeLim = A.uRetLim := by
  unfold AddrCore.uTildeLim
  exact ite_eq_right_iff.mpr fun h' => absurd h' h

/-- The step data with the retention chain at every address with an unused prime scaled by `t`
there. Definition. -/
def scaledE
    (t : ∀ (ℓ : ℕ) (h : ℤ) (hadm : Adm ℓ) (_ : CompanionFact (idxDataK D₀ kSel ℓ h).toRCData)
      (F : Family)
      (_ : F.Admissible (idxDataK D₀ kSel ℓ h).toRCData.S (idxDataK D₀ kSel ℓ h).toRCData.kfin)
      (_ : CharOver serre cmj hadm.1 (idxDataK D₀ kSel ℓ h).toRCData.kfin F) (x : Addr F.b),
      (unusedAt F x).Nonempty → LamI) :
    ZInQ.Contrib.OneProof.Ms7E10.ChainsE10 milne
      (h410OfGD hGD) h51 h23 hlcd hloc hglob (producer_hS2N bcdt D₀ kSel) (producer_hN hM) ccl
      (ZInQ.Contrib.OneProof.Ms7E11.hconj_proved D₀ kSel serre cmj) :=
  fun ℓ h hadm hcf F hFa hc x hU =>
    letI := pkg2_elliptic hadm.1
    StepGap.scale (E ℓ h hadm hcf F hFa hc x hU)
      (fun s => Ideal.Quotient.mk (stageIdeal s) (t ℓ h hadm hcf F hFa hc x hU))

/-- **Scaling the retention chain at an address with an unused prime by `t` scales the primitive
coordinate of the core family there by `t`.** PROVED. -/
theorem core_uP_scaleE
    (noChain : ∀ (ℓ : ℕ) (h : ℤ) (hadm : Adm ℓ)
      (_ : CompanionFact (idxDataK D₀ kSel ℓ h).toRCData) (F : Family)
      (_ : F.Admissible (idxDataK D₀ kSel ℓ h).toRCData.S (idxDataK D₀ kSel ℓ h).toRCData.kfin)
      (_ : CharOver serre cmj hadm.1 (idxDataK D₀ kSel ℓ h).toRCData.kfin F) (x : Addr F.b),
      unusedAt F x = ∅ →
        letI := pkg2_elliptic hadm.1
        NoChainCore (coreCoefK D₀ kSel ℓ h hadm.1) F x famU famU_le)
    (t : ∀ (ℓ : ℕ) (h : ℤ) (hadm : Adm ℓ) (_ : CompanionFact (idxDataK D₀ kSel ℓ h).toRCData)
      (F : Family)
      (_ : F.Admissible (idxDataK D₀ kSel ℓ h).toRCData.S (idxDataK D₀ kSel ℓ h).toRCData.kfin)
      (_ : CharOver serre cmj hadm.1 (idxDataK D₀ kSel ℓ h).toRCData.kfin F) (x : Addr F.b),
      (unusedAt F x).Nonempty → LamI)
    (ℓ : ℕ) (h : ℤ) (hadm : Adm ℓ) (hcf : CompanionFact (idxDataK D₀ kSel ℓ h).toRCData)
    (F : Family)
    (hFa : F.Admissible (idxDataK D₀ kSel ℓ h).toRCData.S (idxDataK D₀ kSel ℓ h).toRCData.kfin)
    (hc : CharOver serre cmj hadm.1 (idxDataK D₀ kSel ℓ h).toRCData.kfin F) (x : Addr F.b)
    (hU : (unusedAt F x).Nonempty) :
    (coreFamily6_ofGapsMS71 (iwasawa := iwasawa) bcdt hM hGD h51 h23 hlcd hloc hglob ccl
      (scaledE bcdt hM hGD h51 h23 hlcd hloc hglob ccl E t) σB noChain).uP ℓ h hadm hcf F hFa hc x =
      lamToF (t ℓ h hadm hcf F hFa hc x hU) *
        (coreFamily6_ofGapsMS71 (iwasawa := iwasawa) bcdt hM hGD h51 h23 hlcd hloc hglob ccl E σB
          noChain).uP ℓ h hadm hcf F hFa hc x := by
  have := pkg2_elliptic hadm.1
  unfold CoreFamily6.uP coreFamily6_ofGapsMS71 Ms7Final.Conj.coreFamily6_ofGapsMS7
    Ms7E10.coreFamily6_ofE10 Ms6Final.EmptyChain.coreFamily6_ofGaps
  rw [dite_eq_left_of_eq_true (eq_true hU), dite_eq_left_of_eq_true (eq_true hU)]
  classical
  unfold Ms6Final.EmptyChain.CoreSlot.uP AddrCore.uPrimLim
  exact toInputs_limV_scale _ _ _ _ _ _

/-- **Scaling the retention chain at an address with an unused prime by `t` scales the corrected
coordinate of the core family there by `t`.** PROVED. -/
theorem core_uT_scaleE
    (noChain : ∀ (ℓ : ℕ) (h : ℤ) (hadm : Adm ℓ)
      (_ : CompanionFact (idxDataK D₀ kSel ℓ h).toRCData) (F : Family)
      (_ : F.Admissible (idxDataK D₀ kSel ℓ h).toRCData.S (idxDataK D₀ kSel ℓ h).toRCData.kfin)
      (_ : CharOver serre cmj hadm.1 (idxDataK D₀ kSel ℓ h).toRCData.kfin F) (x : Addr F.b),
      unusedAt F x = ∅ →
        letI := pkg2_elliptic hadm.1
        NoChainCore (coreCoefK D₀ kSel ℓ h hadm.1) F x famU famU_le)
    (t : ∀ (ℓ : ℕ) (h : ℤ) (hadm : Adm ℓ) (_ : CompanionFact (idxDataK D₀ kSel ℓ h).toRCData)
      (F : Family)
      (_ : F.Admissible (idxDataK D₀ kSel ℓ h).toRCData.S (idxDataK D₀ kSel ℓ h).toRCData.kfin)
      (_ : CharOver serre cmj hadm.1 (idxDataK D₀ kSel ℓ h).toRCData.kfin F) (x : Addr F.b),
      (unusedAt F x).Nonempty → LamI)
    (ℓ : ℕ) (h : ℤ) (hadm : Adm ℓ) (hcf : CompanionFact (idxDataK D₀ kSel ℓ h).toRCData)
    (F : Family)
    (hFa : F.Admissible (idxDataK D₀ kSel ℓ h).toRCData.S (idxDataK D₀ kSel ℓ h).toRCData.kfin)
    (hc : CharOver serre cmj hadm.1 (idxDataK D₀ kSel ℓ h).toRCData.kfin F) (x : Addr F.b)
    (hU : (unusedAt F x).Nonempty) :
    (coreFamily6_ofGapsMS71 (iwasawa := iwasawa) bcdt hM hGD h51 h23 hlcd hloc hglob ccl
      (scaledE bcdt hM hGD h51 h23 hlcd hloc hglob ccl E t) σB noChain).uT ℓ h hadm hcf F hFa hc x =
      lamToF (t ℓ h hadm hcf F hFa hc x hU) *
        (coreFamily6_ofGapsMS71 (iwasawa := iwasawa) bcdt hM hGD h51 h23 hlcd hloc hglob ccl E σB
          noChain).uT ℓ h hadm hcf F hFa hc x := by
  have := pkg2_elliptic hadm.1
  unfold CoreFamily6.uT coreFamily6_ofGapsMS71 Ms7Final.Conj.coreFamily6_ofGapsMS7
    Ms7E10.coreFamily6_ofE10 Ms6Final.EmptyChain.coreFamily6_ofGaps
  rw [dite_eq_left_of_eq_true (eq_true hU), dite_eq_left_of_eq_true (eq_true hU)]
  classical
  simp only [Ms6Final.EmptyChain.CoreSlot.uT]
  refine ((uTildeLim_of_ne _ ?_).trans ?_).trans
    (congrArg (lamToF (t ℓ h hadm hcf F hFa hc x hU) * ·) (uTildeLim_of_ne _ ?_)).symm
  · exact List.ne_nil_of_length_pos (Ms7E10.stagedPresentationOf_ps_pos _)
  · exact addrCore_uRetLim_scale milne iwasawa (E ℓ h hadm hcf F hFa hc x hU)
      (σB ℓ h hadm hcf F hFa hc x hU) (t ℓ h hadm hcf F hFa hc x hU)
  · exact List.ne_nil_of_length_pos (Ms7E10.stagedPresentationOf_ps_pos _)

end ZInQ.Contrib.OneProof.Ms7Mx.E9.Joint
