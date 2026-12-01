import ZInQKernel.Contrib.OneProof.Ms7Mx.E9.Joint.CoreChain
import ZInQKernel.Contrib.OneProof.Ms7E6.Reg.PrimChar

/-!
# Joint witness (E): the relative statement, base form

Base data: start pins `pins` at the addresses with no unused prime and step data `E` at the
addresses with one, whose core family (`Ms71Final.Conj.coreFamily6_ofGapsMS71` with the no-chain
cores `Ms7Mx.E9.noChainProducer … pins`) is regular at `t = 0` (`Ms7E6.CorePrimRegularAt`) at
every address and satisfies the unit identity (`Ms7E6.CoreUnitAt`) at every address with an unused
prime. Scaling the pins and the retention chains at every address `x` by `a(x) ∈ ℤ₂ ⊂ Λ` gives a
core family that is again regular and satisfies the unit identity (with the same units), and whose
primitive coordinate has central value `a(x) · w₀(x)`, `w₀(x)` the central value of the base
(**`relative_scaled`**). Hence every target `c*(x)` with `w₀(x) ≠ 0` and
`v₂(w₀(x)) ≤ v₂(c*(x))` is reached (**`relative_target`**); the valuation condition is a
hypothesis (the pins scale only by elements of `Λ`, which is integral; tex 3940–3985, 4041–4080).

* `primRegularAt_of_scale`, `central_of_scale`, `unitAt_of_scale`, `norm_le_of_valuation_le`
  (PROVED, generic);
* `core_uP_chain_irrel`, `core_uT_chain_irrel` (PROVED): at an address with an unused prime the
  core family does not read the no-chain cores;
* `core_uP_scaled`, `core_uT_scaled` (PROVED);
* **`relative_scaled`**, **`relative_target`** (PROVED).

Kinds: PROVED.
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

open ZInQ.Contrib.OneProof.Ms7E6 (CorePrimRegularAt CoreUnitAt)

section Generic

variable {D₀ : ∀ ℓ : ℕ, ℤ → WData ℓ} {kSel : ℕ → ℤ → ℤ} {serre : SerreThm3} {cmj : CMjInteger}
  {milne : MilneADT_I_2_8} {iwasawa : IwasawaGenerators}
  {core core' : CoreFamily6 D₀ kSel serre cmj milne iwasawa} {ℓ : ℕ} {h : ℤ} {hadm : Adm ℓ}
  {hcf : CompanionFact (idxDataK D₀ kSel ℓ h).toRCData} {F : Family}
  {hFa : F.Admissible (idxDataK D₀ kSel ℓ h).toRCData.S (idxDataK D₀ kSel ℓ h).toRCData.kfin}
  {hc : CharOver serre cmj hadm.1 (idxDataK D₀ kSel ℓ h).toRCData.kfin F} {x : Addr F.b}

/-- A scaled core is regular where the core is. PROVED. -/
theorem primRegularAt_of_scale (t : LamI)
    (hp : core'.uP ℓ h hadm hcf F hFa hc x = lamToF t * core.uP ℓ h hadm hcf F hFa hc x)
    (hP : CorePrimRegularAt core ℓ h hadm hcf F hFa hc x) :
    CorePrimRegularAt core' ℓ h hadm hcf F hFa hc x := by
  obtain ⟨U, hU⟩ := hP
  refine ⟨lamIncl t * U, ?_⟩
  rw [hp]
  exact isTExpansion_mul t hU

/-- The central value of a scaled core is `t(0)` times that of the core. PROVED. -/
theorem central_of_scale (t : LamI)
    (hp : core'.uP ℓ h hadm hcf F hFa hc x = lamToF t * core.uP ℓ h hadm hcf F hFa hc x)
    {U U' : PowerSeries ℚ_[2]} (hU : IsTExpansion (core.uP ℓ h hadm hcf F hFa hc x) U)
    (hU' : IsTExpansion (core'.uP ℓ h hadm hcf F hFa hc x) U') :
    central U' = (PowerSeries.constantCoeff (R := ℤ_[2]) t : ℚ_[2]) * central U := by
  have e : IsTExpansion (core'.uP ℓ h hadm hcf F hFa hc x) (lamIncl t * U) := by
    rw [hp]
    exact isTExpansion_mul t hU
  rw [← isTExpansion_unique e hU', central_lamIncl_mul]

/-- A scaled core satisfies the unit identity, with the same unit, where the core does.
PROVED. -/
theorem unitAt_of_scale (t : LamI)
    (hp : core'.uP ℓ h hadm hcf F hFa hc x = lamToF t * core.uP ℓ h hadm hcf F hFa hc x)
    (ht : core'.uT ℓ h hadm hcf F hFa hc x = lamToF t * core.uT ℓ h hadm hcf F hFa hc x)
    (hε : CoreUnitAt core ℓ h hadm hcf F hFa hc x) : CoreUnitAt core' ℓ h hadm hcf F hFa hc x := by
  obtain ⟨ε, he⟩ := hε
  refine ⟨ε, ?_⟩
  rw [ht, hp, he]
  ring

omit core core' in
/-- `v₂(w) ≤ v₂(c)` gives `‖c‖ ≤ ‖w‖`. PROVED. -/
theorem norm_le_of_valuation_le {w c : ℚ_[2]} (hw : w ≠ 0) (h : c ≠ 0 → w.valuation ≤ c.valuation) :
    ‖c‖ ≤ ‖w‖ := by
  by_cases hc : c = 0
  · rw [hc, norm_zero]
    exact norm_nonneg _
  · rw [Padic.norm_eq_zpow_neg_valuation hc, Padic.norm_eq_zpow_neg_valuation hw]
    exact zpow_le_zpow_right₀ (by norm_num) (neg_le_neg (h hc))

end Generic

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

/-- At an address with an unused prime the primitive coordinate of the core family does not
depend on the no-chain cores. PROVED. -/
theorem core_uP_chain_irrel (noChain : ∀ (ℓ : ℕ) (h : ℤ) (hadm : Adm ℓ) (_ : CompanionFact
    (idxDataK D₀ kSel ℓ h).toRCData) (F : Family)
      (_ : F.Admissible (idxDataK D₀ kSel ℓ h).toRCData.S (idxDataK D₀ kSel ℓ h).toRCData.kfin)
      (_ : CharOver serre cmj hadm.1 (idxDataK D₀ kSel ℓ h).toRCData.kfin F) (x : Addr F.b),
      unusedAt F x = ∅ →
        letI := pkg2_elliptic hadm.1
        NoChainCore (coreCoefK D₀ kSel ℓ h hadm.1) F x famU famU_le) (noChain' : ∀ (ℓ : ℕ) (h : ℤ)
            (hadm : Adm ℓ) (_ : CompanionFact (idxDataK D₀ kSel ℓ h).toRCData) (F : Family)
      (_ : F.Admissible (idxDataK D₀ kSel ℓ h).toRCData.S (idxDataK D₀ kSel ℓ h).toRCData.kfin)
      (_ : CharOver serre cmj hadm.1 (idxDataK D₀ kSel ℓ h).toRCData.kfin F) (x : Addr F.b),
      unusedAt F x = ∅ →
        letI := pkg2_elliptic hadm.1
        NoChainCore (coreCoefK D₀ kSel ℓ h hadm.1) F x famU famU_le)
    (ℓ : ℕ) (h : ℤ) (hadm : Adm ℓ) (hcf : CompanionFact (idxDataK D₀ kSel ℓ h).toRCData)
    (F : Family) (hFa : F.Admissible (idxDataK D₀ kSel ℓ h).toRCData.S (idxDataK D₀ kSel ℓ
        h).toRCData.kfin)
    (hc : CharOver serre cmj hadm.1 (idxDataK D₀ kSel ℓ h).toRCData.kfin F) (x : Addr F.b) (hU :
        (unusedAt F x).Nonempty) :
    (coreFamily6_ofGapsMS71 (iwasawa := iwasawa) bcdt hM hGD h51 h23 hlcd hloc hglob ccl E σB
        noChain).uP ℓ h hadm hcf F hFa hc x =
      (coreFamily6_ofGapsMS71 (iwasawa := iwasawa) bcdt hM hGD h51 h23 hlcd hloc hglob ccl E σB
        noChain').uP ℓ h hadm hcf F hFa hc x := by
  unfold CoreFamily6.uP coreFamily6_ofGapsMS71 Ms7Final.Conj.coreFamily6_ofGapsMS7
    Ms7E10.coreFamily6_ofE10 Ms6Final.EmptyChain.coreFamily6_ofGaps
  rw [dite_eq_left_of_eq_true (eq_true hU), dite_eq_left_of_eq_true (eq_true hU)]

/-- At an address with an unused prime the corrected coordinate of the core family does not
depend on the no-chain cores. PROVED. -/
theorem core_uT_chain_irrel (noChain : ∀ (ℓ : ℕ) (h : ℤ) (hadm : Adm ℓ) (_ : CompanionFact
    (idxDataK D₀ kSel ℓ h).toRCData) (F : Family)
      (_ : F.Admissible (idxDataK D₀ kSel ℓ h).toRCData.S (idxDataK D₀ kSel ℓ h).toRCData.kfin)
      (_ : CharOver serre cmj hadm.1 (idxDataK D₀ kSel ℓ h).toRCData.kfin F) (x : Addr F.b),
      unusedAt F x = ∅ →
        letI := pkg2_elliptic hadm.1
        NoChainCore (coreCoefK D₀ kSel ℓ h hadm.1) F x famU famU_le) (noChain' : ∀ (ℓ : ℕ) (h : ℤ)
            (hadm : Adm ℓ) (_ : CompanionFact (idxDataK D₀ kSel ℓ h).toRCData) (F : Family)
      (_ : F.Admissible (idxDataK D₀ kSel ℓ h).toRCData.S (idxDataK D₀ kSel ℓ h).toRCData.kfin)
      (_ : CharOver serre cmj hadm.1 (idxDataK D₀ kSel ℓ h).toRCData.kfin F) (x : Addr F.b),
      unusedAt F x = ∅ →
        letI := pkg2_elliptic hadm.1
        NoChainCore (coreCoefK D₀ kSel ℓ h hadm.1) F x famU famU_le)
    (ℓ : ℕ) (h : ℤ) (hadm : Adm ℓ) (hcf : CompanionFact (idxDataK D₀ kSel ℓ h).toRCData)
    (F : Family) (hFa : F.Admissible (idxDataK D₀ kSel ℓ h).toRCData.S (idxDataK D₀ kSel ℓ
        h).toRCData.kfin)
    (hc : CharOver serre cmj hadm.1 (idxDataK D₀ kSel ℓ h).toRCData.kfin F) (x : Addr F.b) (hU :
        (unusedAt F x).Nonempty) :
    (coreFamily6_ofGapsMS71 (iwasawa := iwasawa) bcdt hM hGD h51 h23 hlcd hloc hglob ccl E σB
        noChain).uT ℓ h hadm hcf F hFa hc x =
      (coreFamily6_ofGapsMS71 (iwasawa := iwasawa) bcdt hM hGD h51 h23 hlcd hloc hglob ccl E σB
        noChain').uT ℓ h hadm hcf F hFa hc x := by
  unfold CoreFamily6.uT coreFamily6_ofGapsMS71 Ms7Final.Conj.coreFamily6_ofGapsMS7
    Ms7E10.coreFamily6_ofE10 Ms6Final.EmptyChain.coreFamily6_ofGaps
  rw [dite_eq_left_of_eq_true (eq_true hU), dite_eq_left_of_eq_true (eq_true hU)]

/-- **The primitive coordinate of the scaled core family is `a(x)` times that of the base, at
every address.** PROVED. -/
theorem core_uP_scaled (pins : ∀ (ℓ : ℕ) (h : ℤ) (hadm : Adm ℓ) (hcf : CompanionFact (idxDataK D₀
    kSel ℓ h).toRCData) (F : Family)
      (hFa : F.Admissible (idxDataK D₀ kSel ℓ h).toRCData.S (idxDataK D₀ kSel ℓ h).toRCData.kfin)
      (hc : CharOver serre cmj hadm.1 (idxDataK D₀ kSel ℓ h).toRCData.kfin F) (x : Addr F.b)
      (h0 : unusedAt F x = ∅),
      letI := pkg2_elliptic hadm.1
      ∀ s, StartPin0 (noChainPresOf (coreNCI bcdt hM ℓ h hadm hcf F hFa hc x h0)) s) (a : ∀ (ℓ :
          ℕ) (h : ℤ) (hadm : Adm ℓ) (_ : CompanionFact (idxDataK D₀ kSel ℓ h).toRCData) (F :
              Family)
      (_ : F.Admissible (idxDataK D₀ kSel ℓ h).toRCData.S (idxDataK D₀ kSel ℓ h).toRCData.kfin)
      (_ : CharOver serre cmj hadm.1 (idxDataK D₀ kSel ℓ h).toRCData.kfin F) (_ : Addr F.b), ℤ_[2])
    (ℓ : ℕ) (h : ℤ) (hadm : Adm ℓ) (hcf : CompanionFact (idxDataK D₀ kSel ℓ h).toRCData)
    (F : Family) (hFa : F.Admissible (idxDataK D₀ kSel ℓ h).toRCData.S (idxDataK D₀ kSel ℓ
        h).toRCData.kfin)
    (hc : CharOver serre cmj hadm.1 (idxDataK D₀ kSel ℓ h).toRCData.kfin F) (x : Addr F.b) :
    (coreFamily6_ofGapsMS71 (iwasawa := iwasawa) bcdt hM hGD h51 h23 hlcd hloc hglob ccl (scaledE
        bcdt hM hGD h51 h23 hlcd hloc hglob ccl E (fun ℓ h hadm hcf F hFa hc x _ => PowerSeries.C
            (a ℓ h hadm hcf F hFa hc x))) σB
        (noChainProducer bcdt hM (ZInQ.Contrib.OneProof.Ms7Mx.E9.ncPrints hGD h51 milne h23 hlcd
            hloc hglob) ccl hsplitProved (scaledPins bcdt hM pins (fun ℓ h hadm hcf F hFa hc x _
                => PowerSeries.C (a ℓ h hadm hcf F hFa hc x))))).uP ℓ h hadm hcf F hFa hc x =
      lamToF (PowerSeries.C (a ℓ h hadm hcf F hFa hc x)) * (coreFamily6_ofGapsMS71 (iwasawa :=
          iwasawa) bcdt hM hGD h51 h23 hlcd hloc hglob ccl E σB
        (noChainProducer bcdt hM (ZInQ.Contrib.OneProof.Ms7Mx.E9.ncPrints hGD h51 milne h23 hlcd
            hloc hglob) ccl hsplitProved pins)).uP ℓ h hadm hcf F hFa hc x := by
  by_cases hU : (unusedAt F x).Nonempty
  · rw [core_uP_chain_irrel bcdt hM hGD h51 h23 hlcd hloc hglob ccl (scaledE bcdt hM hGD h51 h23
      hlcd hloc hglob ccl E (fun ℓ h hadm hcf F hFa hc x _ => PowerSeries.C (a ℓ h hadm hcf F hFa
          hc x))) σB (noChainProducer bcdt hM (ZInQ.Contrib.OneProof.Ms7Mx.E9.ncPrints hGD h51
              milne h23 hlcd hloc hglob) ccl hsplitProved (scaledPins bcdt hM pins (fun ℓ h hadm
                  hcf F hFa hc x _ => PowerSeries.C (a ℓ h hadm hcf F hFa hc x))))
      (noChainProducer bcdt hM (ZInQ.Contrib.OneProof.Ms7Mx.E9.ncPrints hGD h51 milne h23 hlcd
          hloc hglob) ccl hsplitProved pins) ℓ h hadm hcf F hFa hc x hU]
    exact core_uP_scaleE bcdt hM hGD h51 h23 hlcd hloc hglob ccl E σB (noChainProducer bcdt hM
        (ZInQ.Contrib.OneProof.Ms7Mx.E9.ncPrints hGD h51 milne h23 hlcd hloc hglob) ccl
            hsplitProved pins) (fun ℓ h hadm hcf F hFa hc x _ => PowerSeries.C (a ℓ h hadm hcf F
                hFa hc x)) ℓ h hadm hcf F hFa hc x hU
  · have h0 : unusedAt F x = ∅ := Finset.not_nonempty_iff_eq_empty.mp hU
    rw [core_uP_scalePins bcdt hM hGD h51 h23 hlcd hloc hglob ccl (scaledE bcdt hM hGD h51 h23
        hlcd hloc hglob ccl E (fun ℓ h hadm hcf F hFa hc x _ => PowerSeries.C (a ℓ h hadm hcf F
            hFa hc x))) σB pins (fun ℓ h hadm hcf F hFa hc x _ => PowerSeries.C (a ℓ h hadm hcf F
                hFa hc x)) ℓ h hadm hcf F hFa hc x h0]
    exact congrArg _ ((core_uP_noChain bcdt hM hGD h51 h23 hlcd hloc hglob ccl (scaledE bcdt hM
        hGD h51 h23 hlcd hloc hglob ccl E (fun ℓ h hadm hcf F hFa hc x _ => PowerSeries.C (a ℓ h
            hadm hcf F hFa hc x))) σB (noChainProducer bcdt hM
                (ZInQ.Contrib.OneProof.Ms7Mx.E9.ncPrints hGD h51 milne h23 hlcd hloc hglob) ccl
                    hsplitProved pins) ℓ h hadm hcf F hFa hc x h0).trans
      (core_uP_noChain bcdt hM hGD h51 h23 hlcd hloc hglob ccl E σB (noChainProducer bcdt hM
          (ZInQ.Contrib.OneProof.Ms7Mx.E9.ncPrints hGD h51 milne h23 hlcd hloc hglob) ccl
              hsplitProved pins) ℓ h hadm hcf F hFa hc x h0).symm)

/-- **The corrected coordinate of the scaled core family is `a(x)` times that of the base, at
every address with an unused prime.** PROVED. -/
theorem core_uT_scaled (pins : ∀ (ℓ : ℕ) (h : ℤ) (hadm : Adm ℓ) (hcf : CompanionFact (idxDataK D₀
    kSel ℓ h).toRCData) (F : Family)
      (hFa : F.Admissible (idxDataK D₀ kSel ℓ h).toRCData.S (idxDataK D₀ kSel ℓ h).toRCData.kfin)
      (hc : CharOver serre cmj hadm.1 (idxDataK D₀ kSel ℓ h).toRCData.kfin F) (x : Addr F.b)
      (h0 : unusedAt F x = ∅),
      letI := pkg2_elliptic hadm.1
      ∀ s, StartPin0 (noChainPresOf (coreNCI bcdt hM ℓ h hadm hcf F hFa hc x h0)) s) (a : ∀ (ℓ :
          ℕ) (h : ℤ) (hadm : Adm ℓ) (_ : CompanionFact (idxDataK D₀ kSel ℓ h).toRCData) (F :
              Family)
      (_ : F.Admissible (idxDataK D₀ kSel ℓ h).toRCData.S (idxDataK D₀ kSel ℓ h).toRCData.kfin)
      (_ : CharOver serre cmj hadm.1 (idxDataK D₀ kSel ℓ h).toRCData.kfin F) (_ : Addr F.b), ℤ_[2])
    (ℓ : ℕ) (h : ℤ) (hadm : Adm ℓ) (hcf : CompanionFact (idxDataK D₀ kSel ℓ h).toRCData)
    (F : Family) (hFa : F.Admissible (idxDataK D₀ kSel ℓ h).toRCData.S (idxDataK D₀ kSel ℓ
        h).toRCData.kfin)
    (hc : CharOver serre cmj hadm.1 (idxDataK D₀ kSel ℓ h).toRCData.kfin F) (x : Addr F.b) (hU :
        (unusedAt F x).Nonempty) :
    (coreFamily6_ofGapsMS71 (iwasawa := iwasawa) bcdt hM hGD h51 h23 hlcd hloc hglob ccl (scaledE
        bcdt hM hGD h51 h23 hlcd hloc hglob ccl E (fun ℓ h hadm hcf F hFa hc x _ => PowerSeries.C
            (a ℓ h hadm hcf F hFa hc x))) σB
        (noChainProducer bcdt hM (ZInQ.Contrib.OneProof.Ms7Mx.E9.ncPrints hGD h51 milne h23 hlcd
            hloc hglob) ccl hsplitProved (scaledPins bcdt hM pins (fun ℓ h hadm hcf F hFa hc x _
                => PowerSeries.C (a ℓ h hadm hcf F hFa hc x))))).uT ℓ h hadm hcf F hFa hc x =
      lamToF (PowerSeries.C (a ℓ h hadm hcf F hFa hc x)) * (coreFamily6_ofGapsMS71 (iwasawa :=
          iwasawa) bcdt hM hGD h51 h23 hlcd hloc hglob ccl E σB
        (noChainProducer bcdt hM (ZInQ.Contrib.OneProof.Ms7Mx.E9.ncPrints hGD h51 milne h23 hlcd
            hloc hglob) ccl hsplitProved pins)).uT ℓ h hadm hcf F hFa hc x := by
  rw [core_uT_chain_irrel bcdt hM hGD h51 h23 hlcd hloc hglob ccl (scaledE bcdt hM hGD h51 h23
      hlcd hloc hglob ccl E (fun ℓ h hadm hcf F hFa hc x _ => PowerSeries.C (a ℓ h hadm hcf F hFa
          hc x))) σB (noChainProducer bcdt hM (ZInQ.Contrib.OneProof.Ms7Mx.E9.ncPrints hGD h51
              milne h23 hlcd hloc hglob) ccl hsplitProved (scaledPins bcdt hM pins (fun ℓ h hadm
                  hcf F hFa hc x _ => PowerSeries.C (a ℓ h hadm hcf F hFa hc x))))
    (noChainProducer bcdt hM (ZInQ.Contrib.OneProof.Ms7Mx.E9.ncPrints hGD h51 milne h23 hlcd hloc
        hglob) ccl hsplitProved pins) ℓ h hadm hcf F hFa hc x hU]
  exact core_uT_scaleE bcdt hM hGD h51 h23 hlcd hloc hglob ccl E σB (noChainProducer bcdt hM
      (ZInQ.Contrib.OneProof.Ms7Mx.E9.ncPrints hGD h51 milne h23 hlcd hloc hglob) ccl hsplitProved
          pins) (fun ℓ h hadm hcf F hFa hc x _ => PowerSeries.C (a ℓ h hadm hcf F hFa hc x)) ℓ h
              hadm hcf F hFa hc x hU

/-- **The relative statement, base form** (PROVED): from base pins and step data with
regularity at `t = 0` and the unit identity, scaling the pins and retention chains at every address
`x` by `a(x) ∈ ℤ₂` gives a core family with regularity, the unit identity, and central value
`a(x) · w₀(x)` at every address. -/
theorem relative_scaled (pins : ∀ (ℓ : ℕ) (h : ℤ) (hadm : Adm ℓ) (hcf : CompanionFact (idxDataK D₀
    kSel ℓ h).toRCData) (F : Family)
      (hFa : F.Admissible (idxDataK D₀ kSel ℓ h).toRCData.S (idxDataK D₀ kSel ℓ h).toRCData.kfin)
      (hc : CharOver serre cmj hadm.1 (idxDataK D₀ kSel ℓ h).toRCData.kfin F) (x : Addr F.b)
      (h0 : unusedAt F x = ∅),
      letI := pkg2_elliptic hadm.1
      ∀ s, StartPin0 (noChainPresOf (coreNCI bcdt hM ℓ h hadm hcf F hFa hc x h0)) s) (a : ∀ (ℓ :
          ℕ) (h : ℤ) (hadm : Adm ℓ) (_ : CompanionFact (idxDataK D₀ kSel ℓ h).toRCData) (F :
              Family)
      (_ : F.Admissible (idxDataK D₀ kSel ℓ h).toRCData.S (idxDataK D₀ kSel ℓ h).toRCData.kfin)
      (_ : CharOver serre cmj hadm.1 (idxDataK D₀ kSel ℓ h).toRCData.kfin F) (_ : Addr F.b), ℤ_[2])
    (hP₀ : ∀ (ℓ : ℕ) (h : ℤ) (hadm : Adm ℓ) (hcf : CompanionFact (idxDataK D₀ kSel ℓ h).toRCData)
        (F : Family)
      (hFa : F.Admissible (idxDataK D₀ kSel ℓ h).toRCData.S (idxDataK D₀ kSel ℓ h).toRCData.kfin)
      (hc : CharOver serre cmj hadm.1 (idxDataK D₀ kSel ℓ h).toRCData.kfin F) (x : Addr F.b),
      CorePrimRegularAt (coreFamily6_ofGapsMS71 (iwasawa := iwasawa) bcdt hM hGD h51 h23 hlcd hloc
          hglob ccl E σB
        (noChainProducer bcdt hM (ZInQ.Contrib.OneProof.Ms7Mx.E9.ncPrints hGD h51 milne h23 hlcd
            hloc hglob) ccl hsplitProved pins)) ℓ h hadm hcf F hFa hc x)
    (hε₀ : ∀ (ℓ : ℕ) (h : ℤ) (hadm : Adm ℓ) (hcf : CompanionFact (idxDataK D₀ kSel ℓ h).toRCData)
        (F : Family)
      (hFa : F.Admissible (idxDataK D₀ kSel ℓ h).toRCData.S (idxDataK D₀ kSel ℓ h).toRCData.kfin)
      (hc : CharOver serre cmj hadm.1 (idxDataK D₀ kSel ℓ h).toRCData.kfin F) (x : Addr F.b),
      (unusedAt F x).Nonempty → CoreUnitAt (coreFamily6_ofGapsMS71 (iwasawa := iwasawa) bcdt hM
          hGD h51 h23 hlcd hloc hglob ccl E σB
        (noChainProducer bcdt hM (ZInQ.Contrib.OneProof.Ms7Mx.E9.ncPrints hGD h51 milne h23 hlcd
            hloc hglob) ccl hsplitProved pins)) ℓ h hadm hcf F hFa hc x) :
    (∀ (ℓ : ℕ) (h : ℤ) (hadm : Adm ℓ) (hcf : CompanionFact (idxDataK D₀ kSel ℓ h).toRCData) (F :
        Family)
      (hFa : F.Admissible (idxDataK D₀ kSel ℓ h).toRCData.S (idxDataK D₀ kSel ℓ h).toRCData.kfin)
      (hc : CharOver serre cmj hadm.1 (idxDataK D₀ kSel ℓ h).toRCData.kfin F) (x : Addr F.b),
      CorePrimRegularAt (coreFamily6_ofGapsMS71 (iwasawa := iwasawa) bcdt hM hGD h51 h23 hlcd hloc
          hglob ccl (scaledE bcdt hM hGD h51 h23 hlcd hloc hglob ccl E (fun ℓ h hadm hcf F hFa hc
              x _ => PowerSeries.C (a ℓ h hadm hcf F hFa hc x))) σB
        (noChainProducer bcdt hM (ZInQ.Contrib.OneProof.Ms7Mx.E9.ncPrints hGD h51 milne h23 hlcd
            hloc hglob) ccl hsplitProved (scaledPins bcdt hM pins (fun ℓ h hadm hcf F hFa hc x _
                => PowerSeries.C (a ℓ h hadm hcf F hFa hc x))))) ℓ h hadm hcf F hFa hc x) ∧
    (∀ (ℓ : ℕ) (h : ℤ) (hadm : Adm ℓ) (hcf : CompanionFact (idxDataK D₀ kSel ℓ h).toRCData) (F :
        Family)
      (hFa : F.Admissible (idxDataK D₀ kSel ℓ h).toRCData.S (idxDataK D₀ kSel ℓ h).toRCData.kfin)
      (hc : CharOver serre cmj hadm.1 (idxDataK D₀ kSel ℓ h).toRCData.kfin F) (x : Addr F.b),
      (unusedAt F x).Nonempty → CoreUnitAt (coreFamily6_ofGapsMS71 (iwasawa := iwasawa) bcdt hM
          hGD h51 h23 hlcd hloc hglob ccl (scaledE bcdt hM hGD h51 h23 hlcd hloc hglob ccl E (fun
              ℓ h hadm hcf F hFa hc x _ => PowerSeries.C (a ℓ h hadm hcf F hFa hc x))) σB
        (noChainProducer bcdt hM (ZInQ.Contrib.OneProof.Ms7Mx.E9.ncPrints hGD h51 milne h23 hlcd
            hloc hglob) ccl hsplitProved (scaledPins bcdt hM pins (fun ℓ h hadm hcf F hFa hc x _
                => PowerSeries.C (a ℓ h hadm hcf F hFa hc x))))) ℓ h hadm hcf F hFa hc x) ∧
    (∀ (ℓ : ℕ) (h : ℤ) (hadm : Adm ℓ) (hcf : CompanionFact (idxDataK D₀ kSel ℓ h).toRCData) (F :
        Family)
      (hFa : F.Admissible (idxDataK D₀ kSel ℓ h).toRCData.S (idxDataK D₀ kSel ℓ h).toRCData.kfin)
      (hc : CharOver serre cmj hadm.1 (idxDataK D₀ kSel ℓ h).toRCData.kfin F) (x : Addr F.b),
      ∀ U U' : PowerSeries ℚ_[2], IsTExpansion ((coreFamily6_ofGapsMS71 (iwasawa := iwasawa) bcdt
          hM hGD h51 h23 hlcd hloc hglob ccl E σB
        (noChainProducer bcdt hM (ZInQ.Contrib.OneProof.Ms7Mx.E9.ncPrints hGD h51 milne h23 hlcd
            hloc hglob) ccl hsplitProved pins)).uP ℓ h hadm hcf F hFa hc x) U →
        IsTExpansion ((coreFamily6_ofGapsMS71 (iwasawa := iwasawa) bcdt hM hGD h51 h23 hlcd hloc
            hglob ccl (scaledE bcdt hM hGD h51 h23 hlcd hloc hglob ccl E (fun ℓ h hadm hcf F hFa
                hc x _ => PowerSeries.C (a ℓ h hadm hcf F hFa hc x))) σB
        (noChainProducer bcdt hM (ZInQ.Contrib.OneProof.Ms7Mx.E9.ncPrints hGD h51 milne h23 hlcd
            hloc hglob) ccl hsplitProved (scaledPins bcdt hM pins (fun ℓ h hadm hcf F hFa hc x _
                => PowerSeries.C (a ℓ h hadm hcf F hFa hc x))))).uP ℓ h hadm hcf F hFa hc x) U' →
        central U' = (a ℓ h hadm hcf F hFa hc x : ℚ_[2]) * central U) := by
  refine ⟨fun ℓ h hadm hcf F hFa hc x =>
      primRegularAt_of_scale _ (core_uP_scaled bcdt hM hGD h51 h23 hlcd hloc hglob ccl E σB pins a
          ℓ h hadm hcf F hFa hc x) (hP₀ ℓ h hadm hcf F hFa hc x),
    fun ℓ h hadm hcf F hFa hc x hU =>
      unitAt_of_scale _ (core_uP_scaled bcdt hM hGD h51 h23 hlcd hloc hglob ccl E σB pins a ℓ h
          hadm hcf F hFa hc x)
        (core_uT_scaled bcdt hM hGD h51 h23 hlcd hloc hglob ccl E σB pins a ℓ h hadm hcf F hFa hc
            x hU) (hε₀ ℓ h hadm hcf F hFa hc x hU),
    fun ℓ h hadm hcf F hFa hc x U U' hU hU' => ?_⟩
  rw [central_of_scale _ (core_uP_scaled bcdt hM hGD h51 h23 hlcd hloc hglob ccl E σB pins a ℓ h
      hadm hcf F hFa hc x) hU hU', PowerSeries.constantCoeff_C]

/-- **The relative statement for a target** (PROVED): if at every address the base central value
`w₀(x)` is nonzero and `v₂(w₀(x)) ≤ v₂(c*(x))` (for `c*(x) ≠ 0`), some scaling of the base pins
and retention chains by elements of `ℤ₂` gives a core family with regularity at `t = 0`, the unit
identity, and central value `c*(x)` at every address. The valuation condition is the integrality of
the central coordinate against the minimal one: the coordinate at the centre is an integral
multiple of the minimal one, `λ₁ = 1` (tex 3940–3985, 4041–4080). -/
theorem relative_target (pins : ∀ (ℓ : ℕ) (h : ℤ) (hadm : Adm ℓ) (hcf : CompanionFact (idxDataK D₀
    kSel ℓ h).toRCData) (F : Family)
      (hFa : F.Admissible (idxDataK D₀ kSel ℓ h).toRCData.S (idxDataK D₀ kSel ℓ h).toRCData.kfin)
      (hc : CharOver serre cmj hadm.1 (idxDataK D₀ kSel ℓ h).toRCData.kfin F) (x : Addr F.b)
      (h0 : unusedAt F x = ∅),
      letI := pkg2_elliptic hadm.1
      ∀ s, StartPin0 (noChainPresOf (coreNCI bcdt hM ℓ h hadm hcf F hFa hc x h0)) s) (c : ∀ (ℓ :
          ℕ) (h : ℤ) (hadm : Adm ℓ) (_ : CompanionFact (idxDataK D₀ kSel ℓ h).toRCData) (F :
              Family)
      (_ : F.Admissible (idxDataK D₀ kSel ℓ h).toRCData.S (idxDataK D₀ kSel ℓ h).toRCData.kfin)
      (_ : CharOver serre cmj hadm.1 (idxDataK D₀ kSel ℓ h).toRCData.kfin F) (_ : Addr F.b), ℚ_[2])
    (hP₀ : ∀ (ℓ : ℕ) (h : ℤ) (hadm : Adm ℓ) (hcf : CompanionFact (idxDataK D₀ kSel ℓ h).toRCData)
        (F : Family)
      (hFa : F.Admissible (idxDataK D₀ kSel ℓ h).toRCData.S (idxDataK D₀ kSel ℓ h).toRCData.kfin)
      (hc : CharOver serre cmj hadm.1 (idxDataK D₀ kSel ℓ h).toRCData.kfin F) (x : Addr F.b),
      CorePrimRegularAt (coreFamily6_ofGapsMS71 (iwasawa := iwasawa) bcdt hM hGD h51 h23 hlcd hloc
          hglob ccl E σB
        (noChainProducer bcdt hM (ZInQ.Contrib.OneProof.Ms7Mx.E9.ncPrints hGD h51 milne h23 hlcd
            hloc hglob) ccl hsplitProved pins)) ℓ h hadm hcf F hFa hc x)
    (hε₀ : ∀ (ℓ : ℕ) (h : ℤ) (hadm : Adm ℓ) (hcf : CompanionFact (idxDataK D₀ kSel ℓ h).toRCData)
        (F : Family)
      (hFa : F.Admissible (idxDataK D₀ kSel ℓ h).toRCData.S (idxDataK D₀ kSel ℓ h).toRCData.kfin)
      (hc : CharOver serre cmj hadm.1 (idxDataK D₀ kSel ℓ h).toRCData.kfin F) (x : Addr F.b),
      (unusedAt F x).Nonempty → CoreUnitAt (coreFamily6_ofGapsMS71 (iwasawa := iwasawa) bcdt hM
          hGD h51 h23 hlcd hloc hglob ccl E σB
        (noChainProducer bcdt hM (ZInQ.Contrib.OneProof.Ms7Mx.E9.ncPrints hGD h51 milne h23 hlcd
            hloc hglob) ccl hsplitProved pins)) ℓ h hadm hcf F hFa hc x)
    (hw : ∀ (ℓ : ℕ) (h : ℤ) (hadm : Adm ℓ) (hcf : CompanionFact (idxDataK D₀ kSel ℓ h).toRCData)
        (F : Family)
      (hFa : F.Admissible (idxDataK D₀ kSel ℓ h).toRCData.S (idxDataK D₀ kSel ℓ h).toRCData.kfin)
      (hc : CharOver serre cmj hadm.1 (idxDataK D₀ kSel ℓ h).toRCData.kfin F) (x : Addr F.b),
      ∀ U : PowerSeries ℚ_[2], IsTExpansion ((coreFamily6_ofGapsMS71 (iwasawa := iwasawa) bcdt hM
          hGD h51 h23 hlcd hloc hglob ccl E σB
        (noChainProducer bcdt hM (ZInQ.Contrib.OneProof.Ms7Mx.E9.ncPrints hGD h51 milne h23 hlcd
            hloc hglob) ccl hsplitProved pins)).uP ℓ h hadm hcf F hFa hc x) U →
        central U ≠ 0 ∧
          (c ℓ h hadm hcf F hFa hc x ≠ 0 →
            (central U).valuation ≤ (c ℓ h hadm hcf F hFa hc x).valuation)) :
    ∃ a : ∀ (ℓ : ℕ) (h : ℤ) (hadm : Adm ℓ) (_ : CompanionFact (idxDataK D₀ kSel ℓ h).toRCData)
        (F : Family)
      (_ : F.Admissible (idxDataK D₀ kSel ℓ h).toRCData.S (idxDataK D₀ kSel ℓ h).toRCData.kfin)
      (_ : CharOver serre cmj hadm.1 (idxDataK D₀ kSel ℓ h).toRCData.kfin F) (_ : Addr F.b), ℤ_[2],
    (∀ (ℓ : ℕ) (h : ℤ) (hadm : Adm ℓ) (hcf : CompanionFact (idxDataK D₀ kSel ℓ h).toRCData) (F :
        Family)
      (hFa : F.Admissible (idxDataK D₀ kSel ℓ h).toRCData.S (idxDataK D₀ kSel ℓ h).toRCData.kfin)
      (hc : CharOver serre cmj hadm.1 (idxDataK D₀ kSel ℓ h).toRCData.kfin F) (x : Addr F.b),
      CorePrimRegularAt (coreFamily6_ofGapsMS71 (iwasawa := iwasawa) bcdt hM hGD h51 h23 hlcd hloc
          hglob ccl (scaledE bcdt hM hGD h51 h23 hlcd hloc hglob ccl E (fun ℓ h hadm hcf F hFa hc
              x _ => PowerSeries.C (a ℓ h hadm hcf F hFa hc x))) σB
        (noChainProducer bcdt hM (ZInQ.Contrib.OneProof.Ms7Mx.E9.ncPrints hGD h51 milne h23 hlcd
            hloc hglob) ccl hsplitProved (scaledPins bcdt hM pins (fun ℓ h hadm hcf F hFa hc x _
                => PowerSeries.C (a ℓ h hadm hcf F hFa hc x))))) ℓ h hadm hcf F hFa hc x) ∧
    (∀ (ℓ : ℕ) (h : ℤ) (hadm : Adm ℓ) (hcf : CompanionFact (idxDataK D₀ kSel ℓ h).toRCData) (F :
        Family)
      (hFa : F.Admissible (idxDataK D₀ kSel ℓ h).toRCData.S (idxDataK D₀ kSel ℓ h).toRCData.kfin)
      (hc : CharOver serre cmj hadm.1 (idxDataK D₀ kSel ℓ h).toRCData.kfin F) (x : Addr F.b),
      (unusedAt F x).Nonempty → CoreUnitAt (coreFamily6_ofGapsMS71 (iwasawa := iwasawa) bcdt hM
          hGD h51 h23 hlcd hloc hglob ccl (scaledE bcdt hM hGD h51 h23 hlcd hloc hglob ccl E (fun
              ℓ h hadm hcf F hFa hc x _ => PowerSeries.C (a ℓ h hadm hcf F hFa hc x))) σB
        (noChainProducer bcdt hM (ZInQ.Contrib.OneProof.Ms7Mx.E9.ncPrints hGD h51 milne h23 hlcd
            hloc hglob) ccl hsplitProved (scaledPins bcdt hM pins (fun ℓ h hadm hcf F hFa hc x _
                => PowerSeries.C (a ℓ h hadm hcf F hFa hc x))))) ℓ h hadm hcf F hFa hc x) ∧
    (∀ (ℓ : ℕ) (h : ℤ) (hadm : Adm ℓ) (hcf : CompanionFact (idxDataK D₀ kSel ℓ h).toRCData) (F :
        Family)
      (hFa : F.Admissible (idxDataK D₀ kSel ℓ h).toRCData.S (idxDataK D₀ kSel ℓ h).toRCData.kfin)
      (hc : CharOver serre cmj hadm.1 (idxDataK D₀ kSel ℓ h).toRCData.kfin F) (x : Addr F.b),
      ∀ U' : PowerSeries ℚ_[2], IsTExpansion ((coreFamily6_ofGapsMS71 (iwasawa := iwasawa) bcdt hM
          hGD h51 h23 hlcd hloc hglob ccl (scaledE bcdt hM hGD h51 h23 hlcd hloc hglob ccl E (fun
              ℓ h hadm hcf F hFa hc x _ => PowerSeries.C (a ℓ h hadm hcf F hFa hc x))) σB
        (noChainProducer bcdt hM (ZInQ.Contrib.OneProof.Ms7Mx.E9.ncPrints hGD h51 milne h23 hlcd
            hloc hglob) ccl hsplitProved (scaledPins bcdt hM pins (fun ℓ h hadm hcf F hFa hc x _
                => PowerSeries.C (a ℓ h hadm hcf F hFa hc x))))).uP ℓ h hadm hcf F hFa hc x) U' →
                    central U' = c ℓ h hadm hcf F hFa hc x) := by
  classical
  let a : ∀ (ℓ : ℕ) (h : ℤ) (hadm : Adm ℓ) (hcf : CompanionFact (idxDataK D₀ kSel ℓ h).toRCData)
      (F : Family)
      (hFa : F.Admissible (idxDataK D₀ kSel ℓ h).toRCData.S (idxDataK D₀ kSel ℓ h).toRCData.kfin)
      (hc : CharOver serre cmj hadm.1 (idxDataK D₀ kSel ℓ h).toRCData.kfin F) (x : Addr F.b),
          ℤ_[2] := fun ℓ h hadm hcf F hFa hc x =>
    ⟨c ℓ h hadm hcf F hFa hc x / central (Classical.choose (hP₀ ℓ h hadm hcf F hFa hc x)),
      by
        have hw' := hw ℓ h hadm hcf F hFa hc x _ (Classical.choose_spec (hP₀ ℓ h hadm hcf F hFa hc
            x))
        show ‖_ / _‖ ≤ 1
        rw [norm_div]
        exact div_le_one_of_le₀ (norm_le_of_valuation_le hw'.1 hw'.2) (norm_nonneg _)⟩
  obtain ⟨h1, h2, h3⟩ := relative_scaled bcdt hM hGD h51 h23 hlcd hloc hglob ccl E σB pins a hP₀ hε₀
  refine ⟨a, h1, h2, fun ℓ h hadm hcf F hFa hc x U' hU' => ?_⟩
  have hw' := hw ℓ h hadm hcf F hFa hc x _ (Classical.choose_spec (hP₀ ℓ h hadm hcf F hFa hc x))
  rw [h3 ℓ h hadm hcf F hFa hc x _ U' (Classical.choose_spec (hP₀ ℓ h hadm hcf F hFa hc x)) hU']
  exact div_mul_cancel₀ _ hw'.1

end ZInQ.Contrib.OneProof.Ms7Mx.E9.Joint
