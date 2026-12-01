import ZInQKernel.Contrib.OneProof.Ms76Sat.ZeroCoords

/-!
# Satisfiability, editions MS7.5/7.6: the coordinates of the core family at `Gs′` vanish

At every address, the core family `Ms76Sat.coreFamilyGs` has limit coordinates `u′ = ũ = 0`:

* at an address with no unused prime, the zero no-chain model (`noChainCoreOfAdmissible_uP/uT`);
* at an address with an unused prime, the step data have the zero retention chain
  `zeroRetentionChain`, so the functional of `C_∅` and the relaxed functionals are `0`
  (`pairedFun` at the zero trace); hence the primitive coordinate (`StageChainsS.limV … 0`) and
  the retained end coordinate (`retainedEndCoord`) vanish.

Consequently the regularity `Ms7E6.CorePrimRegularAt` (t-expansion `0`) and the unit identity
`Ms7E6.CoreUnitAt` (`ε = 1`) hold at every address of `coreFamilyGs`, **jointly**:

* `StageChainsS.limV_zero_of_lam`, `StageChainsS.retainedEnd_zero_of_lamR` (PROVED, generic);
* `st0Of_zero_lam`, `lamROf_zero` (PROVED): the zero retention chain has zero functionals;
* **`coreFamilyGs_uP`**, **`coreFamilyGs_uT`** (PROVED): `u′ = ũ = 0` at every address;
* **`coreFamilyGs_primRegular`**, **`coreFamilyGs_unit`** (PROVED).

Kinds: PROVED.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms76Sat

open NumberField IsDedekindDomain
open Filter ZInQ ZInQ.Manuscript ZInQ.Manuscript.RC ZInQ.Manuscript.RC.Wiring ZInQ.Contrib.CloudB3RC53
open ZInQ.Manuscript.RC.TateWiring ZInQ.Contrib.CloudB3E1RingClass
open ZInQ.Manuscript.RC.SelmerComplex ZInQ.Contrib.CloudB3RC53.RankCounts
open ZInQ.Manuscript.RC.PrintsArith (SerreThm3 CMjInteger)
open ZInQ.Contrib.CloudB3RC53.CST (newformLevel)
open ZInQ.Contrib.OneProof.GenuineSelmer ZInQ.Contrib.OneProof.GenuineSelmerW
open ZInQ.Contrib.OneProof.CommonCoordinateLeaf
open ZInQ.Contrib.OneProof.Ms2Final ZInQ.Contrib.OneProof.Ms4Address ZInQ.Contrib.OneProof.Ms4Final
open ZInQ.Contrib.OneProof.MsFinalGlue ZInQ.Contrib.OneProof.MsRetarget
open ZInQ.Contrib.OneProof.Ms3Interface ZInQ.Contrib.OneProof.Ms4Repair
open ZInQ.Manuscript.RC.Wiring.KernelFields
open ZInQ.Manuscript.RC.Limits (MilneADT_I_2_8 MilneADT_I_2_3_trivial)
open ZInQ.Manuscript.RC.Local (IwasawaGenerators GenuineCochainsInjective)
open ZInQ.Contrib.RC53Assist.ResidualBounds (MilneLocalDimensionTwo)
open ZInQ.Contrib.RC53Assist.InnerLimitArith (MilneLocalFiniteness MilneGlobalFiniteness)
open ZInQ.Contrib.OneProof.Ms6Final.EmptyChain
open ZInQ.Contrib.OneProof.Ms7E10
open ZInQ.Contrib.CloudB3RC53.CommonCoordinate (pairedFun)
open scoped PowerSeries.WithPiTopology

attribute [local instance] TopRep.distribMulAction TopRep.smulCommClass

section Chains

variable {ℓ : ℕ} [(Ecurve ℓ).IsElliptic] {C : TateCoef (Ecurve ℓ)} {D : RCData ℓ}
  {Fam : Family} {x : Addr Fam.b} {Ψ : FamilyMovingCharacter C.K ℓ Fam.Q}
  {P : StagedPresentation C D Fam x Ψ} [∀ s, DecidableEq (Places C.K (P.S₀ s))]
  {h28 : MilneADT_I_2_8} {hI : IwasawaGenerators} {hInj : GenuineCochainsInjective}
  {G : Set ℕ} {HC : ∀ s, s ∈ G → StageClassesAtS P s}

/-- **The primitive coordinate of stage chains with zero functional of `C_∅` is `0`.** PROVED. -/
theorem StageChainsS.limV_zero_of_lam (Q : StageChainsS P h28 hI hInj G HC) {U : Ultrafilter ℕ}
    (hU : (U : Filter ℕ) ≤ Filter.cofinite) (hG : ∀ᶠ s in (U : Filter ℕ), s ∈ G)
    (h0 : ∀ s (h : s ∈ G), (Q.gs s h).st0.lam = 0) : Q.limV U hU hG 0 = 0 := by
  unfold StageChainsS.limV
  exact chainV_zero_of_lP0 _ _
    (fracChain_lP0_eq_zero _ hU (stageMatsOn_lP0_mem G _ Q.bw Q.μ h0))

/-- **The retained end coordinate of stage chains with zero relaxed functionals is `0`.**
PROVED. -/
theorem StageChainsS.retainedEnd_zero_of_lamR (Q : StageChainsS P h28 hI hInj G HC)
    {B0 B1 B2 B3 : Type} [Fintype B0] [Fintype B1] [Fintype B2] [Fintype B3] [DecidableEq B0]
    [DecidableEq B1] [DecidableEq B2] [DecidableEq B3]
    (RM : ∀ s, s ∈ G → RetainedModel (stagedCx P s (chainT P.pidx P.ps.length)) B0 B1 B2 B3)
    {U : Ultrafilter ℕ} (hU : (U : Filter ℕ) ≤ Filter.cofinite) (hG : ∀ᶠ s in (U : Filter ℕ), s ∈ G)
    (f : FrobSeq LamI) (hs) (σB : (B0 ⊕ Unit) ⊕ B2 ≃ B1 ⊕ B3 ⊕ Unit)
    (h0 : ∀ s (h : s ∈ G) i, i < P.ps.length → (Q.gs s h).lamR i = 0) (hn : 0 < P.ps.length) :
    retainedEndCoord G (fun s h => GenuineStageSteps.toChainM h28 hI hInj (Q.gs s h)) RM Q.bw Q.μ
      hU hG f hs σB = 0 :=
  retainedEndCoord_eq_zero G _ Q.bw Q.μ RM hU hG f hs σB h0 hn

omit [∀ s, DecidableEq (Places C.K (P.S₀ s))] in
/-- The functional of `C_∅` in the step data of the zero retention chain is `0`. PROVED. -/
theorem st0Of_zero_lam (M : EmptyModels P G) (hcl : ProviderClosed P G HC) (hne : 0 < P.ps.length)
    (s : ℕ) (h : s ∈ G) :
    (st0Of (⟨M, zeroRetentionChain P G, hcl⟩ : StepGap P G HC) hne s h).lam = 0 := by
  show pairedFun _ ((zeroRetentionChain P G).R s h 0 hne).tr _ = 0
  rw [zeroRetentionChain_tr]
  exact LinearMap.zero_comp _

omit [∀ s, DecidableEq (Places C.K (P.S₀ s))] in
/-- The relaxed functionals of the zero retention chain are `0`. PROVED. -/
theorem lamROf_zero (s : ℕ) (h : s ∈ G) (i : ℕ) : lamROf (zeroRetentionChain P G) s h i = 0 := by
  unfold lamROf
  split
  · rw [zeroRetentionChain_tr]
    exact LinearMap.zero_comp _
  · rfl

end Chains

section Producer

variable {D₀ : ∀ ℓ : ℕ, ℤ → WData ℓ} {kSel : ℕ → ℤ → ℤ} {serre : SerreThm3} {cmj : CMjInteger}
variable (milne : MilneADT_I_2_8) (iwasawa : IwasawaGenerators)
  (h410 : MilneADT_I_4_10_totallyComplex) (h51 : MilneADT_I_5_1_totallyComplex)
  (h23 : MilneADT_I_2_3_trivial) (hlcd : MilneLocalDimensionTwo)
  (hloc : MilneLocalFiniteness) (hglob : MilneGlobalFiniteness)
  (hS2N : ∀ (ℓ : ℕ) (h : ℤ), Adm ℓ → ∀ p : ℕ, p.Prime → p ∣ 2 * newformLevel (Ecurve ℓ) →
    p ∈ (idxDataK D₀ kSel ℓ h).toRCData.S)
  (hN : ∀ ℓ : ℕ, Adm ℓ → ∀ q : ℕ, q.Prime → q ∣ 3 * ℓ → q ∣ 2 * newformLevel (Ecurve ℓ))
  (ccl : ∀ (ℓ : ℕ) (h : ℤ) (hadm : Adm ℓ), CCLData (coreCoefK D₀ kSel ℓ h hadm.1))
  (hconj : ∀ (ℓ : ℕ) (h : ℤ) (hadm : Adm ℓ) (F : Family)
    (hc : CharOver serre cmj hadm.1 (idxDataK D₀ kSel ℓ h).toRCData.kfin F),
    MovingConjInversion (coreCharK hc))

/-- **The primitive coordinate of the core family at `Gs′` is `0` at every address.** PROVED. -/
theorem coreFamilyGs_uP (ℓ : ℕ) (h : ℤ) (hadm : Adm ℓ)
    (hcf : CompanionFact (idxDataK D₀ kSel ℓ h).toRCData) (F : Family)
    (hFa : F.Admissible (idxDataK D₀ kSel ℓ h).toRCData.S (idxDataK D₀ kSel ℓ h).toRCData.kfin)
    (hc : CharOver serre cmj hadm.1 (idxDataK D₀ kSel ℓ h).toRCData.kfin F) (x : Addr F.b) :
    (coreFamilyGs milne iwasawa h410 h51 h23 hlcd hloc hglob hS2N hN ccl hconj).uP ℓ h hadm hcf F
      hFa hc x = 0 := by
  have := pkg2_elliptic hadm.1
  unfold CoreFamily6.uP coreFamilyGs
  by_cases hU : (unusedAt F x).Nonempty
  · rw [dite_eq_left_of_eq_true (eq_true hU)]
    classical
    unfold CoreSlot.uP AddrCore.uPrimLim
    exact StageChainsS.limV_zero_of_lam _ _ _ (fun s hs => st0Of_zero_lam _ _ _ s hs)
  · rw [dite_eq_right_of_eq_false (eq_false hU)]
    exact noChainCoreOfAdmissible_uP _ _ _ _

/-- **The corrected coordinate of the core family at `Gs′` is `0` at every address.** PROVED. -/
theorem coreFamilyGs_uT (ℓ : ℕ) (h : ℤ) (hadm : Adm ℓ)
    (hcf : CompanionFact (idxDataK D₀ kSel ℓ h).toRCData) (F : Family)
    (hFa : F.Admissible (idxDataK D₀ kSel ℓ h).toRCData.S (idxDataK D₀ kSel ℓ h).toRCData.kfin)
    (hc : CharOver serre cmj hadm.1 (idxDataK D₀ kSel ℓ h).toRCData.kfin F) (x : Addr F.b) :
    (coreFamilyGs milne iwasawa h410 h51 h23 hlcd hloc hglob hS2N hN ccl hconj).uT ℓ h hadm hcf F
      hFa hc x = 0 := by
  have := pkg2_elliptic hadm.1
  unfold CoreFamily6.uT coreFamilyGs
  by_cases hU : (unusedAt F x).Nonempty
  · rw [dite_eq_left_of_eq_true (eq_true hU)]
    classical
    unfold CoreSlot.uT AddrCore.uTildeLim
    dsimp only
    have hpos := ZInQ.Contrib.OneProof.Ms7E10.stagedPresentationOf_ps_pos
      (corePIK hcf (hS2N ℓ h hadm) (hN ℓ hadm) hFa hc hU (hconj ℓ h hadm F hc))
    split
    · exact absurd ‹_› (List.ne_nil_of_length_pos hpos)
    unfold AddrCore.uRetLim
    exact mul_eq_zero_of_right _ (StageChainsS.retainedEnd_zero_of_lamR _ _ _ _ _ _ _
      (fun s hs i _ => lamROf_zero s hs i) hpos)
  · rw [dite_eq_right_of_eq_false (eq_false hU)]
    exact noChainCoreOfAdmissible_uT _ _ _ _

end Producer

section Final

variable {D₀ : ∀ ℓ : ℕ, ℤ → WData ℓ} {C₀ : ZInQ.Contrib.OneProof.Ms6Final.CNG}
  {T : ℕ → ℤ → Finset ℕ} {serre : SerreThm3} {milne : MilneADT_I_2_8}
  {iwasawa : IwasawaGenerators} (Lv : ZInQ.Manuscript.RC.GenusData.GenusLeaves)

/-- **Regularity at `t = 0` at a core family whose primitive coordinates vanish** (the
t-expansion `0`). PROVED. -/
theorem primRegularFinal_of_uP_zero
    (core : CoreFamily6 D₀ (ZInQ.Contrib.OneProof.Ms6Final.kSelectionG C₀ T) serre Lv.cmJ milne
      iwasawa) (Θ)
    (h0 : ∀ ℓ h hadm hcf F hFa hc x, core.uP ℓ h hadm hcf F hFa hc x = 0) :
    ZInQ.Contrib.OneProof.Ms7E6.PrimRegularFinal Lv core Θ :=
  fun ℓ h _ hadm hcf _ _ _ _ F _ hFa hc x => ⟨0, by
    show IsTExpansion (core.uP ℓ h hadm hcf F hFa hc x) 0
    rw [h0]
    exact isTExpansion_zero⟩

/-- **The unit identity at a core family whose coordinates vanish** (`ε = 1`). PROVED. -/
theorem unitFinal_of_zero
    (core : CoreFamily6 D₀ (ZInQ.Contrib.OneProof.Ms6Final.kSelectionG C₀ T) serre Lv.cmJ milne
      iwasawa) (Θ)
    (h0 : ∀ ℓ h hadm hcf F hFa hc x, core.uP ℓ h hadm hcf F hFa hc x = 0)
    (h1 : ∀ ℓ h hadm hcf F hFa hc x, core.uT ℓ h hadm hcf F hFa hc x = 0) :
    ZInQ.Contrib.OneProof.Ms7E6.UnitFinal Lv core Θ :=
  fun ℓ h _ hadm hcf _ _ _ _ F _ hFa hc x _ => ⟨1, by
    show core.uT ℓ h hadm hcf F hFa hc x = _ * core.uP ℓ h hadm hcf F hFa hc x
    rw [h0, h1, mul_zero]⟩

end Final

end ZInQ.Contrib.OneProof.Ms76Sat
