import ZInQKernel.Contrib.OneProof.Ms7Mx.SlotView.View
import ZInQKernel.Contrib.OneProof.Ms7E2.Inputs

/-!
# The exact switching inputs over the slot with the view

Manuscript `diophantine_zq.tex`, tex 4150 (no chain when `U_x = ∅`), 4391–4406, Proposition
`ex:limits-uniform-lower-bound` (tex 4976–5194).

The slot inputs of `Ms7E2.Inputs` over `AddrSlotV`. The chain branch is main's
(`Ms7E2.SwitchInputsAt`); the no-chain branch is the switching chains of the view, started at the
start stage of a representative (`NoChainSwitchLeavesV`).

* `NoChainSwitchGapV` (definition, Prop), `noChainGapV_of_zero` (PROVED);
* `SlotInputsV` (definition, Prop), `slotInputs_of_leavesV`, `slotInputsV_noChain_iff` (PROVED);
* `SwitchInputsEV`, `SwitchLeavesEV` (definitions, Prop) over the package with views,
  `primRegularityInputsHPK_of_switchLeavesEV` (PROVED).

Provenance (c).
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms7Mx.SlotView

open NumberField IsDedekindDomain
open ZInQ.Manuscript ZInQ.Manuscript.RC ZInQ.Manuscript.RC.Wiring ZInQ.Manuscript.RC.Uniform
open ZInQ.Contrib.CloudB3RC53
open ZInQ.Contrib.OneProof.GenuineSelmer
open ZInQ.Contrib.OneProof.Ms2Switches ZInQ.Contrib.OneProof.Ms3Switches
open ZInQ.Contrib.OneProof.MsProp96 (RegularAt mem_lambdaHalf_iff_regularAt)
open ZInQ.Contrib.OneProof.Ms5Final.EmptyChain
open ZInQ.Contrib.OneProof.Ms6Final.EmptyChain
open ZInQ.Manuscript.RC.Limits (MilneADT_I_2_8)
open ZInQ.Manuscript.RC.Local (IwasawaGenerators)

section Address

variable {ℓ : ℕ} [(Ecurve ℓ).IsElliptic] {C : TateCoef (Ecurve ℓ)} {D : RCData ℓ} {F : Family}
  {x : Addr F.b} {Ψ : GenuineFamilyMovingCharacter C.K ℓ F.Q} {U : Ultrafilter ℕ}
  {hU : (U : Filter ℕ) ≤ Filter.cofinite} {h28 : MilneADT_I_2_8} {hI : IwasawaGenerators}

/-- **The no-chain switching gap at the view** (tex 4150, 4391–4406, 4976–5194; as
`Ms7E2.NoChainSwitchGap`): the switching chains of the view, at the start stage of a
representative. Definition. -/
def NoChainSwitchGapV (V : View C D F x U hU) : Prop :=
  NoChainSwitchLeavesV V

/-- **The slot inputs with the view** (as `Ms7E2.SlotInputs`): main's exact per-address inputs at
a chain, the view's gap at a no-chain address. Definition. -/
def SlotInputsV : AddrSlotV C D F x Ψ U hU h28 hI → Prop
  | .chain A _ => Ms7E2.SwitchInputsAt A false
  | .noChain V => NoChainSwitchGapV V

/-- The switching leaf of a slot supplies its inputs (as `Ms7E2.slotInputs_of_leaves`). PROVED. -/
theorem slotInputs_of_leavesV (B : AddrSlotV C D F x Ψ U hU h28 hI) (I : B.SwitchLeaves) :
    SlotInputsV B := by
  cases B with
  | chain A hn => exact Ms7E2.switchInputsAt_of_leaves A I
  | noChain V => exact I

/-- At a no-chain view the inputs are definitionally the view's switching chains. PROVED. -/
theorem slotInputsV_noChain_iff (V : View C D F x U hU) :
    SlotInputsV (AddrSlotV.noChain V : AddrSlotV C D F x Ψ U hU h28 hI) ↔
      NoChainSwitchLeavesV V := Iff.rfl

/-- Non-vacuity at a zero coordinate of the view is a logical check only. PROVED. -/
theorem noChainGapV_of_zero (V : View C D F x U hU) (hz : V.uPrim = 0) :
    NoChainSwitchGapV V := by
  intro P _ hP h2
  obtain ⟨lamP, h⟩ := V.start.hrep P hP h2
  exact ⟨lamP, h, fun hne => absurd ((V.start.uprim_eq_rep (σV V.m0 V.m1 V.m2) P h).trans hz) hne⟩

end Address

section Package

variable {ℓ : ℕ} [(Ecurve ℓ).IsElliptic] {W : WData ℓ}

/-- **The named switching inputs over the package with views** (as `Ms7E2.SwitchInputsE`).
Definition. -/
def SwitchInputsEV (pkg : GenuineSelmerPackageV W) : Prop :=
  ∀ Co Ce : ℤ, ∀ F : Family, ∀ hF : W.toRCData.FinalFamilyAt Co Ce F, ∀ x : Addr F.b,
    SlotInputsV ((pkg.fam Co Ce F hF).addr x)

/-- **The switching leaves over the package with views** (as `Ms6Final.EmptyChain.SwitchLeavesE`).
Definition. -/
def SwitchLeavesEV (pkg : GenuineSelmerPackageV W) : Prop :=
  ∀ Co Ce : ℤ, ∀ F : Family, ∀ hF : W.toRCData.FinalFamilyAt Co Ce F, ∀ x : Addr F.b,
    ((pkg.fam Co Ce F hF).addr x).SwitchLeaves

/-- **The package regularity leaf from the switching leaves with views** (tex 4976–5194; the
normal-domain intersection at every height-one prime `𝔭 ≠ (2)`). PROVED. -/
theorem primRegularityInputsHPK_of_switchLeavesEV (pkg : GenuineSelmerPackageV W)
    (I : SwitchLeavesEV pkg) : PrimRegularityInputsHPK W.toRCData :=
  (PrimRegular.primRegularityInputsHPK_iff W.toRCData).mpr fun Co Ce F hF x =>
    inLamHalf_of_isTExpansion ((pkg.fam Co Ce F hF).addr x).uPrim_isTExpansion
      ((mem_lambdaHalf_iff_regularAt _).mpr fun P _ hP h2 =>
        ((pkg.fam Co Ce F hF).addr x).regularAt (I Co Ce F hF x) P hP h2)

end Package

end ZInQ.Contrib.OneProof.Ms7Mx.SlotView
