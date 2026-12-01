import ZInQKernel.Contrib.OneProof.Ms7E2.SelectedNq

/-!
# Generic regularity from selected switching diagrams

At each needed prime the source supplies a selected nonquadratic process or a
selected quadratic built chain with its stage ties and sign links. The source
statement is M/I, 4976–5194; arithmetic construction is still open. This adapter
never asserts the stronger universal old `SwitchLeavesAt` / `NqLeaves` input.

The no-chain case retains its explicit padless-source interface gap. No zero,
constant, or unrelated model is used to supply arithmetic data.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms7E2

open NumberField IsDedekindDomain
open ZInQ.Manuscript ZInQ.Manuscript.RC ZInQ.Manuscript.RC.Wiring
open ZInQ.Manuscript.RC.Uniform
open ZInQ.Contrib.CloudB3RC53
open ZInQ.Contrib.OneProof.GenuineSelmer
open ZInQ.Contrib.OneProof.Ms2Switches ZInQ.Contrib.OneProof.Ms3Switches
open ZInQ.Contrib.OneProof.MsProp96 (actualStartStage RegularAt
  regularAt_uPrimG_of_eq_zero regularAt_uPrimG_of_fiberDim_one
  mem_lambdaHalf_iff_regularAt)
open ZInQ.Contrib.OneProof.Ms5Final.EmptyChain
open ZInQ.Contrib.OneProof.Ms6Final.EmptyChain

section Address

variable {ℓ : ℕ} [(Ecurve ℓ).IsElliptic] {C : TateCoef (Ecurve ℓ)}
  {D : RCData ℓ} {F : Family} {x : Addr F.b}
  {Ψ : GenuineFamilyMovingCharacter C.K ℓ F.Q} {U : Ultrafilter ℕ}
  {hU : (U : Filter ℕ) ≤ Filter.cofinite}
  {h28 : ZInQ.Manuscript.RC.Limits.MilneADT_I_2_8}
  {hI : ZInQ.Manuscript.RC.Local.IwasawaGenerators}

/-- Exact M/I selected source over an address, tex 4976–5194. The quadratic
branch carries the selected built models, retained stage tie, sign dimensions,
old/new sign links and detection clauses. Their arithmetic source is not proved
here. There is no quantifier over all possible local comparison maps. -/
def ChosenSwitchAt (A : AddressPackage C D F x Ψ U hU h28 hI) : Prop :=
  ∀ (P : Ideal Lambda) [P.IsPrime] (hP : P.height = 1), P ≠ Ideal.span {2} →
    ∀ hne : A.uPrimG ≠ 0,
      (actualStartStage A P hP hne).fiberDim (resAt P) ≠ 1 →
        ChosenNqSource (A := A) (P := P) (hP := hP) (T := chainSupp A false) (hne := hne) ∨
          Nonempty (BuiltQChain P hP (actualStartStage A P hP hne)
            (fun B => Nonempty (StageDataAt A (chainSupp A false) B.U B.Dst)))

/-- Zero is a logical boundary case, not a chosen arithmetic coordinate. -/
theorem chosenSwitchAt_of_zero (A : AddressPackage C D F x Ψ U hU h28 hI)
    (hz : A.uPrimG = 0) : ChosenSwitchAt A := by
  intro P _ hP h2 hne
  exact False.elim (hne hz)

/-- The selected source proves regularity at the actual coordinate. -/
theorem chosen_address_regularAt (A : AddressPackage C D F x Ψ U hU h28 hI)
    (I : ChosenSwitchAt A) (P : Ideal Lambda) [P.IsPrime]
    (hP : P.height = 1) (h2 : P ≠ Ideal.span {2}) : RegularAt P A.uPrimG := by
  by_cases hz : A.uPrimG = 0
  · exact regularAt_uPrimG_of_eq_zero A P hz
  · by_cases h1 : (actualStartStage A P hP hz).fiberDim (resAt P) = 1
    · exact regularAt_uPrimG_of_fiberDim_one A P hP hz h1
    · rcases I P hP h2 hz h1 with hI | hQ
      · exact chosenNq_regularAt hI
      · let Q := Classical.choice hQ
        have h := (Q.toQChain P hP).regularAt hP h2
        rwa [ZInQ.Contrib.OneProof.MsProp96.actualStartStage_u] at h

/-- The no-chain source remains unfilled: it must come from the specified
padless derivative Selmer models. The old output interface is preserved, not
filled by a toy chain. M/I, 4150, 4391–4406, 4976–5194. -/
def ChosenSlotSource : AddrSlot C D F x Ψ U hU h28 hI → Prop
  | .chain A _ => ChosenSwitchAt A
  | .noChain N => NoChainSwitchGap N

/-- The selected source proves regularity of either slot. -/
theorem chosen_slot_regularAt (B : AddrSlot C D F x Ψ U hU h28 hI)
    (I : ChosenSlotSource B) (P : Ideal Lambda) [P.IsPrime]
    (hP : P.height = 1) (h2 : P ≠ Ideal.span {2}) : RegularAt P B.uPrim := by
  cases B with
  | chain A hn => exact chosen_address_regularAt A I P hP h2
  | noChain N => exact slot_regularAt (AddrSlot.noChain N) I P hP h2

/-- The normal-domain intersection gives membership in Lambda[1/2]. -/
theorem chosen_slot_uPrim_mem (B : AddrSlot C D F x Ψ U hU h28 hI)
    (I : ChosenSlotSource B) : B.uPrim ∈ lambdaHalfToFrac.range :=
  (mem_lambdaHalf_iff_regularAt _).mpr fun P _ hP h2 => chosen_slot_regularAt B I P hP h2

/-- At an empty unused set the interface is exactly the existing no-chain
source; no staged presentation or pad is introduced. -/
theorem chosenSlotSource_noChain_iff (N : NoChainAddress C D F x U hU) :
    ChosenSlotSource (AddrSlot.noChain N : AddrSlot C D F x Ψ U hU h28 hI) ↔
      NoChainSwitchLeaves N := Iff.rfl

end Address

section Package

variable {ℓ : ℕ} [(Ecurve ℓ).IsElliptic] {W : WData ℓ}

/-- M/I selected source for the same actual slot package. The source data
and the padless arithmetic bridge are the remaining input, not this callback. -/
def ChosenSwitchInputsE (pkg : GenuineSelmerPackageE W) : Prop :=
  ∀ Co Ce : ℤ, ∀ F : Family, ∀ hF : W.toRCData.FinalFamilyAt Co Ce F, ∀ x : Addr F.b,
    ChosenSlotSource ((pkg.fam Co Ce F hF).addr x)

/-- Adapter to the generic assembly callback. No raw universal sw leaf is
asserted, and the original arithmetic coordinate/package is unchanged. -/
theorem ms7e2_prim_regular_selected (pkg : GenuineSelmerPackageE W)
    (I : ChosenSwitchInputsE pkg) : PrimRegularityInputsHPK W.toRCData :=
  (PrimRegular.primRegularityInputsHPK_iff W.toRCData).mpr fun Co Ce F hF x =>
    inLamHalf_of_isTExpansion ((pkg.fam Co Ce F hF).addr x).uPrim_isTExpansion
      (chosen_slot_uPrim_mem _ (I Co Ce F hF x))

end Package

end ZInQ.Contrib.OneProof.Ms7E2
