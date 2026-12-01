import ZInQKernel.Contrib.OneProof.Ms6Final.EmptyChain.Package
import ZInQKernel.Contrib.OneProof.Ms3Switches.Configs
import ZInQKernel.Contrib.OneProof.GenuineSelmer.PrimRegular

/-!
# Proposition 9.6 over the slot: the switches at a chain, and at the no-chain model of `C_∅`

Manuscript `diophantine_zq.tex`, Proposition `ex:limits-uniform-lower-bound`, paragraph
"Height-one regularity, including quadratic specializations" (tex 4976–5194; the complex `C_∅`
whose limit model is the start, tex 4153, 4976–4993), tex 4150 (no chain when `U_x = ∅`) and
Lemma `ex:limits-inner-limit` (tex 4385–4451).

`Ms3Switches.SwitchLeaves pkg false` asks, at every address of every final family, the inputs of
the switching process stated over the address package (`NqLeaves`, `StartConj`, `QLeaves` over
the staged presentation of the address). At an address with no unused prime that presentation
carries two pad places. Here the leaf is stated over the slot:

* at a chain slot, **exactly the original per-address statement** (`SwitchLeavesAt A false`, the
  body of `SwitchLeaves` at one address; `switchLeavesAt_of_switchLeaves` PROVED: the original
  leaf gives it);
* at a no-chain slot, `NoChainSwitchLeaves N`: at every height-one prime `𝔭 ≠ (2)` where the start
  stage of the no-chain model of `C_∅` (over the text's support, no pad; `startStageL`) has fibre
  dimension `≠ 1`, a built nonquadratic or quadratic switching chain started at that stage
  (`BuiltNqChain`, `BuiltQChain`, each switch with its stage models, comparisons, detection and
  coordinate step). The tie of each switch to the derivative Selmer complexes of the address
  (`StageDataAt` in the chain case) is NOT stated: the tree has no derivative Selmer complexes over
  a padless no-chain support (interface gap, see the notes of this lane);
* `SlotSwitchLeaves`, **`SwitchLeavesE pkg`** (definitions, Props);
* **`slot_regularAt`**, **`slot_uPrim_mem`** (PROVED): the primitive coordinate of every slot is
  regular at every height-one prime `𝔭 ≠ (2)`, hence lies in `Λ[1/2]` (the zero case and terminal
  integrality as in `MsProp96.primRegularG_iff_switchPrimesRegular`, the switches otherwise);
* **`primRegularityInputsHPK_of_switchLeavesE`** (PROVED): the leaf `prim_regular` of the assembly.

Kinds: definitions and PROVED.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms6Final.EmptyChain

open NumberField IsDedekindDomain
open ZInQ.Manuscript ZInQ.Manuscript.RC ZInQ.Manuscript.RC.Wiring ZInQ.Manuscript.RC.Uniform
  ZInQ.Manuscript.RC.Rings
open ZInQ.Contrib.CloudB3RC53
open ZInQ.Contrib.OneProof.GenuineSelmer
open ZInQ.Contrib.OneProof.Ms2Switches
open ZInQ.Contrib.OneProof.Ms3Switches
open ZInQ.Contrib.OneProof.MsProp96 (actualStartStage actualStartStage_u RegularAt
  regularAt_of_stage regularAt_uPrimG_of_fiberDim_one regularAt_uPrimG_of_eq_zero
  mem_lambdaHalf_iff_regularAt)
open ZInQ.Contrib.OneProof.Ms5Final.EmptyChain
open ZInQ.Manuscript.RC.Limits (MilneADT_I_2_8)
open ZInQ.Manuscript.RC.Local (IwasawaGenerators)

variable {ℓ : ℕ} [(Ecurve ℓ).IsElliptic] {C : TateCoef (Ecurve ℓ)} {D : RCData ℓ} {F : Family}
  {x : Addr F.b} {Ψ : GenuineFamilyMovingCharacter C.K ℓ F.Q} {U : Ultrafilter ℕ}
  {hU : (U : Filter ℕ) ≤ Filter.cofinite} {h28 : MilneADT_I_2_8} {hI : IwasawaGenerators}

/-- **The switching inputs at one address package** (the body of `Ms3Switches.SwitchLeaves` at one
address, tex 4976–5194): at every height-one prime `𝔭 ≠ (2)` where the actual start stage has
fibre dimension `≠ 1`, the nonquadratic inputs, or a conjugation on the start with the quadratic
inputs, with the tie at `chainSupp A full`. Definition. -/
def SwitchLeavesAt (A : AddressPackage C D F x Ψ U hU h28 hI) (full : Bool) : Prop :=
  ∀ (P : Ideal Lambda) [P.IsPrime] (hP : P.height = 1), P ≠ Ideal.span {2} →
    ∀ hne : A.uPrimG ≠ 0,
      (actualStartStage A P hP hne).fiberDim (resAt P) ≠ 1 →
        NqLeaves A P hP (chainSupp A full) hne ∨
          ∃ S : StartConj (A := A) (P := P) hne, QLeaves (hP := hP) (Tc := chainSupp A full) S

/-- **The switching chains at a no-chain address** (tex 4153, 4976–5194): at every height-one
prime `𝔭 ≠ (2)` where the start stage of the no-chain model of `C_∅` has fibre dimension `≠ 1`, a
built nonquadratic or quadratic switching chain started at that stage. No tie of the switches to
derivative Selmer complexes is stated (interface gap). Definition. -/
def NoChainSwitchLeaves (N : NoChainAddress C D F x U hU) : Prop :=
  ∀ (P : Ideal Lambda) [P.IsPrime] (hP : P.height = 1), P ≠ Ideal.span {2} →
    ∀ hne : uPrimL N.L ≠ 0,
      (startStageL N.L P hP hne).fiberDim (resAt P) ≠ 1 →
        Nonempty (BuiltNqChain P hP (startStageL N.L P hP hne) (fun _ => True)) ∨
          Nonempty (BuiltQChain P hP (startStageL N.L P hP hne) (fun _ => True))

/-- **The switching leaf of one slot**: the original per-address inputs at a chain, the switching
chains of the no-chain model at a no-chain slot. Definition. -/
def SlotSwitchLeaves : AddrSlot C D F x Ψ U hU h28 hI → Prop
  | .chain A _ => SwitchLeavesAt A false
  | .noChain N => NoChainSwitchLeaves N

/-- **Regularity of the primitive coordinate of a slot at a height-one prime `𝔭 ≠ (2)`**
(tex 4976–5194): if it is zero, trivially; if the start stage has fibre dimension one, terminal
integrality; otherwise the switching chains. PROVED. -/
theorem slot_regularAt (A : AddrSlot C D F x Ψ U hU h28 hI) (h : SlotSwitchLeaves A)
    (P : Ideal Lambda) [P.IsPrime] (hP : P.height = 1) (h2 : P ≠ Ideal.span {2}) :
    RegularAt P A.uPrim := by
  cases A with
  | chain A hne' =>
    change RegularAt P A.uPrimG
    by_cases h0 : A.uPrimG = 0
    · exact regularAt_uPrimG_of_eq_zero A P h0
    · by_cases h1 : (actualStartStage A P hP h0).fiberDim (resAt P) = 1
      · exact regularAt_uPrimG_of_fiberDim_one A P hP h0 h1
      · rcases (h : SwitchLeavesAt A false) P hP h2 h0 h1 with Lv | ⟨S, Lv⟩
        · have := (Lv.chain.toNqChain P hP).regularAt hP
          rwa [actualStartStage_u] at this
        · have := ((Lv.chain h2).toQChain P hP).regularAt hP h2
          rwa [actualStartStage_u] at this
  | noChain N =>
    change RegularAt P (uPrimL N.L)
    by_cases h0 : uPrimL N.L = 0
    · exact ⟨0, by rw [map_zero, h0]⟩
    · by_cases h1 : (startStageL N.L P hP h0).fiberDim (resAt P) = 1
      · exact regularAt_of_stage P hP _ h1 (startStageL_u N.L P hP h0)
      · rcases (h : NoChainSwitchLeaves N) P hP h2 h0 h1 with ⟨⟨Ch⟩⟩ | ⟨⟨Ch⟩⟩
        · have := (Ch.toNqChain P hP).regularAt hP
          rwa [startStageL_u] at this
        · have := (Ch.toQChain P hP).regularAt hP h2
          rwa [startStageL_u] at this

/-- **The primitive coordinate of a slot lies in `Λ[1/2]`** (tex 4915–4918, 5193–5194). PROVED. -/
theorem slot_uPrim_mem (A : AddrSlot C D F x Ψ U hU h28 hI) (h : SlotSwitchLeaves A) :
    A.uPrim ∈ lambdaHalfToFrac.range :=
  (mem_lambdaHalf_iff_regularAt _).mpr fun P _ hP h2 => slot_regularAt A h P hP h2

/-- **The original per-address switching inputs give those of a chain slot.** PROVED. -/
theorem switchLeavesAt_of_switchLeaves {W : WData ℓ} {pkg : GenuineSelmerPackage W} {full : Bool}
    (h : SwitchLeaves pkg full) {Co Ce : ℤ} {F : Family} (hF : W.toRCData.FinalFamilyAt Co Ce F)
    (x : Addr F.b) : SwitchLeavesAt (pkg.at_ hF x) full :=
  fun P _ hP h2 hne h1 => h Co Ce F hF x P hP h2 hne h1

section Package

variable {W : WData ℓ}

/-- **The switching leaf over the package with the slot**: at every address of every final family,
the switching leaf of its slot (`SlotSwitchLeaves`). Definition. -/
def SwitchLeavesE (pkg : GenuineSelmerPackageE W) : Prop :=
  ∀ Co Ce : ℤ, ∀ F : Family, ∀ hF : W.toRCData.FinalFamilyAt Co Ce F, ∀ x : Addr F.b,
    SlotSwitchLeaves ((pkg.fam Co Ce F hF).addr x)

/-- **Proposition 9.6 over the slot: the leaf `prim_regular` of the assembly** (tex 4976–5197):
every primitive coordinate lies in `Λ[1/2]`, hence `InLamHalf (W.uPrim F x)` through the slot's
`t`-expansion. PROVED. -/
theorem primRegularityInputsHPK_of_switchLeavesE {pkg : GenuineSelmerPackageE W}
    (h : SwitchLeavesE pkg) : PrimRegularityInputsHPK W.toRCData :=
  (PrimRegular.primRegularityInputsHPK_iff W.toRCData).mpr fun Co Ce F hF x =>
    inLamHalf_of_isTExpansion ((pkg.fam Co Ce F hF).addr x).uPrim_isTExpansion
      (slot_uPrim_mem _ (h Co Ce F hF x))

end Package

end ZInQ.Contrib.OneProof.Ms6Final.EmptyChain
