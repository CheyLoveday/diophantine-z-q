import ZInQKernel.Contrib.OneProof.Ms7Mx.S8.Layer.Ms7Mx_SlotView_Ms7SwitchV
import ZInQKernel.Contrib.OneProof.Ms7Mx.SlotView.NoChainTieV
import ZInQKernel.Contrib.OneProof.Ms7E6.Reg.PrimChar
import ZInQKernel.Contrib.OneProof.MsProp96.Local

/-!
# The switching source at a phase-2 core slot, and the regularity of its coordinate

Manuscript `diophantine_zq.tex`, Proposition `ex:limits-uniform-lower-bound`, "Height-one
regularity" (tex 4976–5194), and `u_prim ∈ Λ[1/2]` (tex 4916, 5193–5194).

SV1's switching readers (`SlotView.ChainSwitchLeavesV` at a chain view, `NoChainSwitchLeaves9V` at
a no-chain view) and their regularity theorems (`ChainView.regularAt`, `View.regularAt`) read only
the limit model and the class start of the view, never its pins. The copies below are stated on the
data of a phase-2 core slot (the chain data of a chain core, the no-chain core), which carries no
pin, so that the coordinate's regularity at every height-one prime `𝔭 ≠ (2)`, hence its
`t`-expansion, comes from the switching source before any slot is built.

* `chainStartStageS8`, `chainStartStage_uS8`, `ChainSwitchLeavesS8`, `chainRegularAtS8`: at chain
  data (copies of `ChainView.startStage`, `startStage_u`, `ChainSwitchLeavesV`, `ChainView.regularAt`);
* `noChainStartStageS8`, `noChainStartStage_uS8`, `NoChainSwitchLeaves9S8`, `noChainRegularAtS8`: at
  a no-chain core (copies of `View.startStage`, `startStage_u`, `NoChainSwitchLeaves9V`,
  `View.regularAt` composed with `noChainSwitchLeavesV_of_noChainSwitchLeaves9V`);
* **`CoreSourceS8`** (definition): the switching source at a core slot;
  **`slotSource_toSlot_iffS8`** (PROVED, `Iff.rfl`): at the slot of a core with any pins it is
  SV1's slot source `SlotView.SlotSourceMS7VS8`, i.e. the two statements are the same;
* `CoreSourceS8.regularAt`, **`CoreSourceS8.exists_tExpansion`** (PROVED): the coordinate of the
  core slot is regular at every height-one `𝔭 ≠ (2)` and has a `t`-expansion.

Provenance (c).
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms7Mx.S8

open NumberField IsDedekindDomain
open Matrix Filter
open ZInQ.Manuscript ZInQ.Manuscript.RC ZInQ.Manuscript.RC.Wiring ZInQ.Manuscript.RC.Uniform
open ZInQ.Contrib.CloudB3RC53
open ZInQ.Contrib.CloudB3RC53.UniformSwitch (TwoTermStage toFracAt)
open ZInQ.Contrib.OneProof.GenuineSelmer
open ZInQ.Contrib.OneProof.Ms2Switches ZInQ.Contrib.OneProof.Ms3Switches
open ZInQ.Contrib.OneProof.MsProp96 (RegularAt regularAt_of_stage)
open ZInQ.Contrib.OneProof.Ms5Final.EmptyChain
open ZInQ.Contrib.OneProof.Ms7Mx.LimFun
open ZInQ.Contrib.OneProof.Ms7Mx.SlotView
open ZInQ.Contrib.OneProof.Ms7E9 (NoChainPres noChainTieNq noChainTieQ)
open ZInQ.Manuscript.RC.SelmerComplex (Places)

variable {ℓ : ℕ} [(Ecurve ℓ).IsElliptic] {C : TateCoef (Ecurve ℓ)} {F : Family} {x : Addr F.b}
  {U : Ultrafilter ℕ} {hU : (U : Filter ℕ) ≤ cofinite}

section Chain

/-- **The start stage of a representative at a height-one prime, at chain data** (as
`SlotView.ChainView.startStage`; tex 4976–4993). Definition. -/
def chainStartStageS8 (V : ChainData C F x U hU) (P : Ideal Lambda) [P.IsPrime]
    (hP : P.height = 1) {lamP : cD2 V.m1 V.m2 0 → Localization.AtPrime P}
    (h : IsRepAt V.X V.start.lam.lam P lamP)
    (hne : uprimAt V.X (σV V.m0 V.m1 V.m2) V.start.z V.start.hz (Localization.AtPrime P)
      (FractionRing Lambda) lamP h.1 ≠ 0) : TwoTermStage (toFracAt P) :=
  startStageAt P V.X (σV V.m0 V.m1 V.m2) V.start.z V.start.hz lamP h.1 hP V.m1
    (card_cD1 V.m0 V.m1) (card_cD2 V.m1 V.m2) hne

/-- The coordinate of the start stage is the primitive coordinate of the chain data (as
`SlotView.ChainView.startStage_u`). PROVED. -/
theorem chainStartStage_uS8 (V : ChainData C F x U hU) (P : Ideal Lambda) [P.IsPrime]
    (hP : P.height = 1) (h2 : P ≠ Ideal.span {(2 : Lambda)})
    {lamP : cD2 V.m1 V.m2 0 → Localization.AtPrime P} (h : IsRepAt V.X V.start.lam.lam P lamP)
    (hne : uprimAt V.X (σV V.m0 V.m1 V.m2) V.start.z V.start.hz (Localization.AtPrime P)
      (FractionRing Lambda) lamP h.1 ≠ 0) :
    (chainStartStageS8 V P hP h hne).u = V.uPrim := by
  unfold chainStartStageS8
  rw [V.uPrim_eq_uprim (V.start.exists_genRep P hP h2)]
  exact (startStageAt_u P V.X _ _ _ lamP h.1 hP _ _ _ hne).trans (V.start.uprim_eq_rep _ P h)

/-- **The switching chains at chain data** (as `SlotView.ChainSwitchLeavesV`, on the chain data;
tex 4976–5194). Definition. -/
def ChainSwitchLeavesS8 (V : ChainData C F x U hU) : Prop :=
  ∀ (P : Ideal Lambda) [P.IsPrime] (hP : P.height = 1), P ≠ Ideal.span {2} →
    ∃ (lamP : cD2 V.m1 V.m2 0 → Localization.AtPrime P) (h : IsRepAt V.X V.start.lam.lam P lamP),
      ∀ (hne : uprimAt V.X (σV V.m0 V.m1 V.m2) V.start.z V.start.hz (Localization.AtPrime P)
        (FractionRing Lambda) lamP h.1 ≠ 0),
      (chainStartStageS8 V P hP h hne).fiberDim (resAt P) ≠ 1 →
        Nonempty (BuiltNqChain P hP (chainStartStageS8 V P hP h hne) (fun _ => True)) ∨
          Nonempty (BuiltQChain P hP (chainStartStageS8 V P hP h hne) (fun _ => True))

/-- At a chain view, SV1's switching chains are those of its chain data. PROVED (`Iff.rfl`). -/
theorem chainSwitchLeavesV_iffS8 {D : RCData ℓ} (V : ChainView C D F x U hU) :
    ChainSwitchLeavesV V ↔ ChainSwitchLeavesS8 V.toChainData :=
  Iff.rfl

/-- **Regularity of the primitive coordinate of chain data at a height-one prime `𝔭 ≠ (2)`** (as
`SlotView.ChainView.regularAt`; tex 4976–5194). PROVED. -/
theorem chainRegularAtS8 (V : ChainData C F x U hU) (hsw : ChainSwitchLeavesS8 V)
    (P : Ideal Lambda) [P.IsPrime] (hP : P.height = 1) (h2 : P ≠ Ideal.span {2}) :
    RegularAt P V.uPrim := by
  obtain ⟨lamP, hr, hsw'⟩ := hsw P hP h2
  by_cases h0 : uprimAt V.X (σV V.m0 V.m1 V.m2) V.start.z V.start.hz (Localization.AtPrime P)
      (FractionRing Lambda) lamP hr.1 = 0
  · have e : V.uPrim = 0 := by
      rw [V.uPrim_eq_uprim (V.start.exists_genRep P hP h2), ← V.start.uprim_eq_rep _ P hr]
      exact h0
    exact ⟨0, by rw [map_zero, e]⟩
  · rw [← chainStartStage_uS8 V P hP h2 hr h0]
    by_cases h1 : (chainStartStageS8 V P hP hr h0).fiberDim (resAt P) = 1
    · exact regularAt_of_stage P hP _ h1 rfl
    · rcases hsw' h0 h1 with ⟨⟨Ch⟩⟩ | ⟨⟨Ch⟩⟩
      · exact (Ch.toNqChain P hP).regularAt hP
      · exact (Ch.toQChain P hP).regularAt hP h2

end Chain

section NoChain

/-- The limit model of a no-chain core. -/
abbrev noChainXS8 (N : NoChainCoreV C F x U hU) :
    ZInQ.Contrib.CloudB3RC53.Torsion.FourCx Lambda (Fin N.m0) (cD1 N.m0 N.m1 0)
      (cD2 N.m1 N.m2 0) (Fin N.m2) :=
  limCxOf N.model hU N.f 0 N.hs

/-- **The start stage of a representative at a height-one prime, at a no-chain core** (as
`SlotView.View.startStage`; tex 4976–4993). Definition. -/
def noChainStartStageS8 (N : NoChainCoreV C F x U hU) (P : Ideal Lambda) [P.IsPrime]
    (hP : P.height = 1) {lamP : cD2 N.m1 N.m2 0 → Localization.AtPrime P}
    (h : IsRepAt (noChainXS8 N) N.start.lam.lam P lamP)
    (hne : uprimAt (noChainXS8 N) (σV N.m0 N.m1 N.m2) N.start.z N.start.hz
      (Localization.AtPrime P) (FractionRing Lambda) lamP h.1 ≠ 0) : TwoTermStage (toFracAt P) :=
  startStageAt P (noChainXS8 N) (σV N.m0 N.m1 N.m2) N.start.z N.start.hz lamP h.1 hP N.m1
    (card_cD1 N.m0 N.m1) (card_cD2 N.m1 N.m2) hne

/-- The coordinate of the start stage is the core's coordinate (as `SlotView.View.startStage_u`).
PROVED. -/
theorem noChainStartStage_uS8 (N : NoChainCoreV C F x U hU) (P : Ideal Lambda) [P.IsPrime]
    (hP : P.height = 1) {lamP : cD2 N.m1 N.m2 0 → Localization.AtPrime P}
    (h : IsRepAt (noChainXS8 N) N.start.lam.lam P lamP)
    (hne : uprimAt (noChainXS8 N) (σV N.m0 N.m1 N.m2) N.start.z N.start.hz
      (Localization.AtPrime P) (FractionRing Lambda) lamP h.1 ≠ 0) :
    (noChainStartStageS8 N P hP h hne).u = N.uP := by
  unfold noChainStartStageS8
  exact (startStageAt_u P (noChainXS8 N) _ _ _ lamP h.1 hP _ _ _ hne).trans
    (N.start.uprim_eq_rep _ P h)

/-- **The tied switching chains at a no-chain core** (as `SlotView.NoChainSwitchLeaves9V`, on the
core; tex 4153, 4391–4399, 4976–5194). Definition. -/
def NoChainSwitchLeaves9S8 {D : RCData ℓ} {Ψ : FamilyMovingCharacter C.K ℓ F.Q}
    (Np : NoChainPres C D F x Ψ) [∀ s, DecidableEq (Places C.K (Np.S₀ s))]
    (N : NoChainCoreV C F x U hU) : Prop :=
  ∀ (P : Ideal Lambda) [P.IsPrime] (hP : P.height = 1), P ≠ Ideal.span {2} →
    ∃ (lamP : cD2 N.m1 N.m2 0 → Localization.AtPrime P)
      (h : IsRepAt (noChainXS8 N) N.start.lam.lam P lamP),
      ∀ (hne : uprimAt (noChainXS8 N) (σV N.m0 N.m1 N.m2) N.start.z N.start.hz
        (Localization.AtPrime P) (FractionRing Lambda) lamP h.1 ≠ 0),
      (noChainStartStageS8 N P hP h hne).fiberDim (resAt P) ≠ 1 →
        Nonempty (BuiltNqChain P hP (noChainStartStageS8 N P hP h hne)
          (noChainTieNq Np U (P := P) (hP := hP))) ∨
          Nonempty (BuiltQChain P hP (noChainStartStageS8 N P hP h hne)
            (noChainTieQ Np U (P := P) (hP := hP)))

/-- At the view of a no-chain core with any pins, SV1's tied switching chains are the core's.
PROVED (`Iff.rfl`). -/
theorem noChainSwitchLeaves9V_iffS8 {D : RCData ℓ} {Ψ : FamilyMovingCharacter C.K ℓ F.Q}
    (Np : NoChainPres C D F x Ψ) [∀ s, DecidableEq (Places C.K (Np.S₀ s))]
    (N : NoChainCoreV C F x U hU) (hp : IsTExpansion N.uP (D.uPrim F x))
    (ht : IsTExpansion N.uT (D.uTilde F x)) :
    NoChainSwitchLeaves9V Np (N.toView hp ht) ↔ NoChainSwitchLeaves9S8 Np N :=
  Iff.rfl

/-- **Regularity of the coordinate of a no-chain core at a height-one prime `𝔭 ≠ (2)`** (as
`SlotView.View.regularAt` after `noChainSwitchLeavesV_of_noChainSwitchLeaves9V`; tex 4976–5194).
PROVED. -/
theorem noChainRegularAtS8 {D : RCData ℓ} {Ψ : FamilyMovingCharacter C.K ℓ F.Q}
    (Np : NoChainPres C D F x Ψ) [∀ s, DecidableEq (Places C.K (Np.S₀ s))]
    (N : NoChainCoreV C F x U hU) (hsw : NoChainSwitchLeaves9S8 Np N)
    (P : Ideal Lambda) [P.IsPrime] (hP : P.height = 1) (h2 : P ≠ Ideal.span {2}) :
    RegularAt P N.uP := by
  obtain ⟨lamP, hr, hsw'⟩ := hsw P hP h2
  by_cases h0 : uprimAt (noChainXS8 N) (σV N.m0 N.m1 N.m2) N.start.z N.start.hz
      (Localization.AtPrime P) (FractionRing Lambda) lamP hr.1 = 0
  · have e : N.uP = 0 := by
      rw [NoChainCoreV.uP, ← N.start.uprim_eq_rep _ P hr]
      exact h0
    exact ⟨0, by rw [map_zero, e]⟩
  · rw [← noChainStartStage_uS8 N P hP hr h0]
    by_cases h1 : (noChainStartStageS8 N P hP hr h0).fiberDim (resAt P) = 1
    · exact regularAt_of_stage P hP _ h1 rfl
    · rcases hsw' h0 h1 with ⟨⟨Ch⟩⟩ | ⟨⟨Ch⟩⟩
      · exact ((nqChainMapTie (tie' := fun _ => True) (fun _ _ => trivial) Ch).toNqChain
          P hP).regularAt hP
      · exact ((qChainMapTie (tie' := fun _ => True) (fun _ _ => trivial) Ch).toQChain
          P hP).regularAt hP h2

end NoChain

section Slot

variable {D : RCData ℓ} {Ψ : GenuineFamilyMovingCharacter C.K ℓ F.Q}

open scoped Classical in
/-- **The switching source at a phase-2 core slot** (as `SlotView.SlotSourceMS7VS8`, on the core):
the switching chains of the chain data at a chain core, the tied switching chains of some no-chain
presentation at a no-chain core (for the family character `Ψ`). Definition. -/
def CoreSourceS8 : CoreSlotV2 C D F x Ψ U hU → Prop
  | .chain K => ChainSwitchLeavesS8 K.toData
  | .noChain N => ∃ Np : Ms7E9.NoChainPres C D F x Ψ.toFamily, NoChainSwitchLeaves9S8 Np N

/-- **At the slot of a core with any pins, SV1's slot source is the core's source**: the two
statements are the same (`Iff.rfl` at each branch). PROVED. -/
theorem slotSource_toSlot_iffS8 (A : CoreSlotV2 C D F x Ψ U hU)
    (hp : IsTExpansion A.uP (D.uPrim F x)) (ht : IsTExpansion A.uT (D.uTilde F x)) :
    SlotSourceMS7VS8 Ψ (A.toSlot hp ht) ↔ CoreSourceS8 A := by
  cases A with
  | chain K => exact Iff.rfl
  | noChain N => exact Iff.rfl

open scoped Classical in
/-- **Regularity of the coordinate of a core slot at every height-one `𝔭 ≠ (2)`**, from its
switching source. PROVED. -/
theorem CoreSourceS8.regularAt {A : CoreSlotV2 C D F x Ψ U hU} (h : CoreSourceS8 A)
    (P : Ideal Lambda) [P.IsPrime] (hP : P.height = 1) (h2 : P ≠ Ideal.span {2}) :
    RegularAt P A.uP := by
  cases A with
  | chain K => exact chainRegularAtS8 K.toData h P hP h2
  | noChain N =>
    obtain ⟨Np, hN⟩ := h
    exact noChainRegularAtS8 Np N hN P hP h2

/-- **The coordinate of a core slot has a `t`-expansion** (tex 4916, 5193–5194): it lies in
`Λ[1/2]` (`MsProp96.mem_lambdaHalf_iff_regularAt`), hence `Ms7E6.isTExpansion_exists_of_mem_lambdaHalf`.
PROVED. -/
theorem CoreSourceS8.exists_tExpansion {A : CoreSlotV2 C D F x Ψ U hU} (h : CoreSourceS8 A) :
    ∃ V, IsTExpansion A.uP V :=
  ZInQ.Contrib.OneProof.Ms7E6.isTExpansion_exists_of_mem_lambdaHalf
    ((ZInQ.Contrib.OneProof.MsProp96.mem_lambdaHalf_iff_regularAt _).2
      fun P _ hP h2 => h.regularAt P hP h2)

end Slot

end ZInQ.Contrib.OneProof.Ms7Mx.S8
