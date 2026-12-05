import ZInQKernel.Contrib.OneProof.Ms7Mx.SlotView.Phase2.CoreV2
import ZInQKernel.Contrib.OneProof.Ms4Final.Addr.Retarget

/-!
# Retargeting the phase-2 core slot, and its coordinates at an address with no unused prime

Manuscript `diophantine_zq.tex`, Lemma `ex:arith-common-coordinate` (tex 4142–4194; `ũ = u_prim`
when `U_x = ∅`, tex 4150), Lemma `ex:limits-inner-limit` (tex 4385–4451).

The class-level core at a chain address reads the base datum only through its staged presentation,
which reads it only through `kfin` (as for the address core, `Ms4Final.retargetP`). So a class-level
core over `D` is, field by field, a class-level core over any datum with the same `kfin`; the
copies of `SlotView.CoreSlotV.retarget` and its companions for `SlotView.CoreSlotV2`:

* `chainCoreRetargetS8`, `CoreSlotV2.retargetS8` (definitions);
* `CoreSlotV2.uP_retargetS8`, `CoreSlotV2.uT_retargetS8` (PROVED, `rfl`): the limit coordinates are
  unchanged;
* `CoreSlotV2.uT_of_nilS8` (PROVED): at an address with no unused prime, `ũ = u_prim`;
* `CoreSlotV2.toSlot_uPrimS8` (PROVED, `rfl`): the primitive coordinate of the slot is the core's.

Provenance (c).
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms7Mx.S8

open NumberField IsDedekindDomain Filter
open ZInQ.Manuscript ZInQ.Manuscript.RC ZInQ.Manuscript.RC.Wiring
open ZInQ.Manuscript.RC.Uniform (Lambda)
open ZInQ.Contrib.CloudB3RC53
open ZInQ.Contrib.OneProof.Ms4Final (retargetP)
open ZInQ.Contrib.OneProof.Ms7Mx.SlotView

attribute [local instance] ChainCoreV.dec

variable {ℓ : ℕ} [(Ecurve ℓ).IsElliptic] {C : TateCoef (Ecurve ℓ)} {D : RCData ℓ} {F : Family}
  {x : Addr F.b} {Ψ : GenuineFamilyMovingCharacter C.K ℓ F.Q} {U : Ultrafilter ℕ}
  {hU : (U : Filter ℕ) ≤ cofinite}

/-- **The class-level core over a datum with the same `kfin`**: every field as is, the staged
presentation retargeted. Definition. -/
def chainCoreRetargetS8 (K : ChainCoreV C D F x Ψ U hU) (D' : RCData ℓ) :
    ChainCoreV C { D' with kfin := D.kfin } F x Ψ U hU where
  P := retargetP K.P D'
  dec := K.dec
  hne := K.hne
  hgood := K.hgood
  Gs := K.Gs
  hG := K.hG
  m0 := K.m0
  m1 := K.m1
  m2 := K.m2
  cd := K.cd
  bw := K.bw
  hclass := K.hclass
  start := K.start
  hz := K.hz
  r := K.r
  RM := K.RM
  σB := K.σB

namespace CoreSlotV2

/-- **Retargeting a phase-2 core slot to another base datum with the same `k`** (the no-chain core
reads no base datum). Definition. -/
def retargetS8 (D' : RCData ℓ) :
    CoreSlotV2 C D F x Ψ U hU → CoreSlotV2 C { D' with kfin := D.kfin } F x Ψ U hU
  | .chain K => .chain (chainCoreRetargetS8 K D')
  | .noChain N => .noChain N

/-- Retargeting keeps the primitive coordinate. PROVED. -/
theorem uP_retargetS8 (A : CoreSlotV2 C D F x Ψ U hU) (D' : RCData ℓ) :
    (retargetS8 D' A).uP = A.uP := by
  cases A <;> rfl

/-- Retargeting keeps the corrected coordinate. PROVED. -/
theorem uT_retargetS8 (A : CoreSlotV2 C D F x Ψ U hU) (D' : RCData ℓ) :
    (retargetS8 D' A).uT = A.uT := by
  cases A <;> rfl

/-- **At an address with no unused prime, `ũ = u_prim`** (tex 4150). PROVED. -/
theorem uT_of_nilS8 (A : CoreSlotV2 C D F x Ψ U hU) (h0 : unusedAt F x = ∅) : A.uT = A.uP := by
  cases A with
  | chain K =>
    have hne := K.hne
    rw [h0] at hne
    exact absurd hne Finset.not_nonempty_empty
  | noChain N => exact N.uT_eq_uP

/-- The primitive coordinate of the slot is that of the core slot. PROVED. -/
theorem toSlot_uPrimS8 (A : CoreSlotV2 C D F x Ψ U hU) (hp : IsTExpansion A.uP (D.uPrim F x))
    (ht : IsTExpansion A.uT (D.uTilde F x)) : (A.toSlot hp ht).uPrim = A.uP := by
  cases A <;> rfl

end CoreSlotV2

end ZInQ.Contrib.OneProof.Ms7Mx.S8
