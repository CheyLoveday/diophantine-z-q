import ZInQKernel.Contrib.OneProof.Ms7Mx.E3.AdapterG

/-!
# The widened source guard: the old clearing inputs give the new ones

* `GuardG.stageSource_of_relaxed` (PROVED): the universal relaxed family disjunct
  (tex 3433–3436, 3770, 4401) gives the widened guard `Ms7E3.GuardG.stageSource`.
* `GuardG.clrSourceE3G_of_old` (definition): the old clearing source gives the new one, with the
  same data and the genuine guard read as the first disjunct.
* `GuardG.clearingInputsE3G_of_old` (PROVED): the old clearing inputs give the new ones, with the
  same source data and budget, and the old transport discharging the widened antecedent through
  the genuine guard of the re-based source.

Kinds: definition and PROVED.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms7Mx.E3

open Filter
open ZInQ.Manuscript ZInQ.Manuscript.RC ZInQ.Manuscript.RC.Wiring
open ZInQ.Manuscript.RC.Determinant (Lam SignGroup)
open ZInQ.Contrib.CloudB3RC53.ClearingComplex
open ZInQ.Contrib.OneProof.ClearingLeaf
open ZInQ.Contrib.OneProof.MsFamilySelmer
open ZInQ.Contrib.OneProof.Ms7E3
open ZInQ.Contrib.OneProof.Ms3Clearing
open ZInQ.Contrib.OneProof.Ms6Final.EmptyChain (Ms6N ms6BlocksAt ms6Ssup)
open ZInQ.Contrib.OneProof.Ms5Final.EmptyChain (GenuineSelmerPackageE)

attribute [local instance] ms3Fintype ms3DecEq

section GuardWitness

variable {ℓ : ℕ} [(ZInQ.Contrib.CloudB3RC53.Ecurve ℓ).IsElliptic] {W : WData ℓ}
  {pkg : GenuineSelmerPackageE W} {Co Ce : ℤ} {F : Family} {hF : W.FinalFamilyAt Co Ce F}

/-- The universal relaxed family disjunct gives the widened guard. PROVED. -/
theorem GuardG.stageSource_of_relaxed {N : Type} [Fintype N] [DecidableEq N]
    {src : HomotopyFamilySource F.b N}
    (h : ZInQ.Contrib.OneProof.Ms7Mx.SlotView.RelaxedUniv.E3Gap_relaxedUnivSource pkg.C W.toRCData
      F (pkg.fam Co Ce F hF).Ψ.toFamily src) :
    Ms7E3.GuardG.stageSource pkg hF src :=
  Or.inr h

/-- **The old clearing source gives the new one** (definition): the same data, with the genuine
guard read as the first disjunct of the widened guard. -/
def GuardG.clrSourceE3G_of_old (Z : ClrSourceE3 pkg hF) : ClrSourceE3G pkg hF :=
  ⟨Z.S, Z.hdisj, Z.x, Z.S₆, Z.h6s, Z.src, Or.inl Z.hX, Z.hG, Z.bases, Z.shape, Z.smithData⟩

/-- **The old clearing inputs give the new ones** (PROVED): at every final family, the same source
data (`GuardG.clrSourceE3G_of_old`) and budget, and the old transport, whose genuine antecedent
holds at the re-based source (`genuineStageSource_rebase`, `genuineStageSource_rebaseR`); the widened
antecedent is not used. -/
theorem GuardG.clearingInputsE3G_of_old {cE dK hK tK : ℕ} (H : ClearingInputsE3 pkg cE dK hK tK) :
    ClearingInputsE3G pkg cE dK hK tK := fun Co Ce F hF => by
  obtain ⟨Z, hb, hT⟩ := H Co Ce F hF
  exact ⟨GuardG.clrSourceE3G_of_old Z, hb, fun hb' hadm hh _ x hx =>
    hT hb' hadm hh (genuineStageSource_rebase _ (genuineStageSource_rebaseR _ Z.hX)) x hx⟩

end GuardWitness

end ZInQ.Contrib.OneProof.Ms7Mx.E3
