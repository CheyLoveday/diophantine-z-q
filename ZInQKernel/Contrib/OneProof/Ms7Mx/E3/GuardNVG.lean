import ZInQKernel.Contrib.OneProof.Ms7Mx.E3.WitnessG
import ZInQKernel.Contrib.OneProof.Ms7Mx.SlotView.Clr.RelaxedNV

/-!
# The widened source guard is met at every final family

`GuardG.stageSource_nonempty_of_prints` (PROVED): at every final family of a package, from
presentation inputs of the family's character at some address, the conductor-support prints
(`PrintsNB`, `ModularNewformOdd`), `Adm ℓ` and the stage support of the `pre` leaf, some homotopy
family source meets the widened guard `Ms7E3.GuardG.stageSource`, through its relaxed universal
disjunct (`SlotView.Clr.exists_relaxedUnivSource_min_of_prints`; tex 3433–3436, 3770, 4401). The
old disjunct is unmeetable at families on which every address has an unused prime
(`GuardUnused.not_genuineStageSource_of_unused`).

Kind: PROVED.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms7Mx.E3

open ZInQ.Manuscript ZInQ.Manuscript.RC ZInQ.Manuscript.RC.Wiring
open ZInQ.Contrib.OneProof.Ms7E3
open ZInQ.Contrib.OneProof.Ms5Final.EmptyChain (GenuineSelmerPackageE)

/-- **The widened guard is met** at every final family (guard-level non-vacuity), through the
relaxed universal disjunct. PROVED. -/
theorem GuardG.stageSource_nonempty_of_prints {ℓ : ℕ}
    [(ZInQ.Contrib.CloudB3RC53.Ecurve ℓ).IsElliptic] {W : WData ℓ}
    {pkg : GenuineSelmerPackageE W} {Co Ce : ℤ} {F : Family}
    (hF : W.toRCData.FinalFamilyAt Co Ce F) {x : Addr F.b}
    (I : ZInQ.Contrib.OneProof.Ms4Address.PresentationInputs (D := W.toRCData) (x := x)
      (pkg.fam Co Ce F hF).Ψ)
    (hP : ZInQ.Contrib.OneProof.Ms7Mx.BCNB.PrintsNB)
    (hM : ZInQ.Contrib.OneProof.Ms7Mx.BCNB.ModularNewformOdd)
    (hadm : ZInQ.Contrib.CloudB3RC53.Adm ℓ) (hW : StageSupport W)
    (N : Type) [Fintype N] [DecidableEq N] :
    ∃ src : HomotopyFamilySource F.b N, Ms7E3.GuardG.stageSource pkg hF src :=
  (ZInQ.Contrib.OneProof.Ms7Mx.SlotView.Clr.exists_relaxedUnivSource_min_of_prints I hP hM hadm
    hW hF N).imp fun _ h => GuardG.stageSource_of_relaxed h

end ZInQ.Contrib.OneProof.Ms7Mx.E3
