import ZInQKernel.Contrib.OneProof.Ms3StageMaps.StageFamily
import ZInQKernel.Contrib.OneProof.Ms2Final.W6Heegner

/-!
# Adapters to the inputs of the final theorem

The final theorem `ZInQ.Contrib.OneProof.Ms2Final.restrictedConverseGenuine_of_leavesMS2` reads
the repaired central fibre in three places:

* `rep.rep : BaseZeroRepair`, `rep.pin : BaseZeroPin` of `W6hInputsRep` (base zero): both are
  produced by **`w6hRepPin_of_stage`** from S1 (`KummerPerfect`), the stage comparisons
  (`StageMapsInput`) and the `λₛ`-inverse (`StageInverseInput`); the pin is PROVED, not an input.
* `eq35.central r : CentralComparisonRep pkg r`: produced by
  **`CentralComparisonPinned.toRep`** (`StageFamily.lean`) from pinned stage data.
* `clr.rest.{T0, T1, T2, rep, hC0–hC2}`: `rep := Z.toRepair hU (oldFibre core)` for
  `Z : StagePinnedRepair U T0 T1 T2 Sk (curveOver ℓ K) hFull` (`StageFamily.lean`;
  `clearingCentral_of_pinned` gives the central realization), with the `T`'s pinned to the
  retained stage models.

Kinds: definitions.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms3StageMaps

open Matrix Filter NumberField IsDedekindDomain
open ZInQ.Manuscript ZInQ.Manuscript.RC ZInQ.Manuscript.RC.Wiring
open ZInQ.Manuscript.RC.CoefModules (FullTorsion)
open ZInQ.Manuscript.RC.BaseZeroLeaf (curveOver isElliptic_curveOver)
open ZInQ.Contrib.OneProof.Ms2CentralFibre (BaseZeroRepair BaseZeroPin)
open ZInQ.Contrib.OneProof.GenuineSelmerW (GenuineSelmerPackageK)
open Classical

variable {ℓ : ℕ} [(ZInQ.Contrib.CloudB3RC53.Ecurve ℓ).IsElliptic] {W : WData ℓ}

/-- **The fields `rep` and `pin` of `W6hInputsRep` from the stage inputs** (tex 3895–3986,
5315–5353): `rep` is `baseZeroRepair_of_stage` (the finite free model of S1 and the comparisons
whose maps are the genuine stage composites) and `pin` is `baseZeroPin_of_stage` (PROVED).
Definition. -/
def w6hRepPin_of_stage (pkg : GenuineSelmerPackageK W) {Co Ce : ℤ} {F : Family}
    (hF : W.toRCData.FinalFamilyAt Co Ce F) (S : Set (HeightOneSpectrum (𝓞 pkg.C.K)))
    (hFull : ∀ n : ℕ, FullTorsion pkg.C.K S (curveOver ℓ pkg.C.K) (2 ^ n))
    (hP : haveI := isElliptic_curveOver ‹(ZInQ.Contrib.CloudB3RC53.Ecurve ℓ).IsElliptic› pkg.C.K
      KummerPerfect S (curveOver ℓ pkg.C.K) hFull)
    (I : haveI := isElliptic_curveOver ‹(ZInQ.Contrib.CloudB3RC53.Ecurve ℓ).IsElliptic› pkg.C.K
      StageMapsInput (pkg.toGenuineSelmerPackage.at_ hF 0).Q pkg.C.K S hFull)
    (J : haveI := isElliptic_curveOver ‹(ZInQ.Contrib.CloudB3RC53.Ecurve ℓ).IsElliptic› pkg.C.K
      StageInverseInput hP I) :
    (rep : BaseZeroRepair (pkg.toGenuineSelmerPackage.at_ hF 0).Q ‹_› pkg.C.K S hFull) ×
      BaseZeroPin (pkg.toGenuineSelmerPackage.at_ hF 0).Q ‹_› pkg.C.K S hFull rep :=
  haveI := isElliptic_curveOver ‹(ZInQ.Contrib.CloudB3RC53.Ecurve ℓ).IsElliptic› pkg.C.K
  ⟨baseZeroRepair_of_stage J ‹_›, baseZeroPin_of_stage J ‹_›⟩

end ZInQ.Contrib.OneProof.Ms3StageMaps
