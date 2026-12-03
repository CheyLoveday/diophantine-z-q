import ZInQKernel.Contrib.OneProof.AddressLeaf.Labels
import ZInQKernel.Contrib.OneProof.Ms7Mx.G6.C.RC_Wiring_EvenUpper3
import ZInQKernel.Contrib.OneProof.Ms7Mx.G6.C.RC_EvenReading_DensityLeaf
import ZInQKernel.Contrib.OneProof.Ms7Mx.G6.C.RC_Wiring_StageData

/-! Edition C copy of `ZInQKernel.Contrib.OneProof.AddressLeaf.Labels` (generated): its declarations over the central
normalization, over the restated one (suffix `NC`), with the edition's patch records. -/

attribute [local instance] ZInQ.Manuscript.RC.Wiring.OddModelsNC.ringO

noncomputable section
namespace ZInQ.Manuscript.RC.AddressLeaf

open ZInQ.Manuscript ZInQ.Contrib.CloudB3RC53
open AppE ZInQ.Manuscript.RC.Even PrintsAnalytic
open ZInQ.Contrib.CloudB3RC53.CoefficientDictionary
open ZInQ.Manuscript.RC.Wiring ZInQ.Manuscript.RC.Stages ZInQ.Manuscript.RC.AddressGenuine
open ZInQ.Manuscript.RC.EvenReading

/-- **The inputs at a prescribed unit support** (definition): the stage sequence of an odd
staged instance `J` with `W.S ⊆ J.B`. -/
def CoordInputs.ofStagedWithNC {ℓ : ℕ} {W : WData ℓ} (hℓ : 0 < ℓ) (hcomp : CompanionLeaf W)
    (hU : ¬ W.OddEmptyUnit) (Sunit : Finset ℕ) (hSp : ∀ p ∈ W.S, p.Prime)
    (hunit : Sunit ⊆ W.S) (hbase : S0 ℓ ⊆ Sunit)
    (hdisj : Disjoint Sunit W.kfin.natAbs.primeFactors)
    (hprep : W.prepared = preparedSeparated Sunit W.S) (J : OddStagedInstanceNC W)
    (hB : W.S ⊆ J.B) : CoordInputs W :=
  CoordInputs.ofStagesWith hℓ hcomp hU Sunit hSp hunit hbase hdisj hprep J.q J.hstages hB

end ZInQ.Manuscript.RC.AddressLeaf
