import ZInQKernel.Contrib.OneProof.MsRetarget.Assembly
import ZInQKernel.Contrib.OneProof.Ms7Mx.G6.C.RC_Wiring_EvenUpper3
import ZInQKernel.Contrib.OneProof.Ms7Mx.G6.C.RC_Wiring_StageData

/-! Edition C copy of `ZInQKernel.Contrib.OneProof.MsRetarget.Assembly` (generated): its declarations over the central
normalization, over the restated one (suffix `NC`), with the edition's patch records. -/

attribute [local instance] ZInQ.Manuscript.RC.Wiring.OddModelsNC.ringO

noncomputable section
namespace ZInQ.Contrib.OneProof.MsRetarget

open ZInQ ZInQ.Manuscript ZInQ.Manuscript.RC ZInQ.Manuscript.RC.Wiring
open ZInQ.Manuscript.SelmerTwoPower ZInQ.Contrib.CloudB3RC53 Filter Topology
open ZInQ.Contrib.OneProof.CommonCoordinateLeaf
attribute [local instance] Nat.fact_prime_two
/-- **The pre leaves with the (3.5) leaf a parameter**: the fields of `PreLeaves`, with
`eq35 : Eq35L ℓ W`. Kind: definition. -/
structure PreLeavesTNC (Eq35L : (ℓ : ℕ) → WData ℓ → Prop) {ℓ : ℕ} (W : WData ℓ) : Prop where
  /-- as `PreLeaves.stage_support` -/
  stage_support : StageSupport W
  /-- as `PreLeaves.aux_factor` -/
  aux_factor : AuxFactorInputs W
  /-- as `PreLeaves.even_upper` -/
  even_upper : EvenUpperRC11InputsNC W
  /-- as `PreLeaves.odd_staged` -/
  odd_staged : Nonempty (OddStagedInstanceNC W)
  /-- the (3.5) leaf (tex 2441–2446) -/
  eq35 : Eq35L ℓ W

namespace PreLeavesTNC

variable {Eq35L : (ℓ : ℕ) → WData ℓ → Prop} {ℓ : ℕ} {W : WData ℓ}
/-- The data specification (as `PreLeaves.data_spec`). Kind: PROVED. -/
theorem data_spec (hp : PreLeavesTNC Eq35L W) : PreDataSpec W :=
  let ⟨I⟩ := hp.odd_staged
  (I.preDataSpec hp.stage_support).1

/-- The prepared filter (as `PreLeaves.prepared_spec`). Kind: PROVED. -/
theorem prepared_spec (hp : PreLeavesTNC Eq35L W) : PreparedSpec W :=
  hp.stage_support.preparedSpec

/-- The odd instance (as `PreLeaves.odd`). Kind: PROVED. -/
theorem odd (hp : PreLeavesTNC Eq35L W) : Nonempty (OddInstanceNC W) :=
  let ⟨I⟩ := hp.odd_staged
  ⟨I.toOddInstance⟩

end PreLeavesTNC

end ZInQ.Contrib.OneProof.MsRetarget
