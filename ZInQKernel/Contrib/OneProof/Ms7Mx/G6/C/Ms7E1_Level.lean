import ZInQKernel.Contrib.OneProof.Ms7E1.Level
import ZInQKernel.Contrib.OneProof.Ms7Mx.G6.C.Ms7E1_Final

/-! Edition C copy of `ZInQKernel.Contrib.OneProof.Ms7E1.Level` (generated): its declarations over the central
normalization, over the restated one (suffix `NC`), with the edition's patch records. -/

attribute [local instance] ZInQ.Manuscript.RC.O7Assemble.stageEllipticNC
attribute [local instance] ZInQ.Manuscript.RC.O7Assemble.stagePrimeNC

attribute [local instance] ZInQ.Manuscript.RC.EvenAuxFaithful.ScopedSourceNC.nf
attribute [local instance] ZInQ.Manuscript.RC.EvenBudget.SourceAtPlaceNC.instField
attribute [local instance] ZInQ.Manuscript.RC.EvenDensity.MsEvenModel.MsCoordDataNC.algO
attribute [local instance] ZInQ.Manuscript.RC.EvenDensity.MsEvenModel.MsCoordDataNC.czK
attribute [local instance] ZInQ.Manuscript.RC.EvenDensity.MsEvenModel.MsCoordDataNC.instK
attribute [local instance] ZInQ.Manuscript.RC.EvenDensity.MsEvenModel.MsCoordDataNC.instO
attribute [local instance] ZInQ.Manuscript.RC.EvenDensity.MsEvenModel.MsCoordDataNC.smulO
attribute [local instance] ZInQ.Manuscript.RC.EvenDensity.MsEvenModel.MsCoordDataNC.t2K
attribute [local instance] ZInQ.Manuscript.RC.EvenDensity.MsEvenModel.MsCoordDataNC.topK
attribute [local instance] ZInQ.Manuscript.RC.EvenDensity.MsEvenModel.MsCoordDataNC.topO
attribute [local instance] ZInQ.Manuscript.RC.EvenDensity.MsEvenModel.MsCoordDataNC.trK
attribute [local instance] ZInQ.Manuscript.RC.EvenDensity.MsEvenModel.MsCoordDataNC.trO
attribute [local instance] ZInQ.Manuscript.RC.Ms2Constituents.KSplit.HalfIntegralBlocksNC.neN
attribute [local instance] ZInQ.Manuscript.RC.Ms2Constituents.KSplit.HalfIntegralBlocksNC.neN₁
attribute [local instance] ZInQ.Manuscript.RC.ThetaBound.ThetaSideFaithfulNC.alg
attribute [local instance] ZInQ.Manuscript.RC.ThetaBound.ThetaSideFaithfulNC.ring
attribute [local instance] ZInQ.Manuscript.RC.Wiring.OddModelsNC.ringO

noncomputable section
namespace ZInQ.Contrib.OneProof.Ms7E1

open NumberField IsDedekindDomain
open ZInQ ZInQ.Manuscript ZInQ.Manuscript.RC ZInQ.Manuscript.RC.TateWiring ZInQ.Manuscript.RC.Wiring
open ZInQ.Manuscript.SelmerTwoPower ZInQ.Contrib.CloudB3RC53
open ZInQ.Manuscript.RC.PrintsArith (SerreThm3 CMjInteger)
open ZInQ.Contrib.CloudB3RC53.CST (newformLevel)
open ZInQ.Contrib.OneProof.CommonCoordinateLeaf
open ZInQ.Contrib.OneProof.GenuineSelmer
open ZInQ.Contrib.OneProof.GenuineSelmerW
open ZInQ.Contrib.OneProof.MsFinalGlue
open ZInQ.Contrib.OneProof.MsRetarget
open ZInQ.Manuscript.RC.Limits (MilneADT_I_2_8)
open ZInQ.Manuscript.RC.Local (IwasawaGenerators)
open ZInQ.Manuscript.RC.Wiring.KernelFields
open ZInQ.Manuscript.RC.Even (CentralNormalizationNC BinaryFamily EvenScalar32NC)
open ZInQ.Manuscript.RC.GenusData (GenusLeaves)
open ZInQ.Contrib.OneProof.Ms2Final
open ZInQ.Contrib.OneProof.Ms3OddMin
open ZInQ.Contrib.OneProof.Ms4Final
open ZInQ.Contrib.OneProof.Ms3Interface
open ZInQ.Contrib.OneProof.Ms5Final (thetaPt)
open ZInQ.Contrib.OneProof.Ms6Final
/-- **(3.2) passes to every level whose doubled prime support contains that of the given level**
(PROVED): the scalar of a binary family at level `N'` is the scalar of the same family read at
level `N` (`BinaryFamily.ofPrimeDvd`); the three clauses of (3.2) read only the dimension and the
parameters of the family. -/
theorem evenScalar32_of_primeDvdNC {E : WeierstrassCurve ℚ} {N N' : ℕ}
    {L : CentralNormalizationNC E} (hNN : ∀ p : ℕ, p.Prime → p ∣ 2 * N → p ∣ 2 * N')
    (h : EvenScalar32NC E N L) : EvenScalar32NC E N' L := by
  obtain ⟨Cev, C, hC⟩ := h
  exact ⟨Cev, C, fun fam => hC (BinaryFamily.ofPrimeDvd hNN fam)⟩

/-- **(3.2) at the curve's level from (3.2) at `3ℓ`** (PROVED from `LevelSupport3`). -/
theorem scalar32Family_of_threeNC (hlev : LevelSupport3) {C₀ : CNGNC}
    (h3 : ∀ (ℓ : ℕ) (hadm : Adm ℓ), EvenScalar32NC (Ecurve ℓ) (3 * ℓ) (C₀ ℓ hadm.1)) :
    Scalar32FamilyNC C₀ :=
  fun ℓ hadm => evenScalar32_of_primeDvdNC (primeDvd_of_levelSupport3 hlev hadm) (h3 ℓ hadm)

end ZInQ.Contrib.OneProof.Ms7E1
