import ZInQKernel.Contrib.OneProof.RC.Even.AppEPosTower

/-!
# Appendix E: equivariance of the tower's base change

`towM_baseChange_tmul_gsmul` (PROVED): the base change `R_k ⊗_{R_{k+1}} M_{k+1} ≅ M_k` commutes with
the action of `G_S` on the second factor.
-/

noncomputable section

namespace ZInQ.Manuscript.RC.Even.AppE

open ZInQ.Contrib.GaloisPT

attribute [local instance] ZInQ.Manuscript.RC.Even.AppE.TwTensor.instAddCommGroup
  ZInQ.Manuscript.RC.Even.AppE.TwTensor.instModule
  ZInQ.Manuscript.RC.Even.AppE.TwTensor.instModuleRight
  ZInQ.Manuscript.RC.Even.AppE.TwTensor.instTopologicalSpace
  ZInQ.Manuscript.RC.Even.AppE.TwTensor.instDiscreteTopology
  ZInQ.Manuscript.RC.Even.AppE.TwTensor.instContinuousSMulRight
  ZInQ.Manuscript.RC.Even.AppE.TwTensor.instFinite
  ZInQ.Manuscript.RC.Even.AppE.TwTensor.instDistribMulAction
  ZInQ.Manuscript.RC.Even.AppE.TwTensor.instSMulCommClass
  ZInQ.Manuscript.RC.Even.AppE.fact_one_lt_two_pow
  ZInQ.Manuscript.RC.Even.AppE.towRTop
  ZInQ.Manuscript.RC.Even.AppE.discreteTopology_towR
  ZInQ.Manuscript.RC.Even.AppE.finite_cycLevel
  ZInQ.Manuscript.RC.Even.AppE.finite_towR
  ZInQ.Manuscript.RC.Even.AppE.isLocalRing_towR
  ZInQ.Manuscript.RC.Even.AppE.isLocalHom_towRho
  ZInQ.Manuscript.RC.Even.AppE.PosTowerData.instAddCommGroup
  ZInQ.Manuscript.RC.Even.AppE.PosTowerData.instModule
  ZInQ.Manuscript.RC.Even.AppE.PosTowerData.instTopologicalSpace
  ZInQ.Manuscript.RC.Even.AppE.PosTowerData.instDiscreteTopology
  ZInQ.Manuscript.RC.Even.AppE.PosTowerData.instDistribMulAction
  ZInQ.Manuscript.RC.Even.AppE.PosTowerData.instSMulCommClass
  ZInQ.Manuscript.RC.Even.AppE.PosTowerData.instContinuousSMul
  ZInQ.Manuscript.RC.Even.AppE.PosTowerData.instFinite
  ZInQ.Manuscript.RC.Even.AppE.PosTowerData.T_free
  ZInQ.Manuscript.RC.Even.AppE.continuousSMul_towM

variable {S : Finset ℕ} {nb : ℕ} (D : PosTowerData S nb)

/-- **The base change is `G_S`-equivariant** (PROVED): on pure tensors,
`(r ⊗ σm) ↦ σ • (r ⊗ m)`. -/
theorem towM_baseChange_tmul_gsmul (k : ℕ) [Algebra (towR nb (k + 1)) (towR nb k)]
    (h : algebraMap (towR nb (k + 1)) (towR nb k) = towRho nb k) (r : towR nb k)
    (σ : GS S) (m : towM D (k + 1)) :
    towM_baseChange D k (r ⊗ₜ (σ • m)) = σ • towM_baseChange D k (r ⊗ₜ m) := by
  rw [towM_baseChange_tmul D k h, towM_baseChange_tmul D k h, towMu_gsmul]
  exact (smul_comm σ r _).symm

end ZInQ.Manuscript.RC.Even.AppE

end
