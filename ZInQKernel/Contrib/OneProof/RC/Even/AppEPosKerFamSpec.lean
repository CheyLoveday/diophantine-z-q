import ZInQKernel.Contrib.OneProof.RC.Even.AppEE9BLam
import ZInQKernel.Contrib.OneProof.RC.Even.AppEX2Real

/-!
# Appendix E: the specialization along `charTow` of the level class of any kernel family

For a tower model `Mo` and a compatible kernel family `w ∈ Mo.kerFamilies`:
* `TowerModel.kerFam_levelX`: the `charTow x k`-transfer of `g_k` (coefficients `towSpec`) on the reduction of the
  level-`k` class of `w` is, over `ℤ`, the coefficient image along `towSpec` of `towLevelH1 Mo k (w k)` (by (α) = (β)).
* `TowerModel.kerFam_levelX_posToCoh`: its image under `posToCohomology` is the coefficient map along `towSpec` of
  `posToCohomology (towLevelH1 Mo k (w k))` (naturality of `posToCohomology`).
-/

noncomputable section

namespace ZInQ.Manuscript.RC.Even.AppE

open CategoryTheory ZInQ.Contrib.GaloisPT

section KerFamSpec

attribute [local instance] ZInQ.Manuscript.RC.Even.AppE.PosTowerData.instAddCommGroup
  ZInQ.Manuscript.RC.Even.AppE.PosTowerData.instModule
  ZInQ.Manuscript.RC.Even.AppE.PosTowerData.instTopologicalSpace
  ZInQ.Manuscript.RC.Even.AppE.PosTowerData.instDiscreteTopology
  ZInQ.Manuscript.RC.Even.AppE.PosTowerData.instDistribMulAction
  ZInQ.Manuscript.RC.Even.AppE.PosTowerData.instSMulCommClass
  ZInQ.Manuscript.RC.Even.AppE.PosTowerData.instContinuousSMul
  ZInQ.Manuscript.RC.Even.AppE.TwTensor.instAddCommGroup
  ZInQ.Manuscript.RC.Even.AppE.TwTensor.instModule
  ZInQ.Manuscript.RC.Even.AppE.TwTensor.instModuleRight
  ZInQ.Manuscript.RC.Even.AppE.TwTensor.instTopologicalSpace
  ZInQ.Manuscript.RC.Even.AppE.TwTensor.instDiscreteTopology
  ZInQ.Manuscript.RC.Even.AppE.TwTensor.instContinuousSMulRight
  ZInQ.Manuscript.RC.Even.AppE.TwTensor.instDistribMulAction
  ZInQ.Manuscript.RC.Even.AppE.TwTensor.instSMulCommClass
  ZInQ.Manuscript.RC.Even.AppE.fact_one_lt_two_pow
  ZInQ.Manuscript.RC.Even.AppE.towRTop
  ZInQ.Manuscript.RC.Even.AppE.discreteTopology_towR
  ZInQ.Manuscript.RC.Even.AppE.continuousSMul_towM
  ZInQ.Manuscript.RC.Even.AppE.cycLevelTop
  ZInQ.Manuscript.RC.Even.AppE.discreteTopology_cycLevel
  ZInQ.Manuscript.RC.Even.AppE.continuousSMul_towMx

variable {S : Finset ℕ} {nb : ℕ} {D : PosTowerData S nb} (Mo : TowerModel D)

/-- PROVED: **the specialization along `charTow x k` of the level class of a kernel family**: by (α) = (β), the
`charTow`-transfer of `g_k` on the reduction of the level-`k` class of `w` is, over `ℤ`, the coefficient image along
`towSpec` of `towLevelH1 Mo k (w k)`. -/
theorem TowerModel.kerFam_levelX (w : Mo.kerFamilies) (x : Fin nb → ZMod 2) (k : ℕ) :
    homologyPosComplexIntAddEquiv (towMx D x k) (HrealS S) 1
      ((HomologicalComplex.homologyMap (E5.transfer (charTow x k)
        (posComplexBaseChangeHom (charTow x k) (towM D k) (towMx D x k) (towSpec D x k)
          (towSpec_smul D x k) (towSpec_gsmul D x k) (HrealS S) (isClosed_hrealS S))
        (Mo.Dk k) (Mo.g k)) 1).hom
        (twoTrRedH (charTow x k) (Mo.Dk k) 1
          (twoTrH1Equiv (Mo.Dk k) ⟨w.1 k, LinearMap.mem_ker.2 (w.2.1 k)⟩))) =
      (HomologicalComplex.homologyMap (posCoeffMap (HrealS S)
        (posTrCoeffZ (towSpec D x k) (towSpec_gsmul D x k))) 1).hom
        (towLevelH1 Mo k ⟨w.1 k, LinearMap.mem_ker.2 (w.2.1 k)⟩) := by
  rw [twoTr_transfer_redH, posTr_alpha_eq_beta]
  rfl

/-- PROVED: **`posToCohomology` of the specialized class**: it is the coefficient map along `towSpec` of
`posToCohomology (towLevelH1 Mo k (w k))`. -/
theorem TowerModel.kerFam_levelX_posToCoh (w : Mo.kerFamilies) (x : Fin nb → ZMod 2) (k : ℕ) :
    (posToCohomology (TauCeti.ofDiscreteModule ℤ (GS S) (towMx D x k)) (HrealS S) 1).hom
      (homologyPosComplexIntAddEquiv (towMx D x k) (HrealS S) 1
        ((HomologicalComplex.homologyMap (E5.transfer (charTow x k)
          (posComplexBaseChangeHom (charTow x k) (towM D k) (towMx D x k) (towSpec D x k)
            (towSpec_smul D x k) (towSpec_gsmul D x k) (HrealS S) (isClosed_hrealS S))
          (Mo.Dk k) (Mo.g k)) 1).hom
          (twoTrRedH (charTow x k) (Mo.Dk k) 1
            (twoTrH1Equiv (Mo.Dk k) ⟨w.1 k, LinearMap.mem_ker.2 (w.2.1 k)⟩)))) =
      ((forget₂ (TopModuleCat ℤ) (ModuleCat ℤ)).map (ContinuousCohomology.map (ContinuousMonoidHom.id (GS S))
          (posTrCoeffZ (towSpec D x k) (towSpec_gsmul D x k)) 1)).hom
        ((posToCohomology (TauCeti.ofDiscreteModule ℤ (GS S) (towM D k)) (HrealS S) 1).hom
          (towLevelH1 Mo k ⟨w.1 k, LinearMap.mem_ker.2 (w.2.1 k)⟩)) := by
  rw [TowerModel.kerFam_levelX]
  exact congrArg (fun φ => φ.hom (towLevelH1 Mo k ⟨w.1 k, LinearMap.mem_ker.2 (w.2.1 k)⟩))
    (posTr_posToCohomology_naturality (posTrCoeffZ (towSpec D x k) (towSpec_gsmul D x k)) (HrealS S) 1)

end KerFamSpec

end ZInQ.Manuscript.RC.Even.AppE
