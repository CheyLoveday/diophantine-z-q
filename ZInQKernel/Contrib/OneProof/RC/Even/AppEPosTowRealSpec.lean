import ZInQKernel.Contrib.OneProof.RC.Even.AppEPosTowRealA

/-!
# Appendix E: the specialization of `aΛ` along `charTow x k` (towards `towMx`)

`towSpecLevel_realA`: the transfer of `g_k` along `charTow x k` (coefficients `towSpec`), applied to
the reduction of `aΛ`'s level-`k` class, is over `ℤ` the real class of `towMx D x k` at X2's real
generator `RealX2.realGen x hR k`.
-/

noncomputable section

namespace ZInQ.Manuscript.RC.Even.AppE

open CategoryTheory ZInQ.Contrib.GaloisPT

section Spec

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
  ZInQ.Manuscript.RC.Even.AppE.TowTw.instAddCommGroup
  ZInQ.Manuscript.RC.Even.AppE.TowTw.instModule
  ZInQ.Manuscript.RC.Even.AppE.TowTw.instTopologicalSpace
  ZInQ.Manuscript.RC.Even.AppE.TowTw.instDistribMulAction
  towTw_discrete towTw_finite towTw_smulComm towTw_contSMul towTw_contSMulR
  ZInQ.Manuscript.RC.Even.AppE.cycLevelTop
  ZInQ.Manuscript.RC.Even.AppE.discreteTopology_cycLevel
  ZInQ.Manuscript.RC.Even.AppE.continuousSMul_towMx

variable {S : Finset ℕ} {nb : ℕ} (D : PosTowerData S nb) (hR : RealX2.RealSplit D)

/-- PROVED: X2's real generator is an `H_ℝ`-invariant of `towMx` over `ℤ`. -/
theorem towMxRealGen_mem (x : Fin nb → ZMod 2) (k : ℕ) :
    RealX2.realGen x hR k ∈ (TopRep.res (subgroupInclusion (HrealS S) : HrealS S →* GS S)
      (TauCeti.ofDiscreteModule ℤ (GS S) (towMx D x k))).ρ.invariants := by
  rw [← towSpec_towRealGen D hR x k]
  intro g
  exact (towSpec_gsmul D x k g _).symm.trans (congrArg _ (towRealGen_fix D hR k g))

variable (Mo : TowerModel D)

/-- PROVED: the level-`k` class of `aΛ` is the real model class. -/
theorem TowerModel.realA_levelCls (k : ℕ) :
    twoTrH1Equiv (Mo.Dk k) ⟨(Mo.kerLimEquiv (Mo.realAVec hR) : ∀ k, Fin Mo.n₁ → towR nb k) k,
      LinearMap.mem_ker.2 ((Mo.kerLimEquiv (Mo.realAVec hR)).2.1 k)⟩ = towRealCls D hR Mo k := by
  have hv : (⟨(Mo.kerLimEquiv (Mo.realAVec hR) : ∀ k, Fin Mo.n₁ → towR nb k) k,
      LinearMap.mem_ker.2 ((Mo.kerLimEquiv (Mo.realAVec hR)).2.1 k)⟩ : ↥(Mo.Dk k).mulVecLin.ker) =
      towRealVec D hR Mo k := by
    apply Subtype.ext
    rw [TowerModel.kerLimEquiv_realAVec]
    rfl
  rw [hv, LinearEquiv.apply_symm_apply]

/-- PROVED: by (α) = (β), the `charTow`-transfer of the reduced real model class is the coefficient
image along `towSpec` of the real class (over `ℤ`). -/
theorem towSpecLevel_realCls (x : Fin nb → ZMod 2) (k : ℕ) :
    homologyPosComplexIntAddEquiv (towMx D x k) (HrealS S) 1
      ((HomologicalComplex.homologyMap (E5.transfer (charTow x k)
        (posComplexBaseChangeHom (charTow x k) (towM D k) (towMx D x k) (towSpec D x k)
          (towSpec_smul D x k) (towSpec_gsmul D x k) (HrealS S) (isClosed_hrealS S))
        (Mo.Dk k) (Mo.g k)) 1).hom (twoTrRedH (charTow x k) (Mo.Dk k) 1 (towRealCls D hR Mo k))) =
      (HomologicalComplex.homologyMap (posCoeffMap (HrealS S)
        (posTrCoeffZ (towSpec D x k) (towSpec_gsmul D x k))) 1).hom (towRealClassZ D hR k) := by
  rw [twoTr_transfer_redH, posTr_alpha_eq_beta, towRealCls_spec]

/-- PROVED: the coefficient image along `towSpec` of the real class is the real class of `towMx` at
X2's real generator (over `ℤ`). -/
theorem towRealClassZ_spec (x : Fin nb → ZMod 2) (k : ℕ) :
    (HomologicalComplex.homologyMap (posCoeffMap (HrealS S)
      (posTrCoeffZ (towSpec D x k) (towSpec_gsmul D x k))) 1).hom (towRealClassZ D hR k) =
      (cohomologyToPos (TauCeti.ofDiscreteModule ℤ (GS S) (towMx D x k)) (HrealS S) 0).hom
        (((forget₂ (TopModuleCat ℤ) (ModuleCat ℤ)).mapIso (ContinuousCohomology.zeroIso
          (TopRep.res (subgroupInclusion (HrealS S) : HrealS S →* GS S)
            (TauCeti.ofDiscreteModule ℤ (GS S) (towMx D x k))))).toLinearEquiv.symm
          ⟨RealX2.realGen x hR k, towMxRealGen_mem D hR x k⟩) := by
  have hm' : towSpec D x k (towRealGen D hR k) ∈ (TopRep.res (subgroupInclusion (HrealS S) :
      HrealS S →* GS S) (TauCeti.ofDiscreteModule ℤ (GS S) (towMx D x k))).ρ.invariants := by
    rw [towSpec_towRealGen]
    exact towMxRealGen_mem D hR x k
  have hn := congrArg (fun φ => φ.hom (towRealH0 D hR k))
    (cohomologyToPos_naturality (posTrCoeffZ (towSpec D x k) (towSpec_gsmul D x k)) (HrealS S) 0)
  refine hn.symm.trans (congrArg (fun w => (cohomologyToPos (TauCeti.ofDiscreteModule ℤ (GS S)
    (towMx D x k)) (HrealS S) 0).hom w) ?_)
  exact (h0_coeffMap_posTrCoeffZ (towSpec D x k) (towSpec_gsmul D x k) (HrealS S) _
    (towRealGen_mem D hR k) hm').trans (congrArg _ (Subtype.ext (towSpec_towRealGen D hR x k)))

/-- PROVED: **the specialization of `aΛ` along `charTow x k`**: the `charTow`-transfer of `g_k` on
the reduction of `aΛ`'s level-`k` class is, over `ℤ`, the real class of `towMx D x k` at X2's real
generator. -/
theorem TowerModel.realA_levelX (x : Fin nb → ZMod 2) (k : ℕ) :
    homologyPosComplexIntAddEquiv (towMx D x k) (HrealS S) 1
      ((HomologicalComplex.homologyMap (E5.transfer (charTow x k)
        (posComplexBaseChangeHom (charTow x k) (towM D k) (towMx D x k) (towSpec D x k)
          (towSpec_smul D x k) (towSpec_gsmul D x k) (HrealS S) (isClosed_hrealS S))
        (Mo.Dk k) (Mo.g k)) 1).hom
        (twoTrRedH (charTow x k) (Mo.Dk k) 1 (twoTrH1Equiv (Mo.Dk k)
          ⟨(Mo.kerLimEquiv (Mo.realAVec hR) : ∀ k, Fin Mo.n₁ → towR nb k) k,
            LinearMap.mem_ker.2 ((Mo.kerLimEquiv (Mo.realAVec hR)).2.1 k)⟩))) =
      (cohomologyToPos (TauCeti.ofDiscreteModule ℤ (GS S) (towMx D x k)) (HrealS S) 0).hom
        (((forget₂ (TopModuleCat ℤ) (ModuleCat ℤ)).mapIso (ContinuousCohomology.zeroIso
          (TopRep.res (subgroupInclusion (HrealS S) : HrealS S →* GS S)
            (TauCeti.ofDiscreteModule ℤ (GS S) (towMx D x k))))).toLinearEquiv.symm
          ⟨RealX2.realGen x hR k, towMxRealGen_mem D hR x k⟩) := by
  have hc := TowerModel.realA_levelCls D hR Mo k
  refine Eq.trans ?_ ((towSpecLevel_realCls D hR Mo x k).trans (towRealClassZ_spec D hR x k))
  rw [hc]

end Spec

end ZInQ.Manuscript.RC.Even.AppE
