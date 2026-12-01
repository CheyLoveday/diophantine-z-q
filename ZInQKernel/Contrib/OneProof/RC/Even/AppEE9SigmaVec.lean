import ZInQKernel.Contrib.OneProof.RC.Even.AppEPosTowRealA
import ZInQKernel.Contrib.OneProof.RC.Even.AppEE9BLam

/-! # The `σ_x`-limit S on model classes of kernel vectors (any class, e.g. `bΛ`)

For a tower model `Mo : TowerModel D`, a kernel vector `v ∈ ker Mo.DA` over `Λ[G]` and a character `x`, component `k` of lane
(c)'s `towSigmaLimH1` at the central class of `v` is the coefficient image, along `σ_{x,k}`, of the level-`k` model class of
the K1-reduction of `v` (`towSigmaLimH1_vec`, over `ℤ`; the same route as lane (c)'s `TowerModel.towSigmaLimH1_realA`, with
the real class replaced by an arbitrary kernel vector). The level-`k` model class is `towLevelH1 Mo k` of the K1 family.
-/

noncomputable section

namespace ZInQ.Manuscript.RC.Even.AppE

open CategoryTheory ZInQ.Contrib.GaloisPT ZInQ.Contrib.TopDegreeDescent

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

variable {S : Finset ℕ} {nb : ℕ} (D : PosTowerData S nb) (Mo : TowerModel D)

/-- The model class over `Λ[G]` of a kernel vector, as a cycle class. -/
def towVecClass (v : ↥Mo.DA.mulVecLin.ker) : ↥(twoTermDbar (twoTermComplex Mo.DA)).ker :=
  twoTermHomologyOneEquiv (twoTermComplex Mo.DA) (twoTrH1Equiv Mo.DA v)

/-- The K1-reduction of `v` at level `k`, as a level kernel vector. -/
def towVecLvl (v : ↥Mo.DA.mulVecLin.ker) (k : ℕ) : ↥(Mo.Dk k).mulVecLin.ker :=
  ⟨(Mo.kerLimEquiv v : ∀ k, Fin Mo.n₁ → towR nb k) k, LinearMap.mem_ker.2 ((Mo.kerLimEquiv v).2.1 k)⟩

/-- PROVED: the central specialization of a model class is the reduction of its kernel class. -/
theorem towCentralBcH_vec (x : Fin nb → ZMod 2) (v : ↥Mo.DA.mulVecLin.ker) :
    towCentralBcH D Mo x 1 ((twoTermHomologyOneEquiv _).symm
      (innerUnitH1 ℤ_[2] (towCentral x) (twoTermComplex Mo.DA) (towVecClass D Mo v))) =
      twoTrRedH (towCentral x) Mo.DA 1 (twoTrH1Equiv Mo.DA v) := by
  rw [towCentralBcH, AddEquiv.symm_apply_eq]
  change _ = (HomologicalComplex.homologyMap (bcTwoTermHom (towCentral x) Mo.DA) 1).hom _
  rw [twoTr_bcTwoTermHom_redH, LinearEquiv.symm_apply_eq, twoTermHomologyOneEquiv_posTrUnitH, towVecClass]

/-- PROVED: the level-`k` kernel class of the central specialization is the `σ_{x,k}`-reduction of
the level model class. -/
theorem towKerLvl_vec (x : Fin nb → ZMod 2) (v : ↥Mo.DA.mulVecLin.ker) (k : ℕ) :
    twoTrH1Equiv (bcMat (towSigma x k) (Mo.Dk k)) (towKerLvl D Mo x k
      ((twoTrH1Equiv (bcMat (towCentral x) Mo.DA)).symm (towCentralBcH D Mo x 1
        ((twoTermHomologyOneEquiv _).symm
          (innerUnitH1 ℤ_[2] (towCentral x) (twoTermComplex Mo.DA) (towVecClass D Mo v)))))) =
      twoTrRedH (towSigma x k) (Mo.Dk k) 1 (twoTrH1Equiv (Mo.Dk k) (towVecLvl D Mo v k)) := by
  rw [towCentralBcH_vec, twoTrRedH_one, LinearEquiv.symm_apply_apply, twoTrRedH_one]
  congr 1
  apply Subtype.ext
  funext j
  have h1 : (Mo.kerLimEquiv v : ∀ k, Fin Mo.n₁ → towR nb k) k j = towLam nb k ((v : Fin Mo.n₁ → _) j) := by
    rw [TowerModel.kerLimEquiv_apply]
  change PadicInt.toZModPow (k + 1) (towCentral x ((v : Fin Mo.n₁ → _) j)) =
    towSigma x k ((Mo.kerLimEquiv v : ∀ k, Fin Mo.n₁ → towR nb k) k j)
  rw [h1]
  exact (RingHom.congr_fun (towSigma_comp_towLam x k) _).symm

/-- PROVED: the level component of the `σ_x`-limit at the central class of a model class. -/
theorem towSigmaLimH1Lvl_vec (x : Fin nb → ZMod 2) (hN : NSW8610ii S) (hS : 2 ∈ S)
    (v : ↥Mo.DA.mulVecLin.ker) (k : ℕ) :
    towSigmaLimH1Lvl D Mo x hN hS ((twoTermHomologyOneEquiv _).symm
      (innerUnitH1 ℤ_[2] (towCentral x) (twoTermComplex Mo.DA) (towVecClass D Mo v))) k =
      (HomologicalComplex.homologyMap (towSigmaLevel D x k Mo) 1).hom
        (twoTrRedH (towSigma x k) (Mo.Dk k) 1 (twoTrH1Equiv (Mo.Dk k) (towVecLvl D Mo v k))) := by
  rw [towSigmaLimH1Lvl, towKerLvl_vec]
  rfl

/-- PROVED ((α) = (β)): the `σ_x`-level identification of a reduced model class is the coefficient
image of its `g_k`-class (over `ℤ`). -/
theorem towSigmaLevel_vec (x : Fin nb → ZMod 2) (k : ℕ) (c : (twoTermComplex (Mo.Dk k)).homology 1) :
    homologyPosComplexIntAddEquiv (TowTw D (towChiX D x) k) (HrealS S) 1
      ((HomologicalComplex.homologyMap (towSigmaLevel D x k Mo) 1).hom
        (twoTrRedH (towSigma x k) (Mo.Dk k) 1 c)) =
      (HomologicalComplex.homologyMap (posCoeffMap (HrealS S)
        (posTrCoeffZ (towSigmaCoeff D x k) (towSigmaCoeff_gsmul D x k))) 1).hom
          (homologyPosComplexIntAddEquiv (towM D k) (HrealS S) 1
            ((HomologicalComplex.homologyMap (Mo.g k) 1).hom c)) := by
  rw [towSigmaLevel, twoTr_transfer_redH, towSigmaBeta, posTr_alpha_eq_beta]

/-- PROVED: **S on a model class**: component `k` of `towSigmaLimH1` at the central class of `v` is
the coefficient image along `σ_{x,k}` of the level model class `towLevelH1 Mo k` of the K1-reduction
of `v` (over `ℤ`). -/
theorem towSigmaLimH1_vec (x : Fin nb → ZMod 2) (hN : NSW8610ii S) (hS : 2 ∈ S)
    (v : ↥Mo.DA.mulVecLin.ker) (k : ℕ) :
    (towSigmaLimH1 D Mo x hN hS ((twoTermHomologyOneEquiv _).symm (innerUnitH1 ℤ_[2] (towCentral x)
      (twoTermComplex Mo.DA) (towVecClass D Mo v)))).1 k =
      (HomologicalComplex.homologyMap (posCoeffMap (HrealS S)
        (posTrCoeffZ (towSigmaCoeff D x k) (towSigmaCoeff_gsmul D x k))) 1).hom
          (towLevelH1 Mo k (towVecLvl D Mo v k)) := by
  have h1 := towSigmaLimH1_apply D Mo x hN hS ((twoTermHomologyOneEquiv _).symm
    (innerUnitH1 ℤ_[2] (towCentral x) (twoTermComplex Mo.DA) (towVecClass D Mo v))) k
  rw [towSigmaLimH1Lvl_vec] at h1
  exact h1.trans (towSigmaLevel_vec D Mo x k _)

end ZInQ.Manuscript.RC.Even.AppE
