import ZInQKernel.Contrib.OneProof.RC.Even.AppEE9SigmaVec
import ZInQKernel.Contrib.OneProof.RC.Even.AppEE9Sigma0Asm

/-! # σ₀ on `bΛ`, level by level, through `posToCohomology`

For a tower model `Mo`, `F ∈ Λ[G]`, a kernel family `w` and a character `x`:
* `towSigmaLimH1_bLam`: component `k` of `towSigmaLimH1` at the central class of `bLam Mo F w` is
  `(σ_x F mod 2^{k+1})` (as a natural number) times the coefficient image along `σ_{x,k}` of `towLevelH1 Mo k (w k)`;
* `posToCohomology_towSigma_bLam`: if `posToCohomology (towLevelH1 Mo k (w k)) = 2 • v_k`, then `posToCohomology` of that
  component is `(σ_x F mod 2^{k+1}) · 2 · H¹(σ_{x,k})(v_k)` (lane (c)'s `posTr_posToCohomology_coeffZ`).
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

theorem towVecLvl_kerLimEquiv_symm (w : Mo.kerFamilies) (k : ℕ) :
    towVecLvl D Mo (Mo.kerLimEquiv.symm w) k = ⟨w.1 k, LinearMap.mem_ker.2 (w.2.1 k)⟩ := by
  apply Subtype.ext
  change (Mo.kerLimEquiv (Mo.kerLimEquiv.symm w) : ∀ k, Fin Mo.n₁ → towR nb k) k = w.1 k
  rw [AddEquiv.apply_symm_apply]

/-- PROVED: **σ_x on `bΛ` at level `k`**. -/
theorem towSigmaLimH1_bLam (x : Fin nb → ZMod 2) (hN : NSW8610ii S) (hS : 2 ∈ S)
    (F : Outer.LamGroupRing nb) (w : Mo.kerFamilies) (k : ℕ) :
    (towSigmaLimH1 D Mo x hN hS ((twoTermHomologyOneEquiv _).symm (innerUnitH1 ℤ_[2] (towCentral x)
      (twoTermComplex Mo.DA) (bLam Mo F w)))).1 k =
      (PadicInt.toZModPow (k + 1) (towCentral x F)).val •
        (HomologicalComplex.homologyMap (posCoeffMap (HrealS S)
          (posTrCoeffZ (towSigmaCoeff D x k) (towSigmaCoeff_gsmul D x k))) 1).hom
            (towLevelH1 Mo k ⟨w.1 k, LinearMap.mem_ker.2 (w.2.1 k)⟩) := by
  have : NeZero (2 ^ (k + 1)) := ⟨pow_ne_zero _ two_ne_zero⟩
  have hb : bLam Mo F w = F • towVecClass D Mo (Mo.kerLimEquiv.symm w) := rfl
  rw [hb, LinearMap.map_smulₛₗ, LinearEquiv.map_smul, towSigmaLimH1_apply, towSigmaLimH1Lvl_smul,
    e9ZmodSmulEqValNsmul, map_nsmul, ← towSigmaLimH1_apply, towSigmaLimH1_vec, towVecLvl_kerLimEquiv_symm]

/-- PROVED: **`posToCohomology` of σ_x on `bΛ` at level `k`**, from the lifting property of `w`. -/
theorem posToCohomology_towSigma_bLam (x : Fin nb → ZMod 2) (hN : NSW8610ii S) (hS : 2 ∈ S)
    (F : Outer.LamGroupRing nb) (w : Mo.kerFamilies) (k : ℕ)
    (v : (forget₂ (TopModuleCat ℤ) (ModuleCat ℤ)).obj
      (continuousCohomology 1 (TauCeti.ofDiscreteModule ℤ (GS S) (towM D k))))
    (hv : (posToCohomology (TauCeti.ofDiscreteModule ℤ (GS S) (towM D k)) (HrealS S) 1).hom
      (towLevelH1 Mo k ⟨w.1 k, LinearMap.mem_ker.2 (w.2.1 k)⟩) = (2 : ℤ) • v) :
    (posToCohomology (TauCeti.ofDiscreteModule ℤ (GS S) (TowTw D (towChiX D x) k)) (HrealS S) 1).hom
      ((towSigmaLimH1 D Mo x hN hS ((twoTermHomologyOneEquiv _).symm (innerUnitH1 ℤ_[2] (towCentral x)
        (twoTermComplex Mo.DA) (bLam Mo F w)))).1 k) =
      (PadicInt.toZModPow (k + 1) (towCentral x F)).val • (2 : ℤ) •
        ((forget₂ (TopModuleCat ℤ) (ModuleCat ℤ)).map (ContinuousCohomology.map
          (ContinuousMonoidHom.id (GS S)) (posTrCoeffZ (towSigmaCoeff D x k) (towSigmaCoeff_gsmul D x k)) 1)).hom v := by
  rw [towSigmaLimH1_bLam, map_nsmul]
  congr 1
  have h := posTr_posToCohomology_coeffZ (towSigmaCoeff D x k) (towSigmaCoeff_gsmul D x k) (HrealS S) 1
    (towLevelH1 Mo k ⟨w.1 k, LinearMap.mem_ker.2 (w.2.1 k)⟩)
  refine h.trans ?_
  rw [hv, map_zsmul]

end ZInQ.Manuscript.RC.Even.AppE
