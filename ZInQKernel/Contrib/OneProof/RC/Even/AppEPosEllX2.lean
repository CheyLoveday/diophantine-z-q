import ZInQKernel.Contrib.OneProof.RC.Even.AppEPosEllTower
import ZInQKernel.Contrib.OneProof.RC.Even.AppEX2Global

/-!
# Appendix E: the inputs of E9 X2 at the tower of `E_ℓ`

`ellTateLink` (PROVED): the levels `T_k = E_ℓ[2^{k+1}](K_S)` of `ellTowerData` are linked with the
Tate module `T₂E_ℓ` through `ellTatePhi` (onto, kernel `2^{k+1} T₂E_ℓ`, equivariant along `resKS S`,
compatible with the doubling transitions). This is the bundle `RealX2.TateLink` of E9 X2.
-/

noncomputable section

namespace ZInQ.Manuscript.RC.Even.AppE

open ZInQ.Contrib.GaloisPT ZInQ.Contrib.CloudB3RC53 ZInQ.Contrib.MilneII29Printed

attribute [local instance high] ZInQ.Contrib.GaloisPT.ksDecEq

attribute [local instance] ZInQ.Manuscript.RC.Even.AppE.zmodTwoAlgebra
  ZInQ.Manuscript.RC.Even.AppE.ellT.instAddCommGroup
  ZInQ.Manuscript.RC.Even.AppE.ellT.instModule
  ZInQ.Manuscript.RC.Even.AppE.ellT.instTopologicalSpace
  ZInQ.Manuscript.RC.Even.AppE.ellT.instDiscreteTopology
  ZInQ.Manuscript.RC.Even.AppE.ellT.instDistribMulAction
  ZInQ.Manuscript.RC.Even.AppE.ellT.instSMulCommClass
  ZInQ.Manuscript.RC.Even.AppE.ellT.instContinuousSMul
  ZInQ.Manuscript.RC.Even.AppE.ellT.instFinite
  ZInQ.Manuscript.RC.Even.AppE.PosTowerData.instAddCommGroup
  ZInQ.Manuscript.RC.Even.AppE.PosTowerData.instModule
  ZInQ.Manuscript.RC.Even.AppE.PosTowerData.instTopologicalSpace
  ZInQ.Manuscript.RC.Even.AppE.PosTowerData.instDiscreteTopology
  ZInQ.Manuscript.RC.Even.AppE.PosTowerData.instDistribMulAction
  ZInQ.Manuscript.RC.Even.AppE.PosTowerData.instSMulCommClass
  ZInQ.Manuscript.RC.Even.AppE.PosTowerData.instContinuousSMul
  ZInQ.Manuscript.RC.Even.AppE.PosTowerData.instFinite

section Ell

variable (ℓ : ℕ) {N : ℕ} (fam : BinaryFamily N) (hℓ : ℓ ≠ 0)
  [(Ecurve ℓ).IsElliptic] (hM : MilneEC2Prop81C (Ecurve ℓ) (k16S (ellFamilyM ℓ fam)))
  (W : WeierstrassCurve ℤ) (hW : W.map (Int.castRingHom ℚ) = Ecurve ℓ)
  (hgood : ∀ p : ℕ, p.Prime → p ∉ k16S (ellFamilyM ℓ fam) → padicValRat p (Ecurve ℓ).Δ = 0)

/-- **The Tate link of the tower of `E_ℓ`** (every field PROVED, from `ellTatePhi`). -/
def ellTateLink : RealX2.TateLink (ellTowerData ℓ fam hℓ hM W hW hgood) (Ecurve ℓ) where
  res := resKS (k16S (ellFamilyM ℓ fam))
  φ := ellTatePhi _ ℓ hM W hW (two_mem_ellS ℓ fam hℓ) hgood
  φ_surj := ellTatePhi_surjective _ ℓ hM W hW (two_mem_ellS ℓ fam hℓ) hgood
  φ_ker := ellTatePhi_ker _ ℓ hM W hW (two_mem_ellS ℓ fam hℓ) hgood
  φ_equiv := ellTatePhi_equivariant _ ℓ hM W hW (two_mem_ellS ℓ fam hℓ) hgood
  φ_compat := ellTau_ellTatePhi _ ℓ hM W hW (two_mem_ellS ℓ fam hℓ) hgood

end Ell

end ZInQ.Manuscript.RC.Even.AppE

end
