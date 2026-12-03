import ZInQKernel.Contrib.OneProof.RC.Even.AppEAssembledEllV1
import ZInQKernel.Contrib.OneProof.Ms7Mx.G6.C.RC_Even_AppEAssembledEllGen
import ZInQKernel.Contrib.OneProof.Ms7Mx.G6.C.RC_Even_AppEAssembledEllConst

/-! Edition C copy of `ZInQKernel.Contrib.OneProof.RC.Even.AppEAssembledEllV1` (generated): its declarations over the central
normalization, over the restated one (suffix `NC`), with the edition's patch records. -/

universe w
noncomputable section
namespace ZInQ.Manuscript.RC.Even.Assembled

open IsLocalRing NumberField
open ZInQ.Manuscript.RC.IwasawaLimit ZInQ.Manuscript.RC.Even ZInQ.Contrib.K16LocalCone
  ZInQ.Contrib.K16CoeffSheaf ZInQ.Contrib.K16KatoModular ZInQ.Contrib.CloudB3RC53
  ZInQ.Manuscript.RC.KatoSupport ZInQ.Manuscript.RC.K16Shapiro ZInQ.Manuscript.RC.Even.ExpStar
  ZInQ.Manuscript.RC.Even.AppE ZInQ.Contrib.GaloisPT CategoryTheory
attribute [local instance] katoOddPlaceStrict_faithfulSMul_fractionRing katoOddPlaceFracAlgebra
  katoGapAResidueTowerAlgebra katoGapAResidueAlgebra
  katoGapAΩAlgebra katoGapAΩ_isScalarTower katoGapAΩ'FracAlgebra katoGapAΩ'StrictAlgebra
  katoGapAΩ'_isScalarTowerFrac katoGapAΩ'_isScalarTowerStrict katoGapAΩ_isSeparableHensel
  katoK16ConcΩField katoK16ConcΩ'Field katoK16ConcΩResAlgebra katoK16ConcΩ'FracStrictAlgebra
  katoK16ConcΩ_isSepClosure katoK16ConcΩ'_isSepClosure katoK16ConcΩ_isSepClosed
  katoK16ConcΩ'_isSepClosed k16Place_compactSpace k16Place_t2Space k16Place_totallyDisconnectedSpace
attribute [local instance] katoK16EllM_neZero katoK16Ell_isElliptic katoEllNeZero katoEllFNeZero
attribute [local instance] KatoNewformRep.acg KatoNewformRep.modQ KatoNewformRep.modZ
  KatoNewformRep.tower KatoNewformRep.fin
attribute [local instance] katoNAAlgOfCyc katoNAAlgLamOfCyc katoELAtPrimeAlgebra
variable (ℓ : ℕ) [NeZero ℓ] {N : ℕ}
attribute [local instance] ellE_isElliptic_fam
/-- `0 ≤ K.CE` (PROVED). -/
theorem ellKato_CE_nonnegNC {hNp : EllPinnedN ℓ N} {L : CentralNormalizationNC (Ecurve ℓ)} {cE : ℕ}
    (K : EllKatoUniformNC ℓ N (NeZero.ne ℓ) hNp L cE) : 0 ≤ K.CE := by
  unfold EllKatoUniformNC.CE
  positivity

/-- `0 ≤ K.Ce` (PROVED). -/
theorem ellKato_Ce_nonnegNC {hNp : EllPinnedN ℓ N} {L : CentralNormalizationNC (Ecurve ℓ)} {cE : ℕ}
    (K : EllKatoUniformNC ℓ N (NeZero.ne ℓ) hNp L cE) : 0 ≤ K.Ce := by
  unfold EllKatoUniformNC.Ce
  positivity

end ZInQ.Manuscript.RC.Even.Assembled
