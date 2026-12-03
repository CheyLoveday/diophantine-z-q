import ZInQKernel.Contrib.OneProof.RC.Even.AppEAssembledEllV27
import ZInQKernel.Contrib.OneProof.Ms7Mx.G6.C.RC_Even_AppEPosElliotTowerLeaves
import ZInQKernel.Contrib.OneProof.Ms7Mx.G6.C.RC_Even_AppEControlNativeNorm
import ZInQKernel.Contrib.OneProof.Ms7Mx.G6.C.RC_Even_AppEAssembledEllV25

/-! Edition C copy of `ZInQKernel.Contrib.OneProof.RC.Even.AppEAssembledEllV27` (generated): its declarations over the central
normalization, over the restated one (suffix `NC`), with the edition's patch records. -/

attribute [local instance] ZInQ.Manuscript.RC.Even.ExpStar.EllControlDataNC.instY
attribute [local instance] ZInQ.Manuscript.RC.Even.ExpStar.EllControlDataNC.modY

universe w
noncomputable section
namespace ZInQ.Manuscript.RC.Even.AssembledV2

open IsLocalRing NumberField
open ZInQ.Manuscript.RC.IwasawaLimit ZInQ.Manuscript.RC.Even ZInQ.Manuscript.RC.Even.Assembled ZInQ.Contrib.K16LocalCone
  ZInQ.Contrib.K16CoeffSheaf ZInQ.Contrib.K16KatoModular ZInQ.Contrib.CloudB3RC53
  ZInQ.Manuscript.RC.KatoSupport ZInQ.Manuscript.RC.K16Shapiro ZInQ.Manuscript.RC.Even.ExpStar
  ZInQ.Manuscript.RC.Even.AppE ZInQ.Contrib.GaloisPT CategoryTheory
  ZInQ.Contrib.EtaleGaloisComparison ZInQ.Contrib.MilneII29Printed
  ZInQ.Manuscript.RC.Even.FamilyCharFac
open scoped TensorProduct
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
attribute [local instance] Nat.fact_prime_two
attribute [local instance high] ZInQ.Contrib.GaloisPT.ksDecEq
attribute [local instance] ZInQ.Manuscript.RC.Even.AppE.zmodTwoAlgebra
  ZInQ.Manuscript.RC.Even.AppE.tensorDistribMulAction
attribute [local instance] tensorTopologicalSpace tensorDiscreteTopology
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
variable (ℓ : ℕ) [NeZero ℓ] {N : ℕ}
attribute [local instance] ellE_isElliptic_fam
section Tie

open CategoryTheory Limits Abelian ZInQ.Contrib.EtaleFieldGalois ZInQ.Contrib.HochschildSerre
/-- The tie `hZ` carries the family node's `f₀ ≠ 0` to the constituent's core (PROVED). -/
theorem f0_ne_zero_of_tieNC {ℓ N : ℕ} {hℓ : ℓ ≠ 0} {hNp : EllPinnedN ℓ N} [(Ecurve ℓ).IsElliptic]
    {L : CentralNormalizationNC (Ecurve ℓ)} {cE : ℕ}
    {K : EllKatoUniformNC ℓ N hℓ hNp L cE} {fam : BinaryFamily N} {x : Fin fam.b → ZMod 2}
    [(ellE ℓ (fam.h x)).IsElliptic]
    {invv : ∀ v : placesS (famS N fam x),
      Ext.{0} (trivialZDisc (GvS _ v)) ((pullbackDisc (φvS _ v)).obj (μS _)) 2 →+ Λ₂}
    {invR : Ext.{0} (trivialZDisc (HrealS (famS N fam x)))
      ((pullbackDisc (subgroupIncl (HrealS _))).obj (μS _)) 2 →+ Λ₂}
    {h1 : (gsDataS (famS N fam x) invv invR).FiniteCohGS}
    {hloc : (gsDataS (famS N fam x) invv invR).FiniteCohLocal}
    {C : CentralLengthGalois}
    {eM : C.M ≃ₗ[ℤ_[2]] ((gsTowerS (famS N fam x) (ellE ℓ (fam.h x)) invv invR).sysH 1 h1).L}
    {P : ExpStar.EllKatoCoreNC K fam x invv invR h1 hloc C eM}
    {Zl : KatoZetaDataLoc K.W K.Mk K.Pd} {zl : Zl.ZlocCoord}
    (hZ : (⟨P.Zl, P.zl⟩ : Σ Z' : KatoZetaDataLoc K.W K.Mk K.Pd, Z'.ZlocCoord) = ⟨Zl.withNativeSpTw ellFac, zl⟩)
    (hSf1 : Module.finrank ℚ (ellNode Zl zl).Sf = 1 ∧ (ellNode Zl zl).f₀ ≠ 0) : P.Z.f₀ ≠ 0 := by
  show ((⟨P.Zl, P.zl⟩ : Σ Z' : KatoZetaDataLoc K.W K.Mk K.Pd, Z'.ZlocCoord).1.toZetaDataWith
    (⟨P.Zl, P.zl⟩ : Σ Z' : KatoZetaDataLoc K.W K.Mk K.Pd, Z'.ZlocCoord).2).f₀ ≠ 0
  generalize (⟨P.Zl, P.zl⟩ : Σ Z' : KatoZetaDataLoc K.W K.Mk K.Pd, Z'.ZlocCoord) = p at hZ ⊢
  subst hZ
  exact hSf1.2

/-- The tie `hZ` carries the family node's lattice index to the constituent's core (PROVED). -/
theorem cE_eq_latIdx_of_tieNC {ℓ N : ℕ} {hℓ : ℓ ≠ 0} {hNp : EllPinnedN ℓ N} [(Ecurve ℓ).IsElliptic]
    {L : CentralNormalizationNC (Ecurve ℓ)} {cE : ℕ}
    {K : EllKatoUniformNC ℓ N hℓ hNp L cE} {fam : BinaryFamily N} {x : Fin fam.b → ZMod 2}
    [(ellE ℓ (fam.h x)).IsElliptic]
    {invv : ∀ v : placesS (famS N fam x),
      Ext.{0} (trivialZDisc (GvS _ v)) ((pullbackDisc (φvS _ v)).obj (μS _)) 2 →+ Λ₂}
    {invR : Ext.{0} (trivialZDisc (HrealS (famS N fam x)))
      ((pullbackDisc (subgroupIncl (HrealS _))).obj (μS _)) 2 →+ Λ₂}
    {h1 : (gsDataS (famS N fam x) invv invR).FiniteCohGS}
    {hloc : (gsDataS (famS N fam x) invv invR).FiniteCohLocal}
    {C : CentralLengthGalois}
    {eM : C.M ≃ₗ[ℤ_[2]] ((gsTowerS (famS N fam x) (ellE ℓ (fam.h x)) invv invR).sysH 1 h1).L}
    {P : ExpStar.EllKatoCoreNC K fam x invv invR h1 hloc C eM}
    {Zl : KatoZetaDataLoc K.W K.Mk K.Pd} {zl : Zl.ZlocCoord}
    (hZ : (⟨P.Zl, P.zl⟩ : Σ Z' : KatoZetaDataLoc K.W K.Mk K.Pd, Z'.ZlocCoord) = ⟨Zl.withNativeSpTw ellFac, zl⟩)
    (hLat : katoLatIdx Zl.L = cE) : cE = katoLatIdx P.Z.L := by
  show cE = katoLatIdx ((⟨P.Zl, P.zl⟩ : Σ Z' : KatoZetaDataLoc K.W K.Mk K.Pd, Z'.ZlocCoord).1.toZetaDataWith
    (⟨P.Zl, P.zl⟩ : Σ Z' : KatoZetaDataLoc K.W K.Mk K.Pd, Z'.ZlocCoord).2).L
  generalize (⟨P.Zl, P.zl⟩ : Σ Z' : KatoZetaDataLoc K.W K.Mk K.Pd, Z'.ZlocCoord) = p at hZ ⊢
  subst hZ
  exact hLat.symm

end Tie

end ZInQ.Manuscript.RC.Even.AssembledV2
