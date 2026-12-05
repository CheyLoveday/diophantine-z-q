import ZInQKernel.Contrib.OneProof.RC.Even.AppEControlPartCOne
import ZInQKernel.Contrib.OneProof.Ms7Mx.G6.C.RC_Even_AppEControlPartC

/-! Edition C copy of `ZInQKernel.Contrib.OneProof.RC.Even.AppEControlPartCOne` (generated): its declarations over the central
normalization, over the restated one (suffix `NC`), with the edition's patch records. -/

attribute [local instance] ZInQ.Manuscript.RC.Even.ExpStar.EllControlDataNC.instY
attribute [local instance] ZInQ.Manuscript.RC.Even.ExpStar.EllControlDataNC.modY

noncomputable section
namespace ZInQ.Manuscript.RC.Even.ExpStar

open CategoryTheory Limits Abelian ZInQ.Contrib.EtaleFieldGalois ZInQ.Contrib.HochschildSerre
  ZInQ.Contrib.GaloisPT ZInQ.Contrib.CloudB3RC53 ZInQ.Manuscript.RC.KatoSupport
  ZInQ.Contrib.K16KatoModular ZInQ.Manuscript.RC.Even.AppE ZInQ.Contrib.K16CoeffSheaf
  ZInQ.Contrib.EtaleGaloisComparison ZInQ.Contrib.MilneII29Printed
variable {ℓ N : ℕ} {hℓ : ℓ ≠ 0} {hNp : EllPinnedN ℓ N} [(Ecurve ℓ).IsElliptic]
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
/-- **`hTr` from L* and (e)** (PROVED): `KatoRUBetaThetaAgree` is discharged by `katoRUBetaThetaAgree_proof`. -/
theorem hTr_of_native_oneNC (P : EllKatoCoreNC K fam x invv invR h1 hloc C eM)
    (hMk : k16S K.Mk = famS N fam x) (hE : EtaleGaloisExactE K.Mk)
    (hB : ∀ n, EtaleGaloisCqBij K.Mk hE (towerCq (k16S K.Mk) (ellE ℓ (fam.h x)) n) 1)
    (hRUC : ∀ m, EtaleGaloisRUCompat K.Mk 1
      ((k16SModuleSheaf K.Mk).obj (towerCq (k16S K.Mk) (ellE ℓ (fam.h x)) m)))
    (he : NativeExpStarIdentificationNC P hMk) :
    ((2 : ℚ_[2]) ^ cE)⁻¹ * ellDexpNC K fam x invv invR hloc P.hM
      (locAddCtrlV2NC P hMk hE hB (ctrlyDNC P)) = P.κ :=
  hTr_of_nativeNC P hMk hE hB hRUC (fun _ => katoRUBetaThetaAgree_proof K.Mk _) he

end ZInQ.Manuscript.RC.Even.ExpStar
