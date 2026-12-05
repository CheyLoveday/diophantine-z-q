import ZInQKernel.Contrib.OneProof.RC.Even.AppEControlStep4
import ZInQKernel.Contrib.OneProof.Ms7Mx.G6.C.RC_Even_AppEControlKatoDataF

/-! Edition C copy of `ZInQKernel.Contrib.OneProof.RC.Even.AppEControlStep4` (generated): its declarations over the central
normalization, over the restated one (suffix `NC`), with the edition's patch records. -/

attribute [local instance] ZInQ.Manuscript.RC.Even.ExpStar.EllControlDataNC.instY
attribute [local instance] ZInQ.Manuscript.RC.Even.ExpStar.EllControlDataNC.modY

universe u
noncomputable section
namespace ZInQ.Manuscript.RC.Even.ExpStar

open CategoryTheory Limits Abelian ZInQ.Contrib.EtaleFieldGalois ZInQ.Contrib.HochschildSerre
  ZInQ.Contrib.GaloisPT ZInQ.Contrib.CloudB3RC53 ZInQ.Manuscript.RC.KatoSupport
  ZInQ.Contrib.K16KatoModular ZInQ.Manuscript.RC.Even.AppE ZInQ.Contrib.K16CoeffSheaf
  ZInQ.Contrib.EtaleGaloisComparison ZInQ.Contrib.MilneII29Printed

variable {ℓ N : ℕ} {hℓ : ℓ ≠ 0} {hNp : EllPinnedN ℓ N} [(Ecurve ℓ).IsElliptic]
  {L : CentralNormalizationNC (Ecurve ℓ)} {cE : ℕ}
section Control

variable {K : EllKatoUniformNC ℓ N hℓ hNp L cE} {fam : BinaryFamily N} {x : Fin fam.b → ZMod 2}
  [(ellE ℓ (fam.h x)).IsElliptic]
  {invv : ∀ v : placesS (famS N fam x),
    Ext.{0} (trivialZDisc (GvS _ v)) ((pullbackDisc (φvS _ v)).obj (μS _)) 2 →+ Λ₂}
  {invR : Ext.{0} (trivialZDisc (HrealS (famS N fam x)))
    ((pullbackDisc (subgroupIncl (HrealS _))).obj (μS _)) 2 →+ Λ₂}
  {h1 : (gsDataS (famS N fam x) invv invR).FiniteCohGS}
  {hloc : (gsDataS (famS N fam x) invv invR).FiniteCohLocal}
  {C : CentralLengthGalois}
  {eM : C.M ≃ₗ[ℤ_[2]] ((gsTowerS (famS N fam x) (ellE ℓ (fam.h x)) invv invR).sysH 1 h1).L}
/-- **The global comparison map of a constituent** (a definition; no free data): the specialized module
`ctrlYNC P` is carried to `C.M` by `eM⁻¹ ∘ globalCmpOf`, at Kato's level `M_k` with `prime(2·M_k) = famS`. -/
def spAddCtrlNC (P : EllKatoCoreNC K fam x invv invR h1 hloc C eM) (hMk : k16S K.Mk = famS N fam x)
    (bridge : ∀ F : Sheaf (katoTowU K.Mk).smallEtaleTopology AddCommGrpCat.{0},
      (katoK16HqU ℚ K.Mk 1).obj F ≃+ Sheaf.H F 1)
    (hnat : ∀ {F F' : Sheaf (katoTowU K.Mk).smallEtaleTopology AddCommGrpCat.{0}} (f : F ⟶ F')
      (y : (katoK16HqU ℚ K.Mk 1).obj F), bridge F' (((katoK16HqU ℚ K.Mk 1).map f).hom y) =
        Sheaf.H.map f 1 (bridge F y))
    (hE : EtaleGaloisExactE K.Mk)
    (hB : ∀ n, EtaleGaloisCqBij K.Mk hE (towerCq (k16S K.Mk) (ellE ℓ (fam.h x)) n) 1) :
    ctrlYNC P →+ C.M :=
  (eM.symm.toAddEquiv.toAddMonoidHom).comp
    (globalCmpOf ℓ (fam.h x) K.Mk bridge hnat (famS N fam x) hMk P.hM (ecurveTwistZ ℓ (fam.h x))
      (ecurveTwistZ_map ℓ (fam.h x)) (two_mem_ellS hNp.ne_zero (fam.h x) (unusedPrimes fam.support (fam.h x)))
      (hgood_ell hℓ hNp (fam.sqfree x).ne_zero (unusedPrimes fam.support (fam.h x)))
      (ctrlCharEmb P.D P.s) (ctrlCharEmb_sq P.hs2) (ctrlCharEmb_ne_zero P.hs) hE hB invv invR
      h1).toAddMonoidHom

end Control

end ZInQ.Manuscript.RC.Even.ExpStar
