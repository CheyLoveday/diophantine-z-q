import ZInQKernel.Contrib.OneProof.RC.Even.AppEControlStep4W
import ZInQKernel.Contrib.OneProof.Ms7Mx.G6.C.RC_Even_AppEControlStep4

/-! Edition C copy of `ZInQKernel.Contrib.OneProof.RC.Even.AppEControlStep4W` (generated): its declarations over the central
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
/-- **The global comparison map of a constituent, wired** (a definition; no free data and no abstract
bridge): `eM⁻¹ ∘ globalCmpOf` with the étale–Galois lane's `katoK16HqU_equiv_sheafH`. -/
def spAddCtrlWNC (P : EllKatoCoreNC K fam x invv invR h1 hloc C eM) (hMk : k16S K.Mk = famS N fam x)
    (hE : EtaleGaloisExactE K.Mk)
    (hB : ∀ n, EtaleGaloisCqBij K.Mk hE (towerCq (k16S K.Mk) (ellE ℓ (fam.h x)) n) 1) :
    ctrlYNC P →+ C.M :=
  spAddCtrlNC P hMk (katoK16HqU_equiv_sheafH K.Mk 1)
    (fun f y => katoK16HqU_equiv_sheafH_natural K.Mk 1 f y) hE hB

omit [(ellE ℓ (fam.h x)).IsElliptic] in
/-- **`prime(2·M_k) = famS` at the shared level `M_k = ellFamilyM ℓ fam`** (PROVED, under the consumer
hypothesis `prime(N) ⊆ prime(6ℓ)`). -/
theorem hMk_ellFamilyMNC (hMk0 : K.Mk = ellFamilyM ℓ fam) (hN6 : N.primeFactors ⊆ (6 * ℓ).primeFactors) :
    k16S K.Mk = famS N fam x := by
  change (2 * K.Mk).primeFactors = famS N fam x
  rw [hMk0]
  exact primeFactors_two_mul_ellFamilyM hℓ hNp hN6 fam x

end Control

end ZInQ.Manuscript.RC.Even.ExpStar
