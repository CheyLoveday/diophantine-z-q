import ZInQKernel.Contrib.OneProof.RC.Even.AppEControlPartCZero
import ZInQKernel.Contrib.OneProof.EtaleGaloisExactE

/-!
# Theorem 5.3, Lane RC11-even, App E lane (d): the constructor with the right exactness proved (v2)

The étale–Galois lane's `etaleGaloisExactE` proves `EtaleGaloisExactE M` (right exactness of `N ↦ F_N` on discrete
`G_S`-modules) for every `M`, so the input `hE` of the control constructor is discharged:

* `ellKatoConstituentOfCmpV2f` (a definition): `ellKatoConstituentOfCmpV2e` with `hE := etaleGaloisExactE K.Mk`; inputs
  `hMk`, `hB` (Milne ADT II 2.9, PRINTED + TRANSCRIPTION; its binder now refers to the proved `hE`), the (e)
  TRANSCRIPTION `he`, and the K3 / normalization data of cp12c;
* `ellKatoConstituentOfCmpV2f_eq` (rfl).
-/

noncomputable section

namespace ZInQ.Manuscript.RC.Even.ExpStar

open CategoryTheory Limits Abelian ZInQ.Contrib.EtaleFieldGalois ZInQ.Contrib.HochschildSerre
  ZInQ.Contrib.GaloisPT ZInQ.Contrib.CloudB3RC53 ZInQ.Manuscript.RC.KatoSupport
  ZInQ.Contrib.K16KatoModular ZInQ.Manuscript.RC.Even.AppE ZInQ.Contrib.K16CoeffSheaf
  ZInQ.Contrib.EtaleGaloisComparison ZInQ.Contrib.MilneII29Printed

variable {ℓ N : ℕ} {hℓ : ℓ ≠ 0} {hNp : EllPinnedN ℓ N} [(Ecurve ℓ).IsElliptic]
  {L : CentralNormalization (Ecurve ℓ)} {cE : ℕ}
  {K : EllKatoUniform ℓ N hℓ hNp L cE} {fam : BinaryFamily N} {x : Fin fam.b → ZMod 2}
  [(ellE ℓ (fam.h x)).IsElliptic]
  {invv : ∀ v : placesS (famS N fam x),
    Ext.{0} (trivialZDisc (GvS _ v)) ((pullbackDisc (φvS _ v)).obj (μS _)) 2 →+ Λ₂}
  {invR : Ext.{0} (trivialZDisc (HrealS (famS N fam x)))
    ((pullbackDisc (subgroupIncl (HrealS _))).obj (μS _)) 2 →+ Λ₂}
  {h1 : (gsDataS (famS N fam x) invv invR).FiniteCohGS}
  {hloc : (gsDataS (famS N fam x) invv invR).FiniteCohLocal}
  {C : CentralLengthGalois}
  {eM : C.M ≃ₗ[ℤ_[2]] ((gsTowerS (famS N fam x) (ellE ℓ (fam.h x)) invv invR).sysH 1 h1).L}

/-- **The cp11 constituent with the right exactness proved** (a definition): inputs `hMk` (PROVED under `hMk0`, `hN6`),
`hB` (PRINTED + TRANSCRIPTION), the (e) TRANSCRIPTION `he`, and the K3 / normalization data of cp12c. -/
def ellKatoConstituentOfCmpV2f (P : EllKatoCore K fam x invv invR h1 hloc C eM)
    (hMk : k16S K.Mk = famS N fam x)
    (hB : ∀ n, EtaleGaloisCqBij K.Mk (etaleGaloisExactE K.Mk) (towerCq (k16S K.Mk) (ellE ℓ (fam.h x)) n) 1)
    (he : NativeExpStarIdentification P hMk)
    (hP : KatoNorm812c P.Z) {e : ℕ} (hK5 : K5Shape K.W.N (familyF fam) e P.Z.c P.Z.ds)
    (FE : ℤ_[2]) (hFE : (FE : ℚ_[2]) = P.FE0) (h2R : ∀ w : C.HR1, (2 : ℤ_[2]) • w = 0) :
    EllKatoConstituent K fam x invv invR h1 hloc C eM :=
  ellKatoConstituentOfCmpV2e P hMk (etaleGaloisExactE K.Mk) hB he hP hK5 FE hFE h2R

/-- The constructed constituent is the V2 one (by definition). -/
theorem ellKatoConstituentOfCmpV2f_eq (P : EllKatoCore K fam x invv invR h1 hloc C eM)
    (hMk : k16S K.Mk = famS N fam x)
    (hB : ∀ n, EtaleGaloisCqBij K.Mk (etaleGaloisExactE K.Mk) (towerCq (k16S K.Mk) (ellE ℓ (fam.h x)) n) 1)
    (he : NativeExpStarIdentification P hMk)
    (hP : KatoNorm812c P.Z) {e : ℕ} (hK5 : K5Shape K.W.N (familyF fam) e P.Z.c P.Z.ds)
    (FE : ℤ_[2]) (hFE : (FE : ℚ_[2]) = P.FE0) (h2R : ∀ w : C.HR1, (2 : ℤ_[2]) • w = 0) :
    ellKatoConstituentOfCmpV2f P hMk hB he hP hK5 FE hFE h2R =
      ellKatoConstituentOfCmpV2 P hMk (etaleGaloisExactE K.Mk) hB
        (hTr_of_native_zero P hMk (etaleGaloisExactE K.Mk) hB he) hP hK5 FE hFE h2R :=
  rfl

end ZInQ.Manuscript.RC.Even.ExpStar
