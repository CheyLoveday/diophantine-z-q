import ZInQKernel.Contrib.OneProof.RC.Even.AppEControlPartCOne
import ZInQKernel.Contrib.OneProof.EtaleGaloisRUCompatProof

/-!
# Theorem 5.3, Lane RC11-even, App E lane (d): part (c) of `hTr` closed (v2)

The étale–Galois lane's `etaleGaloisRUCompat` proves L* (`EtaleGaloisRUCompat M q F`, i.e.
`katoRUSheafH M q F = katoRUExt M q F`) for every sheaf `F`; with `katoRUBetaThetaAgree_proof` (cp21) both named rows of
the part-(c) reduction are discharged:

* `hTr_of_native_zero` (PROVED): `hTr` from the (e) TRANSCRIPTION `NativeExpStarIdentification` alone;
* `ellKatoConstituentOfCmpV2e` (a definition): the cp11 constituent with inputs `hMk`, `hE`, `hB`, the (e)
  TRANSCRIPTION `he`, and the K3 / normalization data of cp12c.

So part (c) of `hTr` is PROVED (the zloc TRANSCRIPTION is removed); `hTr` is reduced to the dual-exponential
identification (e) on the native class.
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

/-- **`hTr` from (e) alone** (PROVED): L* is discharged by `etaleGaloisRUCompat`, `KatoRUBetaThetaAgree` by
`katoRUBetaThetaAgree_proof`. -/
theorem hTr_of_native_zero (P : EllKatoCore K fam x invv invR h1 hloc C eM)
    (hMk : k16S K.Mk = famS N fam x) (hE : EtaleGaloisExactE K.Mk)
    (hB : ∀ n, EtaleGaloisCqBij K.Mk hE (towerCq (k16S K.Mk) (ellE ℓ (fam.h x)) n) 1)
    (he : NativeExpStarIdentification P hMk) :
    ((2 : ℚ_[2]) ^ cE)⁻¹ * ellDexp K fam x invv invR hloc P.hM
      (locAddCtrlV2 P hMk hE hB (ctrlyD P)) = P.κ :=
  hTr_of_native_one P hMk hE hB (fun _ => etaleGaloisRUCompat K.Mk 1 _) he

/-- **The cp11 constituent with part (c) closed** (a definition): inputs `hMk` (PROVED under `hMk0`, `hN6`), `hE`
(OPEN), `hB` (PRINTED + TRANSCRIPTION), the (e) TRANSCRIPTION `he`, and the K3 / normalization data of cp12c. -/
def ellKatoConstituentOfCmpV2e (P : EllKatoCore K fam x invv invR h1 hloc C eM)
    (hMk : k16S K.Mk = famS N fam x) (hE : EtaleGaloisExactE K.Mk)
    (hB : ∀ n, EtaleGaloisCqBij K.Mk hE (towerCq (k16S K.Mk) (ellE ℓ (fam.h x)) n) 1)
    (he : NativeExpStarIdentification P hMk)
    (hP : KatoNorm812c P.Z) {e : ℕ} (hK5 : K5Shape K.W.N (familyF fam) e P.Z.c P.Z.ds)
    (FE : ℤ_[2]) (hFE : (FE : ℚ_[2]) = P.FE0) (h2R : ∀ w : C.HR1, (2 : ℤ_[2]) • w = 0) :
    EllKatoConstituent K fam x invv invR h1 hloc C eM :=
  ellKatoConstituentOfCmpV2d P hMk hE hB (fun _ => etaleGaloisRUCompat K.Mk 1 _) he hP hK5 FE hFE h2R

/-- The constructed constituent is the V2 one (by definition). -/
theorem ellKatoConstituentOfCmpV2e_eq (P : EllKatoCore K fam x invv invR h1 hloc C eM)
    (hMk : k16S K.Mk = famS N fam x) (hE : EtaleGaloisExactE K.Mk)
    (hB : ∀ n, EtaleGaloisCqBij K.Mk hE (towerCq (k16S K.Mk) (ellE ℓ (fam.h x)) n) 1)
    (he : NativeExpStarIdentification P hMk)
    (hP : KatoNorm812c P.Z) {e : ℕ} (hK5 : K5Shape K.W.N (familyF fam) e P.Z.c P.Z.ds)
    (FE : ℤ_[2]) (hFE : (FE : ℚ_[2]) = P.FE0) (h2R : ∀ w : C.HR1, (2 : ℤ_[2]) • w = 0) :
    ellKatoConstituentOfCmpV2e P hMk hE hB he hP hK5 FE hFE h2R =
      ellKatoConstituentOfCmpV2 P hMk hE hB (hTr_of_native_zero P hMk hE hB he) hP hK5 FE hFE h2R :=
  rfl

end ZInQ.Manuscript.RC.Even.ExpStar
