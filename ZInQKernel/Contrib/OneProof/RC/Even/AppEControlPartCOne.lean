import ZInQKernel.Contrib.OneProof.RC.Even.AppEControlPartC
import ZInQKernel.Contrib.OneProof.EtaleGaloisLocRUBetaTheta

/-!
# Theorem 5.3, Lane RC11-even, App E lane (d): part (c) of `hTr` with one DERIVABLE row (v2)

The étale–Galois lane's `katoRUBetaThetaAgree_proof` proves the sheaf identity `KatoRUBetaThetaAgree M X` for every
`X`, so the second named row of the part-(c) reduction (cp19) is discharged:

* `hTr_of_native_one` (PROVED): `hTr` from `EtaleGaloisRUCompat` (L*, DERIVABLE-NOT-YET-PROVED) and the (e)
  TRANSCRIPTION `NativeExpStarIdentification`;
* `ellKatoConstituentOfCmpV2d` (a definition): the cp11 constituent with inputs `hMk`, `hE`, `hB`, the one DERIVABLE row
  `hRUC`, the (e) TRANSCRIPTION `he`, and the K3 / normalization data of cp12c.

So the zloc TRANSCRIPTION of part (c) is REPLACED by ONE DERIVABLE row, `EtaleGaloisRUCompat` (not removed).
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

/-- **`hTr` from L* and (e)** (PROVED): `KatoRUBetaThetaAgree` is discharged by `katoRUBetaThetaAgree_proof`. -/
theorem hTr_of_native_one (P : EllKatoCore K fam x invv invR h1 hloc C eM)
    (hMk : k16S K.Mk = famS N fam x) (hE : EtaleGaloisExactE K.Mk)
    (hB : ∀ n, EtaleGaloisCqBij K.Mk hE (towerCq (k16S K.Mk) (ellE ℓ (fam.h x)) n) 1)
    (hRUC : ∀ m, EtaleGaloisRUCompat K.Mk 1
      ((k16SModuleSheaf K.Mk).obj (towerCq (k16S K.Mk) (ellE ℓ (fam.h x)) m)))
    (he : NativeExpStarIdentification P hMk) :
    ((2 : ℚ_[2]) ^ cE)⁻¹ * ellDexp K fam x invv invR hloc P.hM
      (locAddCtrlV2 P hMk hE hB (ctrlyD P)) = P.κ :=
  hTr_of_native P hMk hE hB hRUC (fun _ => katoRUBetaThetaAgree_proof K.Mk _) he

/-- **The cp11 constituent with part (c) reduced to L*** (a definition): inputs `hMk`, `hE` (OPEN), `hB` (PRINTED +
TRANSCRIPTION), the one DERIVABLE row `hRUC` (`EtaleGaloisRUCompat`), the (e) TRANSCRIPTION `he`, and the K3 /
normalization data of cp12c. -/
def ellKatoConstituentOfCmpV2d (P : EllKatoCore K fam x invv invR h1 hloc C eM)
    (hMk : k16S K.Mk = famS N fam x) (hE : EtaleGaloisExactE K.Mk)
    (hB : ∀ n, EtaleGaloisCqBij K.Mk hE (towerCq (k16S K.Mk) (ellE ℓ (fam.h x)) n) 1)
    (hRUC : ∀ m, EtaleGaloisRUCompat K.Mk 1
      ((k16SModuleSheaf K.Mk).obj (towerCq (k16S K.Mk) (ellE ℓ (fam.h x)) m)))
    (he : NativeExpStarIdentification P hMk)
    (hP : KatoNorm812c P.Z) {e : ℕ} (hK5 : K5Shape K.W.N (familyF fam) e P.Z.c P.Z.ds)
    (FE : ℤ_[2]) (hFE : (FE : ℚ_[2]) = P.FE0) (h2R : ∀ w : C.HR1, (2 : ℤ_[2]) • w = 0) :
    EllKatoConstituent K fam x invv invR h1 hloc C eM :=
  ellKatoConstituentOfCmpV2c P hMk hE hB hRUC (fun _ => katoRUBetaThetaAgree_proof K.Mk _) he hP hK5 FE hFE h2R

/-- The constructed constituent is the V2 one (by definition). -/
theorem ellKatoConstituentOfCmpV2d_eq (P : EllKatoCore K fam x invv invR h1 hloc C eM)
    (hMk : k16S K.Mk = famS N fam x) (hE : EtaleGaloisExactE K.Mk)
    (hB : ∀ n, EtaleGaloisCqBij K.Mk hE (towerCq (k16S K.Mk) (ellE ℓ (fam.h x)) n) 1)
    (hRUC : ∀ m, EtaleGaloisRUCompat K.Mk 1
      ((k16SModuleSheaf K.Mk).obj (towerCq (k16S K.Mk) (ellE ℓ (fam.h x)) m)))
    (he : NativeExpStarIdentification P hMk)
    (hP : KatoNorm812c P.Z) {e : ℕ} (hK5 : K5Shape K.W.N (familyF fam) e P.Z.c P.Z.ds)
    (FE : ℤ_[2]) (hFE : (FE : ℚ_[2]) = P.FE0) (h2R : ∀ w : C.HR1, (2 : ℤ_[2]) • w = 0) :
    ellKatoConstituentOfCmpV2d P hMk hE hB hRUC he hP hK5 FE hFE h2R =
      ellKatoConstituentOfCmpV2 P hMk hE hB (hTr_of_native_one P hMk hE hB hRUC he) hP hK5 FE hFE h2R :=
  rfl

end ZInQ.Manuscript.RC.Even.ExpStar
