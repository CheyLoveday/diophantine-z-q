import ZInQKernel.Contrib.OneProof.RC.Even.AppEControlStep5V2
import ZInQKernel.Contrib.OneProof.Ms7Mx.G6.C.RC_Even_AppEControlStep5

/-! Edition C copy of `ZInQKernel.Contrib.OneProof.RC.Even.AppEControlStep5V2` (generated): its declarations over the central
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
/-- **The local comparison map of a constituent** (v2; a definition; no free data). -/
def locAddCtrlV2NC (P : EllKatoCoreNC K fam x invv invR h1 hloc C eM) (hMk : k16S K.Mk = famS N fam x)
    (hE : EtaleGaloisExactE K.Mk)
    (hB : ∀ n, EtaleGaloisCqBij K.Mk hE (towerCq (k16S K.Mk) (ellE ℓ (fam.h x)) n) 1) :
    ctrlYNC P →+ (sysLoc (famS N fam x) (ellE ℓ (fam.h x)) invv invR hloc
      (placeTwo _ (two_mem_ellS hNp.ne_zero (fam.h x) (unusedPrimes fam.support (fam.h x))))).L :=
  locAddCtrlWNC P hMk hE hB (etaleGaloisLocPi_eq_locMap K.Mk)

/-- **The inputs of steps 4–5** (v2; a definition): no free maps and no decomposition hypothesis. -/
def ellKatoStep45OfCmpV2NC (P : EllKatoCoreNC K fam x invv invR h1 hloc C eM)
    (hMk : k16S K.Mk = famS N fam x) (hE : EtaleGaloisExactE K.Mk)
    (hB : ∀ n, EtaleGaloisCqBij K.Mk hE (towerCq (k16S K.Mk) (ellE ℓ (fam.h x)) n) 1)
    (hTr : ((2 : ℚ_[2]) ^ cE)⁻¹ * ellDexpNC K fam x invv invR hloc P.hM
      (locAddCtrlV2NC P hMk hE hB (ctrlyDNC P)) = P.κ) :
    EllKatoStep45NC P :=
  ellKatoStep45OfCmpNC P hMk hE hB (etaleGaloisLocPi_eq_locMap K.Mk) hTr

/-- **The cp11 constituent from the core** (v2; a definition): inputs `hMk`, `hE` (OPEN), `hB` (PRINTED +
TRANSCRIPTION), the TRANSCRIPTION `hTr`, and the K3 / normalization data of cp12c. -/
def ellKatoConstituentOfCmpV2NC (P : EllKatoCoreNC K fam x invv invR h1 hloc C eM)
    (hMk : k16S K.Mk = famS N fam x) (hE : EtaleGaloisExactE K.Mk)
    (hB : ∀ n, EtaleGaloisCqBij K.Mk hE (towerCq (k16S K.Mk) (ellE ℓ (fam.h x)) n) 1)
    (hTr : ((2 : ℚ_[2]) ^ cE)⁻¹ * ellDexpNC K fam x invv invR hloc P.hM
      (locAddCtrlV2NC P hMk hE hB (ctrlyDNC P)) = P.κ)
    (hP : KatoNorm812c P.Z) {e : ℕ} (hK5 : K5Shape K.W.N (familyF fam) e P.Z.c P.Z.ds)
    (FE : ℤ_[2]) (hFE : (FE : ℚ_[2]) = P.FE0) (h2R : ∀ w : C.HR1, (2 : ℤ_[2]) • w = 0) :
    EllKatoConstituentNC K fam x invv invR h1 hloc C eM :=
  ellKatoConstituentOfCmpNC P hMk hE hB (etaleGaloisLocPi_eq_locMap K.Mk) hTr hP hK5 FE hFE h2R

section Fields

variable (P : EllKatoCoreNC K fam x invv invR h1 hloc C eM) (hMk : k16S K.Mk = famS N fam x)
  (hE : EtaleGaloisExactE K.Mk)
  (hB : ∀ n, EtaleGaloisCqBij K.Mk hE (towerCq (k16S K.Mk) (ellE ℓ (fam.h x)) n) 1)
  (hTr : ((2 : ℚ_[2]) ^ cE)⁻¹ * ellDexpNC K fam x invv invR hloc P.hM
    (locAddCtrlV2NC P hMk hE hB (ctrlyDNC P)) = P.κ)
  (hP : KatoNorm812c P.Z) {e : ℕ} (hK5 : K5Shape K.W.N (familyF fam) e P.Z.c P.Z.ds)
  (FE : ℤ_[2]) (hFE : (FE : ℚ_[2]) = P.FE0) (h2R : ∀ w : C.HR1, (2 : ℤ_[2]) • w = 0)
/-- The retained class of the constructed constituent (by definition): `z = sp(FE • yF)`, `yF = Sp(katoZDDyNat … D')`. -/
theorem ellKatoConstituentOfCmpV2_zNC :
    (ellKatoConstituentOfCmpV2NC P hMk hE hB hTr hP hK5 FE hFE h2R).z =
      (P.toControlDataF (ellKatoStep45OfCmpV2NC P hMk hE hB hTr) hP hK5 FE hFE).sp
        ((P.toControlDataF (ellKatoStep45OfCmpV2NC P hMk hE hB hTr) hP hK5 FE hFE).FE •
          (P.toControlDataF (ellKatoStep45OfCmpV2NC P hMk hE hB hTr) hP hK5 FE hFE).yF) :=
  rfl

/-- **The constituent with a given lift `b` of `2z`** (a definition): `ellKatoConstituentOfCmpV2NC` with the
chosen lift replaced by a given one. Lifts of `2z` are not unique: they form the coset `b + ℤ₂ • a(t₀)`
(`C.exaπ`, `C.ht₀`), so a consumer that needs a specific lift passes it here. -/
def ellKatoConstituentOfCmpV2'NC (b : C.P)
    (hb : ((C.π b : ↥(LinearMap.ker C.ρ)) : C.M) =
      (2 : ℤ_[2]) • (ellKatoConstituentOfCmpV2NC P hMk hE hB hTr hP hK5 FE hFE h2R).z) :
    EllKatoConstituentNC K fam x invv invR h1 hloc C eM :=
  { ellKatoConstituentOfCmpV2NC P hMk hE hB hTr hP hK5 FE hFE h2R with b := b, hb := hb }

end Fields

end ZInQ.Manuscript.RC.Even.ExpStar
