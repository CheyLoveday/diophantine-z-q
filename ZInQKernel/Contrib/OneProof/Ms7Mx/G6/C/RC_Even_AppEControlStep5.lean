import ZInQKernel.Contrib.OneProof.RC.Even.AppEControlStep5
import ZInQKernel.Contrib.OneProof.Ms7Mx.G6.C.RC_Even_AppEControlStep4W

/-! Edition C copy of `ZInQKernel.Contrib.OneProof.RC.Even.AppEControlStep5` (generated): its declarations over the central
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
/-- **The local comparison map of a constituent** (a definition; no free data). -/
def locAddCtrlWNC (P : EllKatoCoreNC K fam x invv invR h1 hloc C eM) (hMk : k16S K.Mk = famS N fam x)
    (hE : EtaleGaloisExactE K.Mk)
    (hB : ∀ n, EtaleGaloisCqBij K.Mk hE (towerCq (k16S K.Mk) (ellE ℓ (fam.h x)) n) 1)
    (hπ : etaleGaloisLocPi K.Mk = locMap (k16S K.Mk) 2) :
    ctrlYNC P →+ (sysLoc (famS N fam x) (ellE ℓ (fam.h x)) invv invR hloc
      (placeTwo _ (two_mem_ellS hNp.ne_zero (fam.h x) (unusedPrimes fam.support (fam.h x))))).L :=
  locCmpOf ℓ (fam.h x) K.Mk (famS N fam x) hMk P.hM (ecurveTwistZ ℓ (fam.h x))
    (ecurveTwistZ_map ℓ (fam.h x)) (two_mem_ellS hNp.ne_zero (fam.h x) (unusedPrimes fam.support (fam.h x)))
    (hgood_ell hℓ hNp (fam.sqfree x).ne_zero (unusedPrimes fam.support (fam.h x)))
    (ctrlCharEmb P.D P.s) (ctrlCharEmb_sq P.hs2) (ctrlCharEmb_ne_zero P.hs) hE hB invv invR h1 hloc hπ

/-- **The square (d1) at a constituent** (PROVED): `resv₂ (eM (spAdd y)) = locAdd y`. -/
theorem hd1CtrlNC (P : EllKatoCoreNC K fam x invv invR h1 hloc C eM) (hMk : k16S K.Mk = famS N fam x)
    (hE : EtaleGaloisExactE K.Mk)
    (hB : ∀ n, EtaleGaloisCqBij K.Mk hE (towerCq (k16S K.Mk) (ellE ℓ (fam.h x)) n) 1)
    (hπ : etaleGaloisLocPi K.Mk = locMap (k16S K.Mk) 2) (y : ctrlYNC P) :
    (resv (famS N fam x) (ellE ℓ (fam.h x)) invv invR hloc h1
      (placeTwo _ (two_mem_ellS hNp.ne_zero (fam.h x) (unusedPrimes fam.support (fam.h x))))).lim
        (eM (spAddCtrlWNC P hMk hE hB y)) = locAddCtrlWNC P hMk hE hB hπ y :=
  (congrArg (resv (famS N fam x) (ellE ℓ (fam.h x)) invv invR hloc h1
      (placeTwo _ (two_mem_ellS hNp.ne_zero (fam.h x) (unusedPrimes fam.support (fam.h x))))).lim
    (eM.apply_symm_apply _)).trans
    (hd1Of ℓ (fam.h x) K.Mk (famS N fam x) hMk P.hM (ecurveTwistZ ℓ (fam.h x))
      (ecurveTwistZ_map ℓ (fam.h x)) (two_mem_ellS hNp.ne_zero (fam.h x) (unusedPrimes fam.support (fam.h x)))
      (hgood_ell hℓ hNp (fam.sqfree x).ne_zero (unusedPrimes fam.support (fam.h x)))
      (ctrlCharEmb P.D P.s) (ctrlCharEmb_sq P.hs2) (ctrlCharEmb_ne_zero P.hs) hE hB invv invR h1 hloc hπ y)

/-- **The inputs of steps 4–5 with no free maps** (a definition): `spAdd := spAddCtrlWNC`,
`locAdd := locAddCtrlWNC`, `hd1 := hd1CtrlNC`; the remaining field `hTr` is the TRANSCRIPTION (parts (c), (e)). -/
def ellKatoStep45OfCmpNC (P : EllKatoCoreNC K fam x invv invR h1 hloc C eM) (hMk : k16S K.Mk = famS N fam x)
    (hE : EtaleGaloisExactE K.Mk)
    (hB : ∀ n, EtaleGaloisCqBij K.Mk hE (towerCq (k16S K.Mk) (ellE ℓ (fam.h x)) n) 1)
    (hπ : etaleGaloisLocPi K.Mk = locMap (k16S K.Mk) 2)
    (hTr : ((2 : ℚ_[2]) ^ cE)⁻¹ * ellDexpNC K fam x invv invR hloc P.hM
      (locAddCtrlWNC P hMk hE hB hπ (ctrlyDNC P)) = P.κ) :
    EllKatoStep45NC P where
  spAdd := spAddCtrlWNC P hMk hE hB
  locAdd := locAddCtrlWNC P hMk hE hB hπ
  hd1 := hd1CtrlNC P hMk hE hB hπ
  hTr := hTr

/-- **The cp11 constituent from the core, with no free comparison maps** (a definition): the comparison inputs
are `hE` (OPEN), `hB` (Milne ADT II 2.9, PRINTED + TRANSCRIPTION), `hπ` (the decomposition; a theorem in the v2
embedding world; never a binder of an assembled theorem in the current world), `hMk` (PROVED at the shared level
under `hN6`); the remaining TRANSCRIPTION is `hTr`. -/
def ellKatoConstituentOfCmpNC (P : EllKatoCoreNC K fam x invv invR h1 hloc C eM)
    (hMk : k16S K.Mk = famS N fam x) (hE : EtaleGaloisExactE K.Mk)
    (hB : ∀ n, EtaleGaloisCqBij K.Mk hE (towerCq (k16S K.Mk) (ellE ℓ (fam.h x)) n) 1)
    (hπ : etaleGaloisLocPi K.Mk = locMap (k16S K.Mk) 2)
    (hTr : ((2 : ℚ_[2]) ^ cE)⁻¹ * ellDexpNC K fam x invv invR hloc P.hM
      (locAddCtrlWNC P hMk hE hB hπ (ctrlyDNC P)) = P.κ)
    (hP : KatoNorm812c P.Z) {e : ℕ} (hK5 : K5Shape K.W.N (familyF fam) e P.Z.c P.Z.ds)
    (FE : ℤ_[2]) (hFE : (FE : ℚ_[2]) = P.FE0) (h2R : ∀ w : C.HR1, (2 : ℤ_[2]) • w = 0) :
    EllKatoConstituentNC K fam x invv invR h1 hloc C eM :=
  ellKatoConstituentOfControlFNC P (ellKatoStep45OfCmpNC P hMk hE hB hπ hTr) hP hK5 FE hFE h2R

end Control

end ZInQ.Manuscript.RC.Even.ExpStar
