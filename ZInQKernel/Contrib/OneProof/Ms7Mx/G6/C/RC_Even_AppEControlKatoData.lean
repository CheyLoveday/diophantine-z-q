import ZInQKernel.Contrib.OneProof.RC.Even.AppEControlKatoData
import ZInQKernel.Contrib.OneProof.Ms7Mx.G6.C.RC_Even_AppEControlSkeleton

/-! Edition C copy of `ZInQKernel.Contrib.OneProof.RC.Even.AppEControlKatoData` (generated): its declarations over the central
normalization, over the restated one (suffix `NC`), with the edition's patch records. -/

attribute [local instance] ZInQ.Manuscript.RC.Even.ExpStar.EllControlDataNC.instY
attribute [local instance] ZInQ.Manuscript.RC.Even.ExpStar.EllControlDataNC.modY

universe u v w
noncomputable section
namespace ZInQ.Manuscript.RC.Even.ExpStar

open CategoryTheory Limits Abelian ZInQ.Contrib.EtaleFieldGalois ZInQ.Contrib.HochschildSerre
  ZInQ.Contrib.GaloisPT ZInQ.Contrib.CloudB3RC53 ZInQ.Manuscript.RC.KatoSupport
  ZInQ.Contrib.K16KatoModular ZInQ.Manuscript.RC.Even.AppE ZInQ.Contrib.K16CoeffSheaf
attribute [local instance] gsDataSDecEq hasExt_gp2 omegaDecEq FinSys.md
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

/-- The character of `√h` at the constituent (a definition). -/
abbrev ctrlχNC (P : EllKatoCoreNC K fam x invv invR h1 hloc C eM) : Gal(katoGTOmega/ℚ) →* ℤˣ :=
  ctrlCharChi P.D P.s P.hs ((fam.h x : ℤ) : ℚ) P.hs2

theorem ctrlχ_isOpenNC (P : EllKatoCoreNC K fam x invv invR h1 hloc C eM) :
    IsOpen ((ctrlχNC P).ker : Set Gal(katoGTOmega/ℚ)) :=
  ctrlCharChi_isOpen_ker P.D P.s P.hs _ P.hs2

/-- The odd level `d = |h|` (a definition). -/
abbrev ctrlDNC (_P : EllKatoCoreNC K fam x invv invR h1 hloc C eM) : ℕ+ :=
  ctrlCharOddLevel (fam.h x) (fam.sqfree x).ne_zero

/-- The odd part `ψ` of the character (a definition). -/
abbrev ctrlψNC (P : EllKatoCoreNC K fam x invv invR h1 hloc C eM) : (ZMod (ctrlDNC P))ˣ →* ℤˣ :=
  ctrlCharPsiOdd P.D P.s P.hs (fam.h x) P.hs2 (fam.sqfree x) (fam.odd x)

/-- The odd Galois part `χo` (a definition). -/
abbrev ctrlχoNC (P : EllKatoCoreNC K fam x invv invR h1 hloc C eM) : Gal(katoGTOmega/ℚ) →* ℤˣ :=
  ctrlCharChiOdd P.D P.s P.hs (fam.h x) P.hs2 (fam.sqfree x) (fam.odd x)

/-- The dyadic part `ψ₂` (a definition). -/
abbrev ctrlψ₂NC (P : EllKatoCoreNC K fam x invv invR h1 hloc C eM) : FullGroup 1 →* ℤˣ :=
  ctrlCharPsi2 P.D P.s P.hs (fam.h x) P.hs2 (fam.sqfree x) (fam.odd x)

/-- The module of specialized classes at the constituent (a definition). -/
abbrev ctrlYNC (P : EllKatoCoreNC K fam x invv invR h1 hloc C eM) : Type :=
  ↥(katoSpLim K.Mk (concτA (Ecurve ℓ) (ctrlχNC P) (ctrlχ_isOpenNC P)))

/-- The specialized dyadic class at the odd level (a definition). -/
def ctrlyDNC (P : EllKatoCoreNC K fam x invv invR h1 hloc C eM) : ctrlYNC P :=
  katoSpecialize K.Mk (concτA (Ecurve ℓ) (ctrlχNC P) (ctrlχ_isOpenNC P))
    (katoGL_concA_tors (Ecurve ℓ) (ctrlχNC P) (ctrlχ_isOpenNC P))
    (katoZDDyNat P.Z (ctrlχoNC P) (ctrlCharChiOdd_isOpen_ker P.D P.s P.hs (fam.h x) P.hs2 (fam.sqfree x)
      (fam.odd x)) (ctrlψ₂NC P) (ctrlχNC P) (ctrlχ_isOpenNC P)
      (ctrl_hfac' P) (ctrlDNC P) (ctrlψNC P)
      (ctrlCharChiOdd_apply P.D P.s P.hs (fam.h x) P.hs2 (fam.sqfree x) (fam.odd x)))
where
  /-- `χ = χo · (ψ₂ ∘ κ₈)` at the constituent. -/
  ctrl_hfac' (P : EllKatoCoreNC K fam x invv invR h1 hloc C eM) :
      ∀ σ : Gal(katoGTOmega/ℚ), ctrlχNC P σ = ctrlχoNC P σ * katoDyChar (ctrlψ₂NC P) σ :=
    ctrlChar_hfac P.D P.s P.hs (fam.h x) P.hs2 (fam.sqfree x) (fam.odd x)

/-- **The inputs of steps 4 and 5 and the transcription** (module docstring): the comparison maps of the
specialized module with the six-term global and local modules, the global–local square (d1), and the
TRANSCRIPTION `hTr` (parts (c) and (e)) at the specialized dyadic class of the odd level. -/
structure EllKatoStep45NC (P : EllKatoCoreNC K fam x invv invR h1 hloc C eM) where
  /-- the global comparison -/
  spAdd : ctrlYNC P →+ C.M
  /-- the local comparison at `2` -/
  locAdd : ctrlYNC P →+ (sysLoc (famS N fam x) (ellE ℓ (fam.h x)) invv invR hloc
    (placeTwo _ (two_mem_ellS hNp.ne_zero (fam.h x) (unusedPrimes fam.support (fam.h x))))).L
  /-- part (d1): the global–local square -/
  hd1 : ∀ y, (resv (famS N fam x) (ellE ℓ (fam.h x)) invv invR hloc h1
    (placeTwo _ (two_mem_ellS hNp.ne_zero (fam.h x) (unusedPrimes fam.support (fam.h x))))).lim
      (eM (spAdd y)) = locAdd y
  /-- the remaining TRANSCRIPTION (parts (c) and (e)) -/
  hTr : ((2 : ℚ_[2]) ^ cE)⁻¹ * ellDexpNC K fam x invv invR hloc P.hM (locAdd (ctrlyDNC P)) = P.κ

end Control

end ZInQ.Manuscript.RC.Even.ExpStar
