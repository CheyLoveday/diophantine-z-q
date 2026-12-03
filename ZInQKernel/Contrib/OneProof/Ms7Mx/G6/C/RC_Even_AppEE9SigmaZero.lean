import ZInQKernel.Contrib.OneProof.RC.Even.AppEE9SigmaZero
import ZInQKernel.Contrib.OneProof.Ms7Mx.G6.C.RC_Even_AppEControlCentralImage

/-! Edition C copy of `ZInQKernel.Contrib.OneProof.RC.Even.AppEE9SigmaZero` (generated): its declarations over the central
normalization, over the restated one (suffix `NC`), with the edition's patch records. -/

attribute [local instance] ZInQ.Manuscript.RC.Even.ExpStar.EllControlDataNC.instY
attribute [local instance] ZInQ.Manuscript.RC.Even.ExpStar.EllControlDataNC.modY

noncomputable section

namespace ZInQ.Manuscript.RC.Even.ExpStar

open CategoryTheory Limits Abelian ZInQ.Contrib.EtaleFieldGalois ZInQ.Contrib.HochschildSerre
  ZInQ.Contrib.GaloisPT ZInQ.Contrib.CloudB3RC53 ZInQ.Manuscript.RC.KatoSupport
  ZInQ.Contrib.K16KatoModular ZInQ.Manuscript.RC.Even.AppE ZInQ.Contrib.K16CoeffSheaf
  ZInQ.Contrib.EtaleGaloisComparison ZInQ.Contrib.MilneII29Printed ZInQ.Contrib.K16KatoTwist
  ZInQ.Contrib.KatoGaloisCoinduction
open scoped TensorProduct
attribute [local instance] famS.instAddCommGroup famS.instAction e9FamDecEq
  TwTensor.instAddCommGroup TwTensor.instModule TwTensor.instModuleRight
  PosTowerData.instAddCommGroup PosTowerData.instModule PosTowerData.instDistribMulAction
  PosTowerData.instSMulCommClass TwTensor.instDistribMulAction TwTensor.instSMulCommClass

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
/-- The constituent's character is the dyadic twist of `ctrlχoNC` (PROVED, `ctrl_hfac'`), on the Tate module. -/
theorem ctrl_twistRep_dyNC (P : EllKatoCoreNC K fam x invv invR h1 hloc C eM) (σ : Gal(katoGTOmega/ℚ)) :
    katoRTTwistRep (Ecurve ℓ) (ctrlχNC P) σ =
      (((katoDyChar (ctrlψ₂NC P) σ : ℤˣ) : ℤ) : ℤ_[2]) • katoRTTwistRep (Ecurve ℓ) (ctrlχoNC P) σ := by
  ext t
  rw [LinearMap.smul_apply, katoRTTwistRep_apply, katoRTTwistRep_apply, ctrlyDNC.ctrl_hfac' P σ, Units.val_mul,
    Int.cast_mul, smul_smul, mul_comm]

/-- **The σ₀-specialization of the family class through the dyadic-twisted family class** (PROVED): `famCentralYNC`
(KC3: twist after the `ε`-specialization) is `katoSpecialize` of the `ε`-specialization of `katoFamClassDy`
(twist before), by lane (b)'s `katoPsiTwH_natural`. -/
theorem famCentralY_eq_dyNC (P : EllKatoCoreNC K fam x invv invR h1 hloc C eM) {nb : ℕ} (Z : KatoZetaData K.W K.Mk)
    (D : ℕ+) (ψo : (ZMod D)ˣ →* ℤˣ) (ψG : (ZMod D)ˣ →* Multiplicative (Fin nb → ZMod 2))
    (χo : Gal(katoGTOmega/ℚ) →* ℤˣ) (hχo : IsOpen (χo.ker : Set Gal(katoGTOmega/ℚ)))
    (ψ : Gal(katoGTOmega/ℚ) →* Multiplicative (Fin nb → ZMod 2))
    (hψ : IsOpen (ψ.ker : Set Gal(katoGTOmega/ℚ)))
    (hfo : ∀ σ, χo σ = ψo (katoCycD D σ)) (hfG : ∀ σ, ψ σ = ψG (katoCycD D σ))
    (ε : Multiplicative (Fin nb → ZMod 2) →* ℤˣ) (hodd : ∀ σ, (χo * ε.comp ψ) σ = ctrlχoNC P σ)
    (hχ : IsOpen ((χo * katoDyChar (ctrlψ₂NC P)).ker : Set Gal(katoGTOmega/ℚ)))
    (hodd' : ∀ σ, (χo * katoDyChar (ctrlψ₂NC P) * ε.comp ψ) σ = ctrlχNC P σ) :
    famCentralYNC P Z D ψo ψG χo hχo ψ hψ hfo hfG ε hodd =
      katoSpecialize K.Mk (concτA (Ecurve ℓ) (ctrlχNC P) (ctrlχ_isOpenNC P))
        (katoGL_concA_tors (Ecurve ℓ) (ctrlχNC P) (ctrlχ_isOpenNC P))
        (ModuleCat.Hom.hom (katoTwTowerIso K.Mk (ctrlχNC P) (ctrlχ_isOpenNC P)).hom
          (katoNATHMap K.Mk (famRep_cont _ hχ ψ hψ) (katoRTTwistRep_cont (ctrlχNC P) (ctrlχ_isOpenNC P))
            (famSpec_equivariant_of_eq ε (χo * katoDyChar (ctrlψ₂NC P)) ψ (ctrlχNC P) hodd') 1
            (katoFamClassDy Z D ψo ψG χo hχo ψ hψ hfo hfG (ctrlψ₂NC P) hχ))) := by
  have key := katoPsiTwH_natural (ctrlψ₂NC P) (katoDyChar (ctrlψ₂NC P)) (katoDyChar_spec (ctrlψ₂NC P))
    (famRep (E' := Ecurve ℓ) χo ψ) (famRep (E' := Ecurve ℓ) (χo * katoDyChar (ctrlψ₂NC P)) ψ)
    (katoRTTwistRep (Ecurve ℓ) (ctrlχoNC P)) (katoRTTwistRep (Ecurve ℓ) (ctrlχNC P))
    (famRep_mul_smul χo (katoDyChar (ctrlψ₂NC P)) ψ) (ctrl_twistRep_dyNC P)
    (famRep_cont χo hχo ψ hψ) (famRep_cont _ hχ ψ hψ)
    (katoRTTwistRep_cont (ctrlχoNC P)
      (ctrlCharChiOdd_isOpen_ker P.D P.s P.hs (fam.h x) P.hs2 (fam.sqfree x) (fam.odd x)))
    (katoRTTwistRep_cont (ctrlχNC P) (ctrlχ_isOpenNC P))
    (famSpec_equivariant_of_eq ε χo ψ (ctrlχoNC P) hodd)
    (famSpec_equivariant_of_eq ε (χo * katoDyChar (ctrlψ₂NC P)) ψ (ctrlχNC P) hodd') K.Mk 1
    (katoFamClass Z D ψo ψG χo hχo ψ hψ hfo hfG)
  exact congrArg (fun z => katoSpecialize K.Mk (concτA (Ecurve ℓ) (ctrlχNC P) (ctrlχ_isOpenNC P))
    (katoGL_concA_tors (Ecurve ℓ) (ctrlχNC P) (ctrlχ_isOpenNC P))
    (ModuleCat.Hom.hom (katoTwTowerIso K.Mk (ctrlχNC P) (ctrlχ_isOpenNC P)).hom z)) key.symm

/-- **The Kato-side σ₀ coefficient map at level `k`** (a definition): on the diagonal coefficient
`famDiagA k = galCoindTensor (katoGBQ (k+1)) (famTate/2^{k+1})`, the `ε`-specialization `famSpec ε` (to the
constituent's twisted Tate module), the augmentation `galCoindSum` (the trivial character of `Gal(K_{k+1}/ℚ)`), and
Kato's tower isomorphism `T/2^{k+1}(χ) ≅ E[2^{k+1}](χ)`. -/
def e9SigmaFANC (P : EllKatoCoreNC K fam x invv invR h1 hloc C eM) {nb : ℕ}
    (χo : Gal(katoGTOmega/ℚ) →* ℤˣ) (ψ : Gal(katoGTOmega/ℚ) →* Multiplicative (Fin nb → ZMod 2))
    (hψ : IsOpen (ψ.ker : Set Gal(katoGTOmega/ℚ))) (ε : Multiplicative (Fin nb → ZMod 2) →* ℤˣ)
    (hχ : IsOpen ((χo * katoDyChar (ctrlψ₂NC P)).ker : Set Gal(katoGTOmega/ℚ)))
    (hodd' : ∀ σ, (χo * katoDyChar (ctrlψ₂NC P) * ε.comp ψ) σ = ctrlχNC P σ) (k : ℕ) :
    famDiagA (E' := Ecurve ℓ) (χo * katoDyChar (ctrlψ₂NC P)) hχ ψ hψ k ⟶
      concA (Ecurve ℓ) (ctrlχNC P) (ctrlχ_isOpenNC P) (k + 1) :=
  (galCoindTensor (katoGBQ (k + 1)) (katoGBQ_continuous (k + 1))).map
      (katoNATAHom (famRep_cont _ hχ ψ hψ) (katoRTTwistRep_cont (ctrlχNC P) (ctrlχ_isOpenNC P))
        (famSpec_equivariant_of_eq ε (χo * katoDyChar (ctrlψ₂NC P)) ψ (ctrlχNC P) hodd') (k + 1)) ≫
    (galCoindSum (katoGBQ (k + 1)) (katoGBQ_continuous (k + 1))).app
      (katoNATA (ellTate (Ecurve ℓ) katoGTOmega) (katoRTTwistRep (Ecurve ℓ) (ctrlχNC P))
        (katoRTTwistRep_cont (ctrlχNC P) (ctrlχ_isOpenNC P)) (k + 1)) ≫
    (katoNATowerIso (Ecurve ℓ) (ctrlχNC P) (ctrlχ_isOpenNC P) (ellTate (Ecurve ℓ) Qb)
      (katoRTTwistRep (Ecurve ℓ) (ctrlχNC P)) (katoRTLevelEquiv (Ecurve ℓ) (ctrlχNC P) (ctrlχ_isOpenNC P))
      (katoRTLevelEquiv_equivariant (Ecurve ℓ) (ctrlχNC P) (ctrlχ_isOpenNC P))
      (katoRTTwistRep_cont (ctrlχNC P) (ctrlχ_isOpenNC P)) (k + 1)).hom

/-- **The Kato side of H4** (PROVED): the `(k+1)`-st component of the σ₀-specialized family class is the
restriction of `H¹(Y, e9SigmaFANC k)` of KC4a's diagonal route of `katoFamClassDy` at `k`. -/
theorem famCentralY_levelNC (P : EllKatoCoreNC K fam x invv invR h1 hloc C eM) {nb : ℕ} (Z : KatoZetaData K.W K.Mk)
    (D : ℕ+) (ψo : (ZMod D)ˣ →* ℤˣ) (ψG : (ZMod D)ˣ →* Multiplicative (Fin nb → ZMod 2))
    (χo : Gal(katoGTOmega/ℚ) →* ℤˣ) (hχo : IsOpen (χo.ker : Set Gal(katoGTOmega/ℚ)))
    (ψ : Gal(katoGTOmega/ℚ) →* Multiplicative (Fin nb → ZMod 2))
    (hψ : IsOpen (ψ.ker : Set Gal(katoGTOmega/ℚ)))
    (hfo : ∀ σ, χo σ = ψo (katoCycD D σ)) (hfG : ∀ σ, ψ σ = ψG (katoCycD D σ))
    (ε : Multiplicative (Fin nb → ZMod 2) →* ℤˣ) (hodd : ∀ σ, (χo * ε.comp ψ) σ = ctrlχoNC P σ)
    (hχ : IsOpen ((χo * katoDyChar (ctrlψ₂NC P)).ker : Set Gal(katoGTOmega/ℚ)))
    (hodd' : ∀ σ, (χo * katoDyChar (ctrlψ₂NC P) * ε.comp ψ) σ = ctrlχNC P σ) (k : ℕ) :
    (famCentralYNC P Z D ψo ψG χo hχo ψ hψ hfo hfG ε hodd).1 (k + 1) =
      ((katoK16GlobalNatQ ℚ K.Mk 1).app ((katoKOSheaf K.Mk).obj
        (concA (Ecurve ℓ) (ctrlχNC P) (ctrlχ_isOpenNC P) (k + 1)))).hom
        (((katoK16HqY ℚ K.Mk 1).map ((katoKOSheaf K.Mk).map
          (e9SigmaFANC P χo ψ hψ ε hχ hodd' k))).hom
          ((famRouteDiag K.Mk (χo * katoDyChar (ctrlψ₂NC P)) hχ ψ hψ
            (katoFamClassDy Z D ψo ψG χo hχo ψ hψ hfo hfG (ctrlψ₂NC P) hχ)).1 k)) := by
  rw [famCentralY_eq_dyNC P Z D ψo ψG χo hχo ψ hψ hfo hfG ε hodd hχ hodd']
  unfold katoTwTowerIso
  exact katoSpecialize_isoOfTower_map K.Mk (t' := concτA (Ecurve ℓ) (ctrlχNC P) (ctrlχ_isOpenNC P))
    (famRep_cont _ hχ ψ hψ)
    (katoRTTwistRep_cont (ctrlχNC P) (ctrlχ_isOpenNC P))
    (famSpec_equivariant_of_eq ε (χo * katoDyChar (ctrlψ₂NC P)) ψ (ctrlχNC P) hodd')
    (katoGL_concA_tors (Ecurve ℓ) (ctrlχNC P) (ctrlχ_isOpenNC P))
    (katoNATowerIso (Ecurve ℓ) (ctrlχNC P) (ctrlχ_isOpenNC P) (ellTate (Ecurve ℓ) Qb)
      (katoRTTwistRep (Ecurve ℓ) (ctrlχNC P)) (katoRTLevelEquiv (Ecurve ℓ) (ctrlχNC P) (ctrlχ_isOpenNC P))
      (katoRTLevelEquiv_equivariant (Ecurve ℓ) (ctrlχNC P) (ctrlχ_isOpenNC P))
      (katoRTTwistRep_cont (ctrlχNC P) (ctrlχ_isOpenNC P))) _
    (katoFamClassDy Z D ψo ψG χo hχo ψ hψ hfo hfG (ctrlψ₂NC P) hχ) k

/-- **The control map is `eM⁻¹ ∘ globalCmpOf` at the bridge `katoK16HqU_equiv_sheafH`** (PROVED, by definition):
`spAddCtrlWNC` instantiates the comparison with exactly the bridge of the engine's `globalCmpAt_level`. -/
theorem eM_spAddCtrlWNC (P : EllKatoCoreNC K fam x invv invR h1 hloc C eM) (hMk : k16S K.Mk = famS N fam x)
    (hE : EtaleGaloisExactE K.Mk)
    (hB : ∀ n, EtaleGaloisCqBij K.Mk hE (towerCq (k16S K.Mk) (ellE ℓ (fam.h x)) n) 1) (y : ctrlYNC P) :
    eM (spAddCtrlWNC P hMk hE hB y) =
      globalCmpOf ℓ (fam.h x) K.Mk (katoK16HqU_equiv_sheafH K.Mk 1)
        (fun f y => katoK16HqU_equiv_sheafH_natural K.Mk 1 f y) (famS N fam x) hMk P.hM
        (ecurveTwistZ ℓ (fam.h x)) (ecurveTwistZ_map ℓ (fam.h x))
        (two_mem_ellS hNp.ne_zero (fam.h x) (unusedPrimes fam.support (fam.h x)))
        (hgood_ell hℓ hNp (fam.sqfree x).ne_zero (unusedPrimes fam.support (fam.h x)))
        (ctrlCharEmb P.D P.s) (ctrlCharEmb_sq P.hs2) (ctrlCharEmb_ne_zero P.hs) hE hB invv invR h1 y :=
  eM.apply_symm_apply _

/-- **H4 from a morphism of descents** (PROVED): if the Galois-side coefficient map `e9CoeffMap F k ≫ g` and the
Kato-side map `e9SigmaFANC k` form a morphism of descents `f` from lane (e)'s `e9DescFam F hc (k+1) k` to the
six-term descent `e9DescTowerCq (k+1)` (at the control map's root `ctrlCharEmb P.D P.s`), then the control map's
image of the σ₀-specialized family class at level `k+1` is the KC4a-transported family class composed with `g`. -/
theorem h4_of_descHomNC (P : EllKatoCoreNC K fam x invv invR h1 hloc C eM) {nb : ℕ} (Z : KatoZetaData K.W K.Mk)
    (D : ℕ+) (ψo : (ZMod D)ˣ →* ℤˣ) (ψG : (ZMod D)ˣ →* Multiplicative (Fin nb → ZMod 2))
    (χo : Gal(katoGTOmega/ℚ) →* ℤˣ) (hχo : IsOpen (χo.ker : Set Gal(katoGTOmega/ℚ)))
    (ψ : Gal(katoGTOmega/ℚ) →* Multiplicative (Fin nb → ZMod 2))
    (hψ : IsOpen (ψ.ker : Set Gal(katoGTOmega/ℚ)))
    (hfo : ∀ σ, χo σ = ψo (katoCycD D σ)) (hfG : ∀ σ, ψ σ = ψG (katoCycD D σ))
    (ε : Multiplicative (Fin nb → ZMod 2) →* ℤˣ) (hodd : ∀ σ, (χo * ε.comp ψ) σ = ctrlχoNC P σ)
    (hχ : IsOpen ((χo * katoDyChar (ctrlψ₂NC P)).ker : Set Gal(katoGTOmega/ℚ)))
    (hodd' : ∀ σ, (χo * katoDyChar (ctrlψ₂NC P) * ε.comp ψ) σ = ctrlχNC P σ)
    (hM' : MilneEC2Prop81C (ellE ℓ (fam.h x)) (k16S K.Mk)) (W : WeierstrassCurve ℤ)
    (hW : W.map (Int.castRingHom ℚ) = ellE ℓ (fam.h x)) (h2 : 2 ∈ k16S K.Mk)
    (hgood : ∀ p : ℕ, p.Prime → p ∉ k16S K.Mk → padicValRat p (ellE ℓ (fam.h x)).Δ = 0)
    (invv' : ∀ v : placesS (k16S K.Mk),
      Ext.{0} (trivialZDisc (GvS (k16S K.Mk) v)) ((pullbackDisc (φvS (k16S K.Mk) v)).obj (μS (k16S K.Mk))) 2 →+ Λ₂)
    (invR' : Ext.{0} (trivialZDisc (HrealS (k16S K.Mk)))
      ((pullbackDisc (subgroupIncl (HrealS (k16S K.Mk)))).obj (μS (k16S K.Mk))) 2 →+ Λ₂)
    (h1' : (gsDataS (k16S K.Mk) invv' invR').FiniteCohGS)
    (hB : ∀ N : DiscreteModCat (GS (k16S K.Mk)), EtaleGaloisCqBij K.Mk (etaleGaloisExactE K.Mk) N 1)
    {Dt : PosTowerData (k16S K.Mk) nb} (F : E9FamLink Dt (Ecurve ℓ) (χo * katoDyChar (ctrlψ₂NC P)) ψ)
    (k : ℕ) (g : towMDisc Dt k ⟶ towerCq (k16S K.Mk) (ellE ℓ (fam.h x)) (k + 1))
    (f : E9DescHom (e9ModelDesc F hχ hψ k)
      (e9DescTowerCq ℓ (fam.h x) K.Mk hM' W hW h2 hgood (ctrlCharEmb P.D P.s) (ctrlCharEmb_sq P.hs2)
        (ctrlCharEmb_ne_zero P.hs) (k + 1)) (e9SigmaFANC P χo ψ hψ ε hχ hodd' k))
    (hf : f.fN = e9CoeffMap F k ≫ g) :
    (sixCqLim K.Mk (ellE ℓ (fam.h x)) invv' invR' h1'
        (globalCmpAt ℓ (fam.h x) K.Mk hM' W hW h2 hgood (ctrlCharEmb P.D P.s) (ctrlCharEmb_sq P.hs2)
          (ctrlCharEmb_ne_zero P.hs) (katoK16HqU_equiv_sheafH K.Mk 1)
          (fun f x => katoK16HqU_equiv_sheafH_natural K.Mk 1 f x) (etaleGaloisExactE K.Mk) (fun _ => hB _)
          invv' invR' h1' (famCentralYNC P Z D ψo ψG χo hχo ψ hψ hfo hfG ε hodd))).1 (k + 1) =
      ((e9ExtCont (towMDisc Dt k)).symm
        ((e9FamTransport (χo * katoDyChar (ctrlψ₂NC P)) hχ ψ hψ K.Mk hB (e9ModelDesc F hχ hψ)
          (e9ModelDescHom F hχ hψ) (B := towMDisc Dt) (towMuDisc Dt) (e9CoeffMap F)
          (e9ModelDescHom_coeff F hχ hψ)
          (katoFamClassDy Z D ψo ψG χo hχo ψ hψ hfo hfG (ctrlψ₂NC P) hχ)).1 k)).comp
        (Ext.mk₀ g) (add_zero 1) := by
  refine (globalCmpAt_level ℓ (fam.h x) K.Mk hM' W hW h2 hgood (ctrlCharEmb P.D P.s) (ctrlCharEmb_sq P.hs2)
    (ctrlCharEmb_ne_zero P.hs) hB invv' invR' h1' (famCentralYNC P Z D ψo ψG χo hχo ψ hψ hfo hfG ε hodd)
    (k + 1)).trans ?_
  rw [famCentralY_levelNC P Z D ψo ψG χo hχo ψ hψ hfo hfG ε hodd hχ hodd' k]
  have hF := e9F₁_natural (M := K.Mk) (e9SigmaFANC P χo ψ hψ ε hχ hodd' k)
    ((famRouteDiag K.Mk (χo * katoDyChar (ctrlψ₂NC P)) hχ ψ hψ
      (katoFamClassDy Z D ψo ψG χo hχo ψ hψ hfo hfG (ctrlψ₂NC P) hχ)).1 k)
  refine (congrArg (e9Cmp hB _) hF).trans ?_
  refine (e9Cmp_natural hB f _).trans ?_
  have hR : (e9ExtCont (towMDisc Dt k)).symm
      ((e9FamTransport (χo * katoDyChar (ctrlψ₂NC P)) hχ ψ hψ K.Mk hB (e9ModelDesc F hχ hψ)
        (e9ModelDescHom F hχ hψ) (B := towMDisc Dt) (towMuDisc Dt) (e9CoeffMap F)
        (e9ModelDescHom_coeff F hχ hψ)
        (katoFamClassDy Z D ψo ψG χo hχo ψ hψ hfo hfG (ctrlψ₂NC P) hχ)).1 k) =
      (e9Cmp hB (e9ModelDesc F hχ hψ k) (e9F₁ (famDiagA (E' := Ecurve ℓ) (χo * katoDyChar (ctrlψ₂NC P)) hχ ψ hψ k)
        ((famRouteDiag K.Mk (χo * katoDyChar (ctrlψ₂NC P)) hχ ψ hψ
          (katoFamClassDy Z D ψo ψG χo hχo ψ hψ hfo hfG (ctrlψ₂NC P) hχ)).1 k))).comp
        (Ext.mk₀ (e9CoeffMap F k)) (add_zero 1) := by
    rw [AddEquiv.symm_apply_eq]
    exact e9FamTransport_apply' (χo * katoDyChar (ctrlψ₂NC P)) hχ ψ hψ K.Mk hB _ _ _ _ _ _ k
  rw [hR, hf, Ext.comp_assoc_of_third_deg_zero]
  congr 1
  exact (Ext.mk₀_comp_mk₀ _ _).symm

/-- The Kato-side σ₀ coefficient map on elements (PROVED, by definition). -/
theorem e9SigmaFA_applyNC (P : EllKatoCoreNC K fam x invv invR h1 hloc C eM) {nb : ℕ}
    (χo : Gal(katoGTOmega/ℚ) →* ℤˣ) (ψ : Gal(katoGTOmega/ℚ) →* Multiplicative (Fin nb → ZMod 2))
    (hψ : IsOpen (ψ.ker : Set Gal(katoGTOmega/ℚ))) (ε : Multiplicative (Fin nb → ZMod 2) →* ℤˣ)
    (hχ : IsOpen ((χo * katoDyChar (ctrlψ₂NC P)).ker : Set Gal(katoGTOmega/ℚ)))
    (hodd' : ∀ σ, (χo * katoDyChar (ctrlψ₂NC P) * ε.comp ψ) σ = ctrlχNC P σ) (k : ℕ)
    (f : katoTowG (k + 1) → katoNATLevel (famTate nb (Ecurve ℓ)) (famRep (χo * katoDyChar (ctrlψ₂NC P)) ψ) (k + 1)) :
    (e9SigmaFANC P χo ψ hψ ε hχ hodd' k).hom.hom.hom f =
      katoRTLevelEquiv (Ecurve ℓ) (ctrlχNC P) (ctrlχ_isOpenNC P) (k + 1)
        (∑ᶠ z, katoNATLevelHom (famRep (χo * katoDyChar (ctrlψ₂NC P)) ψ) (katoRTTwistRep (Ecurve ℓ) (ctrlχNC P))
          (famSpec ε) (k + 1) (f z)) :=
  rfl

/-- The Kato-side σ₀ coefficient map at a single point (PROVED). -/
theorem e9SigmaFA_singleNC (P : EllKatoCoreNC K fam x invv invR h1 hloc C eM) {nb : ℕ}
    (χo : Gal(katoGTOmega/ℚ) →* ℤˣ) (ψ : Gal(katoGTOmega/ℚ) →* Multiplicative (Fin nb → ZMod 2))
    (hψ : IsOpen (ψ.ker : Set Gal(katoGTOmega/ℚ))) (ε : Multiplicative (Fin nb → ZMod 2) →* ℤˣ)
    (hχ : IsOpen ((χo * katoDyChar (ctrlψ₂NC P)).ker : Set Gal(katoGTOmega/ℚ)))
    (hodd' : ∀ σ, (χo * katoDyChar (ctrlψ₂NC P) * ε.comp ψ) σ = ctrlχNC P σ) (k : ℕ)
    (g : katoTowG (k + 1)) (t : ellTate (Ecurve ℓ) katoGTOmega) (y : famGR nb) :
    (e9SigmaFANC P χo ψ hψ ε hχ hodd' k).hom.hom.hom
        (Pi.single g (katoNATMk (famTate nb (Ecurve ℓ)) (famRep (χo * katoDyChar (ctrlψ₂NC P)) ψ) (k + 1)
          (t ⊗ₜ y))) =
      katoRTLevelEquiv (Ecurve ℓ) (ctrlχNC P) (ctrlχ_isOpenNC P) (k + 1)
        (Submodule.Quotient.mk (famEps ε y • t)) := by
  refine (e9SigmaFA_applyNC P χo ψ hψ ε hχ hodd' k _).trans ?_
  congr 1
  refine (finsum_eq_single _ g (fun z hz => ?_)).trans ?_
  · exact (congrArg (katoNATLevelHom (famRep (χo * katoDyChar (ctrlψ₂NC P)) ψ)
      (katoRTTwistRep (Ecurve ℓ) (ctrlχNC P)) (famSpec ε) (k + 1)) (Pi.single_eq_of_ne hz _)).trans (map_zero _)
  · refine (congrArg (katoNATLevelHom (famRep (χo * katoDyChar (ctrlψ₂NC P)) ψ)
      (katoRTTwistRep (Ecurve ℓ) (ctrlχNC P)) (famSpec ε) (k + 1)) (Pi.single_eq_same g _)).trans ?_
    refine (katoNATLevelHom_mk (famSpec ε) (k + 1) (t ⊗ₜ y)).trans ?_
    rw [famSpec_tmul]
    rfl

/-- **The σ₀ morphism of descents** (a definition, given the generator identity `hgen` of the Galois-side σ₀
coefficient map `g`): from lane (e)'s family descent at `(k+1, k)` to the six-term descent at `k+1` (at P's root),
over the Kato-side map `e9SigmaFANC k`, with Galois-side map `e9CoeffMap F k ≫ g`. -/
def e9SigmaDescHomNC (P : EllKatoCoreNC K fam x invv invR h1 hloc C eM) {nb : ℕ}
    (χo : Gal(katoGTOmega/ℚ) →* ℤˣ) (ψ : Gal(katoGTOmega/ℚ) →* Multiplicative (Fin nb → ZMod 2))
    (hψ : IsOpen (ψ.ker : Set Gal(katoGTOmega/ℚ))) (ε : Multiplicative (Fin nb → ZMod 2) →* ℤˣ)
    (hχ : IsOpen ((χo * katoDyChar (ctrlψ₂NC P)).ker : Set Gal(katoGTOmega/ℚ)))
    (hodd' : ∀ σ, (χo * katoDyChar (ctrlψ₂NC P) * ε.comp ψ) σ = ctrlχNC P σ)
    (hM' : MilneEC2Prop81C (ellE ℓ (fam.h x)) (k16S K.Mk)) (W : WeierstrassCurve ℤ)
    (hW : W.map (Int.castRingHom ℚ) = ellE ℓ (fam.h x)) (h2 : 2 ∈ k16S K.Mk)
    (hgood : ∀ p : ℕ, p.Prime → p ∉ k16S K.Mk → padicValRat p (ellE ℓ (fam.h x)).Δ = 0)
    {Dt : PosTowerData (k16S K.Mk) nb} (F : E9FamLink Dt (Ecurve ℓ) (χo * katoDyChar (ctrlψ₂NC P)) ψ)
    (k : ℕ) (g : towMDisc Dt k ⟶ towerCq (k16S K.Mk) (ellE ℓ (fam.h x)) (k + 1))
    (hgen : ∀ (g' : katoTowG (k + 1)) (t : ellTate (Ecurve ℓ) katoGTOmega) (y : famGR nb),
      g.hom.hom.hom (TwTensor.tmul (ZMod (2 ^ (k + 1))) (Dt.wt k) (F.φT k t)
          (algebraMap (IwasawaLimit.cycLevel (k + 1)) (towR nb k)
            (MonoidAlgebra.of (ZMod (2 ^ (k + 1))) (IwasawaLimit.CycGroup (k + 1))
              (ZInQ.Contrib.KatoDeltaComponent.deltaCPi (k + 1) g')) * e9FamRed nb k y)) =
        coeffLevelEquiv ℓ (fam.h x) (k16S K.Mk) hM' W hW h2 hgood (ctrlCharEmb P.D P.s) (ctrlCharEmb_sq P.hs2)
          (ctrlCharEmb_ne_zero P.hs) (k + 1)
          (katoRTLevelEquiv (Ecurve ℓ) (ctrlχNC P) (ctrlχ_isOpenNC P) (k + 1)
            (Submodule.Quotient.mk (famEps ε y • t)))) :
    E9DescHom (e9ModelDesc F hχ hψ k)
      (e9DescTowerCq ℓ (fam.h x) K.Mk hM' W hW h2 hgood (ctrlCharEmb P.D P.s) (ctrlCharEmb_sq P.hs2)
        (ctrlCharEmb_ne_zero P.hs) (k + 1)) (e9SigmaFANC P χo ψ hψ ε hχ hodd' k) where
  fN := e9CoeffMap F k ≫ g
  comm := by
    apply ObjectProperty.hom_ext
    apply Action.Hom.ext
    apply AddCommGrpCat.hom_ext
    refine e9FamCoind_addHom_ext F k _ _ (fun g' t y => ?_)
    have hS := e9CoeffMap_shapiro_gamma F k g' t y
    have hG := hgen g' t y
    have hK := e9SigmaFA_singleNC P χo ψ hψ ε hχ hodd' k g' t y
    exact (congrArg (coeffLevelEquiv ℓ (fam.h x) (k16S K.Mk) hM' W hW h2 hgood (ctrlCharEmb P.D P.s)
      (ctrlCharEmb_sq P.hs2) (ctrlCharEmb_ne_zero P.hs) (k + 1)).symm
        ((congrArg g.hom.hom.hom hS).trans hG)).trans
      (((coeffLevelEquiv ℓ (fam.h x) (k16S K.Mk) hM' W hW h2 hgood (ctrlCharEmb P.D P.s)
        (ctrlCharEmb_sq P.hs2) (ctrlCharEmb_ne_zero P.hs) (k + 1)).symm_apply_apply _).trans hK.symm)

/-- **H4: the σ₀ consistency** (PROVED, given the generator identity `hgen` of the Galois-side σ₀ coefficient map
`g`). At level `k+1`, the control map's comparison (`globalCmpAt` at P's root, after `sixCqLim`) of the
σ₀-specialized family class `famCentralYNC` equals the KC4a-transported family class (`e9FamTransport` of
`katoFamClassDy`, read in `Ext¹`) composed with `g`. -/
theorem e9H4NC (P : EllKatoCoreNC K fam x invv invR h1 hloc C eM) {nb : ℕ} (Z : KatoZetaData K.W K.Mk)
    (D : ℕ+) (ψo : (ZMod D)ˣ →* ℤˣ) (ψG : (ZMod D)ˣ →* Multiplicative (Fin nb → ZMod 2))
    (χo : Gal(katoGTOmega/ℚ) →* ℤˣ) (hχo : IsOpen (χo.ker : Set Gal(katoGTOmega/ℚ)))
    (ψ : Gal(katoGTOmega/ℚ) →* Multiplicative (Fin nb → ZMod 2))
    (hψ : IsOpen (ψ.ker : Set Gal(katoGTOmega/ℚ)))
    (hfo : ∀ σ, χo σ = ψo (katoCycD D σ)) (hfG : ∀ σ, ψ σ = ψG (katoCycD D σ))
    (ε : Multiplicative (Fin nb → ZMod 2) →* ℤˣ) (hodd : ∀ σ, (χo * ε.comp ψ) σ = ctrlχoNC P σ)
    (hχ : IsOpen ((χo * katoDyChar (ctrlψ₂NC P)).ker : Set Gal(katoGTOmega/ℚ)))
    (hodd' : ∀ σ, (χo * katoDyChar (ctrlψ₂NC P) * ε.comp ψ) σ = ctrlχNC P σ)
    (hM' : MilneEC2Prop81C (ellE ℓ (fam.h x)) (k16S K.Mk)) (W : WeierstrassCurve ℤ)
    (hW : W.map (Int.castRingHom ℚ) = ellE ℓ (fam.h x)) (h2 : 2 ∈ k16S K.Mk)
    (hgood : ∀ p : ℕ, p.Prime → p ∉ k16S K.Mk → padicValRat p (ellE ℓ (fam.h x)).Δ = 0)
    (invv' : ∀ v : placesS (k16S K.Mk),
      Ext.{0} (trivialZDisc (GvS (k16S K.Mk) v)) ((pullbackDisc (φvS (k16S K.Mk) v)).obj (μS (k16S K.Mk))) 2 →+ Λ₂)
    (invR' : Ext.{0} (trivialZDisc (HrealS (k16S K.Mk)))
      ((pullbackDisc (subgroupIncl (HrealS (k16S K.Mk)))).obj (μS (k16S K.Mk))) 2 →+ Λ₂)
    (h1' : (gsDataS (k16S K.Mk) invv' invR').FiniteCohGS)
    (hB : ∀ N : DiscreteModCat (GS (k16S K.Mk)), EtaleGaloisCqBij K.Mk (etaleGaloisExactE K.Mk) N 1)
    {Dt : PosTowerData (k16S K.Mk) nb} (F : E9FamLink Dt (Ecurve ℓ) (χo * katoDyChar (ctrlψ₂NC P)) ψ)
    (k : ℕ) (g : towMDisc Dt k ⟶ towerCq (k16S K.Mk) (ellE ℓ (fam.h x)) (k + 1))
    (hgen : ∀ (g' : katoTowG (k + 1)) (t : ellTate (Ecurve ℓ) katoGTOmega) (y : famGR nb),
      g.hom.hom.hom (TwTensor.tmul (ZMod (2 ^ (k + 1))) (Dt.wt k) (F.φT k t)
          (algebraMap (IwasawaLimit.cycLevel (k + 1)) (towR nb k)
            (MonoidAlgebra.of (ZMod (2 ^ (k + 1))) (IwasawaLimit.CycGroup (k + 1))
              (ZInQ.Contrib.KatoDeltaComponent.deltaCPi (k + 1) g')) * e9FamRed nb k y)) =
        coeffLevelEquiv ℓ (fam.h x) (k16S K.Mk) hM' W hW h2 hgood (ctrlCharEmb P.D P.s) (ctrlCharEmb_sq P.hs2)
          (ctrlCharEmb_ne_zero P.hs) (k + 1)
          (katoRTLevelEquiv (Ecurve ℓ) (ctrlχNC P) (ctrlχ_isOpenNC P) (k + 1)
            (Submodule.Quotient.mk (famEps ε y • t)))) :
    (sixCqLim K.Mk (ellE ℓ (fam.h x)) invv' invR' h1'
        (globalCmpAt ℓ (fam.h x) K.Mk hM' W hW h2 hgood (ctrlCharEmb P.D P.s) (ctrlCharEmb_sq P.hs2)
          (ctrlCharEmb_ne_zero P.hs) (katoK16HqU_equiv_sheafH K.Mk 1)
          (fun f x => katoK16HqU_equiv_sheafH_natural K.Mk 1 f x) (etaleGaloisExactE K.Mk) (fun _ => hB _)
          invv' invR' h1' (famCentralYNC P Z D ψo ψG χo hχo ψ hψ hfo hfG ε hodd))).1 (k + 1) =
      ((e9ExtCont (towMDisc Dt k)).symm
        ((e9FamTransport (χo * katoDyChar (ctrlψ₂NC P)) hχ ψ hψ K.Mk hB (e9ModelDesc F hχ hψ)
          (e9ModelDescHom F hχ hψ) (B := towMDisc Dt) (towMuDisc Dt) (e9CoeffMap F)
          (e9ModelDescHom_coeff F hχ hψ)
          (katoFamClassDy Z D ψo ψG χo hχo ψ hψ hfo hfG (ctrlψ₂NC P) hχ)).1 k)).comp
        (Ext.mk₀ g) (add_zero 1) :=
  h4_of_descHomNC P Z D ψo ψG χo hχo ψ hψ hfo hfG ε hodd hχ hodd' hM' W hW h2 hgood invv' invR' h1' hB F k g
    (e9SigmaDescHomNC P χo ψ hψ ε hχ hodd' hM' W hW h2 hgood F k g hgen) rfl

end ZInQ.Manuscript.RC.Even.ExpStar
