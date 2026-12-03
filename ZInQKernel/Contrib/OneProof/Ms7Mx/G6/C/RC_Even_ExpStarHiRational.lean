import ZInQKernel.Contrib.OneProof.RC.Even.ExpStarHiRational
import ZInQKernel.Contrib.OneProof.Ms7Mx.G6.C.RC_Even_ExpStarS4Ctrl

/-! Edition C copy of `ZInQKernel.Contrib.OneProof.RC.Even.ExpStarHiRational` (generated): its declarations over the central
normalization, over the restated one (suffix `NC`), with the edition's patch records. -/

attribute [local instance] ZInQ.Manuscript.RC.Even.ExpStar.EllControlDataNC.instY
attribute [local instance] ZInQ.Manuscript.RC.Even.ExpStar.EllControlDataNC.modY

noncomputable section
namespace ZInQ.Manuscript.RC.Even.ExpStar

open CategoryTheory Limits Abelian ZInQ.Contrib.EtaleFieldGalois ZInQ.Contrib.HochschildSerre
  ZInQ.Contrib.GaloisPT ZInQ.Contrib.CloudB3RC53 ZInQ.Manuscript.RC.KatoSupport
  ZInQ.Contrib.K16KatoModular ZInQ.Manuscript.RC.Even.AppE ZInQ.Contrib.K16CoeffSheaf
  ZInQ.Contrib.EtaleGaloisComparison ZInQ.Contrib.MilneII29Printed WeierstrassCurve ZInQ.Contrib.PAdicHodge
open ZInQ.Contrib.G9.PkgI4 (GQp BdR bdrAct)
open scoped TensorProduct
attribute [local instance] decEqQ2bar hasExt_gp2 hasExt_galQ2 FinSys.md
attribute [local instance] v2Top v2_isModuleTopology v2_continuousSMul v2_isTopologicalAddGroup katoRVTop
  katoRV_isModuleTopology katoRV_isTopologicalAddGroup

section Control

attribute [local instance] KatoNewformRep.acg KatoNewformRep.modQ KatoNewformRep.modZ KatoNewformRep.tower
attribute [local instance] katoShapT_free katoShapT_finite katoShapTTop katoShapT_isModuleTopology katoShapAction
  katoShapT_continuousSMul free_ellTate finite_ellTate isModuleTopology_T2E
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
/-- **The rational class identity at a constituent** (item 4, `hclass`): for every local class `Ξ` with layers
`nativeSixNC P hMk (ctrlψ₄NC P) _`, `H¹(V(τ′))` of the rationalized six-term class equals `H¹(V(Φ))` of the
rationalization of Kato's class, in `H¹(ℚ₂ ⊗ T₂E′(χ))` (rationalizing `ctrl_tauPrime_beta_eqNC`). -/
theorem ctrl_hclassNC (P : EllKatoCoreNC K fam x invv invR h1 hloc C eM) (hMk : k16S K.Mk = famS N fam x)
    (hfin : ∀ n, Finite (Ext.{0} (trivialZDisc (Gp 2))
      (torsMod (ellE ℓ (fam.h x)) (MonoidHom.id (Gp 2)) isOpenStab2 n) 1))
    (Ξ : (sysLoc (famS N fam x) (ellE ℓ (fam.h x)) invv invR hloc
      (placeTwo _ (two_mem_ellS hNp.ne_zero (fam.h x) (unusedPrimes fam.support (fam.h x))))).L)
    (hΞ : ∀ n, Ξ.1 n = nativeSixNC P hMk (ctrlψ₄NC P) (ctrlψ₂_eqNC P) n)
    [DistribMulAction (katoLCOmega2 ≃ₐ[ℚ_[2]] katoLCOmega2) (ellTate (Ecurve ℓ) katoGTOmega)]
    (hact' : ∀ (σ : katoLCOmega2 ≃ₐ[ℚ_[2]] katoLCOmega2) (y : ellTate (Ecurve ℓ) katoGTOmega),
      σ • y = katoRTTwistRep (Ecurve ℓ) (ctrlχNC P) (katoLCIota σ) y)
    [IsModuleTopology ℤ_[2] (ellTate (Ecurve ℓ) katoGTOmega)]
    [ContinuousSMul (katoLCOmega2 ≃ₐ[ℚ_[2]] katoLCOmega2) (ellTate (Ecurve ℓ) katoGTOmega)] :
    H1.map (tauU (fam.odd x) (katoQbarEquiv_sq_of (ctrlCharEmb_sq P.hs2)) (ctrlCharEmb_sq P.hs2)
        (ctrlCharEmb_ne_zero P.hs))
        (tauU_equivariant (fam.odd x) (katoQbarEquiv_sq_of (ctrlCharEmb_sq P.hs2)) (ctrlCharEmb_sq P.hs2)
          (ctrlCharEmb_ne_zero P.hs) rfl)
        (tauU_continuous (fam.odd x) (katoQbarEquiv_sq_of (ctrlCharEmb_sq P.hs2)) (ctrlCharEmb_sq P.hs2)
          (ctrlCharEmb_ne_zero P.hs))
        (ratV2 (ellE ℓ (fam.h x)) (katoBetaH (ellE ℓ (fam.h x)) hfin
          (compareLocal (famS N fam x) (ellE ℓ (fam.h x)) invv invR hloc
            (two_mem_ellS hNp.ne_zero (fam.h x) (unusedPrimes fam.support (fam.h x))) P.hM
            (ecurveTwistZ ℓ (fam.h x)) (ecurveTwistZ_map ℓ (fam.h x))
            (hgood_ell hℓ hNp (fam.sqfree x).ne_zero (unusedPrimes fam.support (fam.h x))) hfin Ξ))) =
      H1.map (katoRVMap (ctrlRhoNNC P) (katoRTTwistRep (Ecurve ℓ) (ctrlχNC P)) (ctrlPhiNC P))
        (katoRVMap_equivariant _ _ (ctrlPhi_equivariantNC P)) (katoRVMap_continuous _ _)
        (katoRRat (ctrlRhoNNC P) (katoRPhi (ctrlRhoNNC P) (ctrlHcNNC P) (fun _ _ => rfl) (ctrlXNC P))) :=
  H1_twist_eq_of_integral (T := T2E (ellE ℓ (fam.h x))) (UZ := katoRTT (katoRTTwistRep (Ecurve ℓ) (ctrlχNC P)))
    (VmZ := katoRTT (ctrlRhoNNC P)) (V := V2E (ellE ℓ (fam.h x)))
    (U := katoRVV (katoRTTwistRep (Ecurve ℓ) (ctrlχNC P))) (Vm := katoRVV (ctrlRhoNNC P))
    (tauPrime (fam.odd x) (katoQbarEquiv_sq_of (ctrlCharEmb_sq P.hs2)))
    (tauPrime_rtt_equivariant (fam.odd x) (katoQbarEquiv_sq_of (ctrlCharEmb_sq P.hs2))
      (ctrlCharEmb_sq P.hs2) (ctrlCharEmb_ne_zero P.hs) rfl)
    (continuous_tauPrime (fam.odd x) (katoQbarEquiv_sq_of (ctrlCharEmb_sq P.hs2)))
    (ctrlPhiNC P) (katoRTT_equivariant _ _ (ctrlPhi_equivariantNC P)) (IsModuleTopology.continuous_of_linearMap _)
    (iotaE _) (iotaE_smul _) (continuous_iotaE _) (iotaE_equivariant _)
    (katoRι _) (katoRι_smul _) (katoRι_isOpenEmbedding _).continuous (katoRι_equivariant _)
    (katoRι _) (katoRι_smul _) (katoRι_isOpenEmbedding _).continuous (katoRι_equivariant _)
    _ _ (tauU_continuous (fam.odd x) (katoQbarEquiv_sq_of (ctrlCharEmb_sq P.hs2)) (ctrlCharEmb_sq P.hs2)
          (ctrlCharEmb_ne_zero P.hs))
    _ _ (katoRVMap_continuous _ _)
    (fun t => (V2TauPrime_tmul (fam.odd x) (katoQbarEquiv_sq_of (ctrlCharEmb_sq P.hs2)) 1 t).symm)
    (fun _ => rfl) _ _ (ctrl_tauPrime_beta_eqNC P hMk hfin Ξ hΞ hact')

end Control

end ZInQ.Manuscript.RC.Even.ExpStar
