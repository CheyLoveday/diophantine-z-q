import ZInQKernel.Contrib.OneProof.RC.Even.ExpStarS4Ctrl
import ZInQKernel.Contrib.OneProof.Ms7Mx.G6.C.RC_Even_ExpStarHiNative
import ZInQKernel.Contrib.OneProof.Ms7Mx.G6.C.RC_Even_AppEControlNatLayerExt

/-! Edition C copy of `ZInQKernel.Contrib.OneProof.RC.Even.ExpStarS4Ctrl` (generated): its declarations over the central
normalization, over the restated one (suffix `NC`), with the edition's patch records. -/

attribute [local instance] ZInQ.Manuscript.RC.Even.ExpStar.EllControlDataNC.instY
attribute [local instance] ZInQ.Manuscript.RC.Even.ExpStar.EllControlDataNC.modY

noncomputable section
namespace ZInQ.Manuscript.RC.Even.ExpStar

open CategoryTheory Limits Abelian ZInQ.Contrib.EtaleFieldGalois ZInQ.Contrib.HochschildSerre
  ZInQ.Contrib.GaloisPT ZInQ.Contrib.CloudB3RC53 ZInQ.Manuscript.RC.KatoSupport
  ZInQ.Contrib.K16KatoModular ZInQ.Manuscript.RC.Even.AppE ZInQ.Contrib.K16CoeffSheaf
  ZInQ.Contrib.EtaleGaloisComparison ZInQ.Contrib.MilneII29Printed WeierstrassCurve ZInQ.Contrib.PAdicHodge
attribute [local instance] katoLCAlgebraQbar katoLCScalarTowerQbar katoLCOmega2Separable
  katoLCPadicAlgebraR katoGPAlgebraQ
attribute [local instance] decEqQ2bar hasExt_gp2 hasExt_galQ2 FinSys.md katoLTLevelAddCommGroup katoLTLevelAction
  katoBHAction katoLTLevelTop katoLTLevel_discreteTopology katoLTLevel_isTopologicalAddGroup katoLTLevel_continuousSMul
attribute [local instance] KatoNewformRep.acg KatoNewformRep.modQ KatoNewformRep.modZ KatoNewformRep.tower
attribute [local instance] katoShapT_free katoShapT_finite katoShapTTop katoShapT_isModuleTopology katoShapAction
  katoShapT_continuousSMul
section Control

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
/-- The node level `4d` of a constituent. -/
abbrev ctrlDNNC (P : EllKatoCoreNC K fam x invv invR h1 hloc C eM) : ℕ+ := Nat.toPNat' (4 * ((ctrlDNC P : ℕ+) : ℕ))

/-- The node's representation (Shapiro induction of `L(1)` to level `4d`). -/
abbrev ctrlRhoNNC (P : EllKatoCoreNC K fam x invv invR h1 hloc C eM) :=
  katoShapRho P.Z.L.L (katoL1Rep K.W P.Z.L) ((ctrlDNNC P : ℕ+) : ℕ)

theorem ctrlHcNNC (P : EllKatoCoreNC K fam x invv invR h1 hloc C eM) :
    KatoContinuous (katoShapT P.Z.L.L ((ctrlDNNC P : ℕ+) : ℕ)) (ctrlRhoNNC P) :=
  katoShapCont _ (katoL1Cont P.Z.L)

/-- The Dirichlet character `ψ_N` of the constituent's `χ`-part. -/
abbrev ctrlPsiNNC (P : EllKatoCoreNC K fam x invv invR h1 hloc C eM) : (ZMod ((ctrlDNNC P : ℕ+) : ℕ))ˣ →* ℤˣ :=
  katoCrtChar _ (ctrlDNC P) (katoToPNat'_four (ctrlDNC P)) (ctrlD_oddNC P) (ctrlψ₄NC P) (ctrlψNC P)

theorem ctrlχ_eq_psiNNC (P : EllKatoCoreNC K fam x invv invR h1 hloc C eM) (σ : katoGTOmega ≃ₐ[ℚ] katoGTOmega) :
    ctrlχNC P σ = ctrlPsiNNC P (katoCycD _ σ) :=
  katoCrtChar_spec _ (ctrlDNC P) (katoToPNat'_four (ctrlDNC P)) (ctrlD_oddNC P) (ctrlψ₄NC P) (ctrlψNC P) (ctrlψ₂NC P)
    (ctrlψ₂_eqNC P) (ctrlχoNC P) (ctrlχNC P)
    (ctrlCharChiOdd_apply P.D P.s P.hs (fam.h x) P.hs2 (fam.sqfree x) (fam.odd x))
    (ctrlyDNC.ctrl_hfac' P) σ

/-- Kato's coefficient `Φ` of the constituent (`katoPhiLat` at `katoLatIdx`, character `ψ_N`). -/
abbrev ctrlPhiNC (P : EllKatoCoreNC K fam x invv invR h1 hloc C eM) :=
  katoPhiLat P.Z.L (katoLatIdx P.Z.L) (katoLatIdx_spec P.Z.L) (ctrlPsiNNC P)

theorem ctrlPhi_equivariantNC (P : EllKatoCoreNC K fam x invv invR h1 hloc C eM) :
    KatoEquivariant (ctrlPhiNC P) (ctrlRhoNNC P) (katoRTTwistRep (Ecurve ℓ) (ctrlχNC P)) :=
  katoPhiLat_equivariant P.Z.L (katoLatIdx P.Z.L) (katoLatIdx_spec P.Z.L) _ (ctrlχNC P) (ctrlχ_eq_psiNNC P)

/-- **Kato's induced class at the node** (integral): the compatible family of the layers
`katoLvl0Layer … (P.Z.z d) n`. -/
def ctrlXNC (P : EllKatoCoreNC K fam x invv invR h1 hloc C eM) :
    katoLocLim 1 (katoLA P.Z.L (ctrlDNNC P)) (katoLt P.Z.L (ctrlDNNC P)) (katoLA_tors P.Z.L (ctrlDNNC P)) :=
  ⟨fun m => katoLvl0Layer P.Z.L (ctrlDNC P) (ctrlDNNC P) (katoToPNat'_four (ctrlDNC P)) (ctrlD_oddNC P) (P.Z.z (ctrlDNC P)) m,
    fun m => katoLvl0Layer_tm P.Z.L (ctrlDNC P) (ctrlDNNC P) (katoToPNat'_four (ctrlDNC P)) (ctrlD_oddNC P)
      (P.Z.z (ctrlDNC P)) m⟩

/-- **The coefficient map `Cₙ = Φₙ ≫ Res(katoDyE n) ≫ ctrlCoeffLocalNC n`** of the constituent's six-term layer. -/
def ctrlCkNC (P : EllKatoCoreNC K fam x invv invR h1 hloc C eM) (hMk : k16S K.Mk = famS N fam x) (n : ℕ) :
    katoLCResDecomp.obj (katoNATA (katoShapT P.Z.L.L ((ctrlDNNC P : ℕ+) : ℕ)) (ctrlRhoNNC P) (ctrlHcNNC P) n) ⟶
      torsMod (ellE ℓ (fam.h x)) (MonoidHom.id (Gp 2)) isOpenStab2 n :=
  ctrlPhiCoeffNC P n ≫ katoLCResDecomp.map (katoDyE (ctrlχNC P) (ctrlχ_isOpenNC P) n).hom ≫ ctrlCoeffLocalNC P hMk n

/-- **The points formula of `Cₙ`**: the class of `t₀` goes to the local coefficient image `qbarEmb (scale_s P)` of
the level-`n` point `P` of `Φ t₀`. -/
theorem ctrlCk_pointsNC (P : EllKatoCoreNC K fam x invv invR h1 hloc C eM) (hMk : k16S K.Mk = famS N fam x) (n : ℕ)
    (t₀ : katoShapT P.Z.L.L ((ctrlDNNC P : ℕ+) : ℕ)) :
    ((show ellTorsion (ellE ℓ (fam.h x)) (Ωp 2) n from
        DiscMod.tauMap (ctrlCkNC P hMk n) (katoLTPi (ctrlRhoNNC P) (ctrlHcNNC P) (fun _ _ => rfl) n t₀)) :
        ellPoints (ellE ℓ (fam.h x)) (Ωp 2)) =
      Affine.Point.map (W' := ellE ℓ (fam.h x)) (qbarEmb (Ωp 2))
        (appEBdScale (qtwistScaleData (Ecurve ℓ) (ecurve_a₁ ℓ) (ecurve_a₃ ℓ) (ctrlCharEmb P.D P.s)
          (ctrlCharEmb_sq P.hs2) (ctrlCharEmb_ne_zero P.hs))
          (ellTateProj (Ecurve ℓ) katoGTOmega n (ctrlPhiNC P t₀) : ellPoints (Ecurve ℓ) katoGTOmega)) := by
  have e1 := ctrlCoeffLocal_applyNC P hMk n (ellTateProjTwist (Ecurve ℓ) Qb n (ctrlχNC P) (ctrlPhiNC P t₀))
  have e2 : (katoDyE (ctrlχNC P) (ctrlχ_isOpenNC P) n).hom.hom.hom
      ((katoNATAHom (ctrlHcNNC P) (katoRTTwistRep_cont (ctrlχNC P) (ctrlχ_isOpenNC P)) (ctrlPhi_equivariantNC P) n).hom.hom
        (katoNATMk _ (ctrlRhoNNC P) n t₀)) = ellTateProjTwist (Ecurve ℓ) Qb n (ctrlχNC P) (ctrlPhiNC P t₀) := by
    rw [katoNATAHom_apply, katoDyE_mk]
  exact (congrArg (fun Q => Subtype.val ((ctrlCoeffLocalNC P hMk n).hom.hom.hom Q)) e2).trans e1

set_option maxRecDepth 1024 in
/-- **The layer formula at the constituent** (lane (d)'s `compareLocal_nativeSix_inducedNC`, in the form of
`tauPrime_beta_eq_map_phi_of_layers`). -/
theorem ctrl_layerNC (P : EllKatoCoreNC K fam x invv invR h1 hloc C eM) (hMk : k16S K.Mk = famS N fam x)
    (hfin : ∀ n, Finite (Ext.{0} (trivialZDisc (Gp 2))
      (torsMod (ellE ℓ (fam.h x)) (MonoidHom.id (Gp 2)) isOpenStab2 n) 1))
    (Ξ : (sysLoc (famS N fam x) (ellE ℓ (fam.h x)) invv invR hloc
      (placeTwo _ (two_mem_ellS hNp.ne_zero (fam.h x) (unusedPrimes fam.support (fam.h x))))).L)
    (hΞ : ∀ n, Ξ.1 n = nativeSixNC P hMk (ctrlψ₄NC P) (ctrlψ₂_eqNC P) n) (n : ℕ) :
    (compareLocal (famS N fam x) (ellE ℓ (fam.h x)) invv invR hloc
        (two_mem_ellS hNp.ne_zero (fam.h x) (unusedPrimes fam.support (fam.h x))) P.hM
        (ecurveTwistZ ℓ (fam.h x)) (ecurveTwistZ_map ℓ (fam.h x))
        (hgood_ell hℓ hNp (fam.sqfree x).ne_zero (unusedPrimes fam.support (fam.h x))) hfin Ξ).1 n =
      galoisExtEquiv ℚ_[2] katoLCOmega2 (torsMod (ellE ℓ (fam.h x)) (MonoidHom.id (Gp 2)) isOpenStab2 n) 1
        ((katoKLHqExtEquiv 1 (katoLCResDecomp.obj
            (katoNATA (katoShapT P.Z.L.L ((ctrlDNNC P : ℕ+) : ℕ)) (ctrlRhoNNC P) (ctrlHcNNC P) n))
          ((ctrlXNC P : katoLocPi 1 (katoNATA (katoShapT P.Z.L.L ((ctrlDNNC P : ℕ+) : ℕ)) (ctrlRhoNNC P) (ctrlHcNNC P))
            (katoNATA_tors _ _ (ctrlHcNNC P))) n)).comp
          (Abelian.Ext.mk₀ ((toFieldDiscreteGMod ℚ_[2] katoLCOmega2).functor.map (ctrlCkNC P hMk n))) (add_zero 1)) :=
  compareLocal_nativeSix_inducedNC P hMk hfin Ξ hΞ n

attribute [local instance] free_ellTate finite_ellTate isModuleTopology_T2E
/-- **S4 at a constituent** (the integral class identity, unconditional): for every local class `Ξ` with layers
`nativeSixNC P hMk (ctrlψ₄NC P) _`, `H¹(τ′)(β_h (compareLocal Ξ)) = H¹(Φ)(katoRPhi ctrlXNC)` in `H¹(T₂E′(χ))`, where
`τ′ = (tateBridge E′)⁻¹ ∘ (twist by √h)⁻¹` at `√h = katoQbarEquiv (ctrlCharEmb (4|h|) P.s)`. -/
theorem ctrl_tauPrime_beta_eqNC (P : EllKatoCoreNC K fam x invv invR h1 hloc C eM) (hMk : k16S K.Mk = famS N fam x)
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
    H1Z.map (T := T2E (ellE ℓ (fam.h x))) (T' := katoRTT (katoRTTwistRep (Ecurve ℓ) (ctrlχNC P)))
        (tauPrime (fam.odd x) (katoQbarEquiv_sq_of (ctrlCharEmb_sq P.hs2)))
        (tauPrime_rtt_equivariant (fam.odd x) (katoQbarEquiv_sq_of (ctrlCharEmb_sq P.hs2))
          (ctrlCharEmb_sq P.hs2) (ctrlCharEmb_ne_zero P.hs) rfl)
        (continuous_tauPrime (fam.odd x) (katoQbarEquiv_sq_of (ctrlCharEmb_sq P.hs2)))
        (katoBetaH (ellE ℓ (fam.h x)) hfin
          (compareLocal (famS N fam x) (ellE ℓ (fam.h x)) invv invR hloc
            (two_mem_ellS hNp.ne_zero (fam.h x) (unusedPrimes fam.support (fam.h x))) P.hM
            (ecurveTwistZ ℓ (fam.h x)) (ecurveTwistZ_map ℓ (fam.h x))
            (hgood_ell hℓ hNp (fam.sqfree x).ne_zero (unusedPrimes fam.support (fam.h x))) hfin Ξ)) =
      H1Z.map (T := katoRTT (ctrlRhoNNC P)) (T' := katoRTT (katoRTTwistRep (Ecurve ℓ) (ctrlχNC P))) (ctrlPhiNC P)
        (katoRTT_equivariant _ _ (ctrlPhi_equivariantNC P)) (IsModuleTopology.continuous_of_linearMap (ctrlPhiNC P))
        (katoRPhi (ctrlRhoNNC P) (ctrlHcNNC P) (fun _ _ => rfl) (ctrlXNC P)) :=
  tauPrime_beta_eq_map_phi_of_layers (fam.odd x) (katoQbarEquiv_sq_of (ctrlCharEmb_sq P.hs2))
    (ctrlCharEmb_sq P.hs2) (ctrlCharEmb_ne_zero P.hs) rfl hact' (ctrlRhoNNC P) (ctrlHcNNC P) (fun _ _ => rfl)
    (ctrlPhi_equivariantNC P) hfin _ (ctrlXNC P) (ctrlCkNC P hMk) (ctrlCk_pointsNC P hMk)
    (ctrl_layerNC P hMk hfin Ξ hΞ)

end Control

end ZInQ.Manuscript.RC.Even.ExpStar
