import ZInQKernel.Contrib.OneProof.RC.Even.ExpStarS4Layer
import ZInQKernel.Contrib.OneProof.RC.Even.AppEControlNatLayerExt

/-! # S4 at a constituent: the integral class identity for the native six-term class

At a constituent `P` (`√h = ctrlCharEmb (4|h|) P.s`, node level `4d`, `d = ctrlD P`), the six-term layer formula
`compareLocal_nativeSix_induced` (lane (d)'s S1) and the points formula of its coefficient map
`Cₙ = Φₙ ≫ Res(katoDyE n) ≫ ctrlCoeffLocal n` close the layer identities of `tauPrime_beta_eq_map_phi_of_layers`:

* `ctrlDN`, `ctrlRhoN`, `ctrlHcN`, `ctrlPsiN`, `ctrlPhi` (Kato's coefficient `katoPhiLat` at `katoLatIdx`, the
  character `ψ_N` of `katoChiPartLvl0`), `ctrlPhi_equivariant`, `ctrlX` (Kato's induced class at the node, the
  limit of the layers `katoLvl0Layer … (P.Z.z d) n`), `ctrl_katoLvl0Lim` (`katoLvl0Lim … = 1 ⊗ ctrlX`);
* `ctrlCk` (the coefficient map `Cₙ`), `ctrlCk_points` (its points formula), `ctrl_layer` (the layer formula);
* **`ctrl_tauPrime_beta_eq`**: `H¹(τ′)(β_h (compareLocal Ξ)) = H¹(Φ)(katoRPhi ctrlX)` in `H¹(T₂E′(χ))` for every local
  class `Ξ` with layers `nativeSix P hMk (ctrlψ₄ P) _`. -/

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

/-- The node level `4d` of a constituent. -/
abbrev ctrlDN (P : EllKatoCore K fam x invv invR h1 hloc C eM) : ℕ+ := Nat.toPNat' (4 * ((ctrlD P : ℕ+) : ℕ))

/-- The node's representation (Shapiro induction of `L(1)` to level `4d`). -/
abbrev ctrlRhoN (P : EllKatoCore K fam x invv invR h1 hloc C eM) :=
  katoShapRho P.Z.L.L (katoL1Rep K.W P.Z.L) ((ctrlDN P : ℕ+) : ℕ)

theorem ctrlHcN (P : EllKatoCore K fam x invv invR h1 hloc C eM) :
    KatoContinuous (katoShapT P.Z.L.L ((ctrlDN P : ℕ+) : ℕ)) (ctrlRhoN P) :=
  katoShapCont _ (katoL1Cont P.Z.L)

/-- The Dirichlet character `ψ_N` of the constituent's `χ`-part. -/
abbrev ctrlPsiN (P : EllKatoCore K fam x invv invR h1 hloc C eM) : (ZMod ((ctrlDN P : ℕ+) : ℕ))ˣ →* ℤˣ :=
  katoCrtChar _ (ctrlD P) (katoToPNat'_four (ctrlD P)) (ctrlD_odd P) (ctrlψ₄ P) (ctrlψ P)

theorem ctrlχ_eq_psiN (P : EllKatoCore K fam x invv invR h1 hloc C eM) (σ : katoGTOmega ≃ₐ[ℚ] katoGTOmega) :
    ctrlχ P σ = ctrlPsiN P (katoCycD _ σ) :=
  katoCrtChar_spec _ (ctrlD P) (katoToPNat'_four (ctrlD P)) (ctrlD_odd P) (ctrlψ₄ P) (ctrlψ P) (ctrlψ₂ P)
    (ctrlψ₂_eq P) (ctrlχo P) (ctrlχ P)
    (ctrlCharChiOdd_apply P.D P.s P.hs (fam.h x) P.hs2 (fam.sqfree x) (fam.odd x))
    (ctrlyD.ctrl_hfac' P) σ

/-- Kato's coefficient `Φ` of the constituent (`katoPhiLat` at `katoLatIdx`, character `ψ_N`). -/
abbrev ctrlPhi (P : EllKatoCore K fam x invv invR h1 hloc C eM) :=
  katoPhiLat P.Z.L (katoLatIdx P.Z.L) (katoLatIdx_spec P.Z.L) (ctrlPsiN P)

theorem ctrlPhi_equivariant (P : EllKatoCore K fam x invv invR h1 hloc C eM) :
    KatoEquivariant (ctrlPhi P) (ctrlRhoN P) (katoRTTwistRep (Ecurve ℓ) (ctrlχ P)) :=
  katoPhiLat_equivariant P.Z.L (katoLatIdx P.Z.L) (katoLatIdx_spec P.Z.L) _ (ctrlχ P) (ctrlχ_eq_psiN P)

/-- **Kato's induced class at the node** (integral): the compatible family of the layers
`katoLvl0Layer … (P.Z.z d) n`. -/
def ctrlX (P : EllKatoCore K fam x invv invR h1 hloc C eM) :
    katoLocLim 1 (katoLA P.Z.L (ctrlDN P)) (katoLt P.Z.L (ctrlDN P)) (katoLA_tors P.Z.L (ctrlDN P)) :=
  ⟨fun m => katoLvl0Layer P.Z.L (ctrlD P) (ctrlDN P) (katoToPNat'_four (ctrlD P)) (ctrlD_odd P) (P.Z.z (ctrlD P)) m,
    fun m => katoLvl0Layer_tm P.Z.L (ctrlD P) (ctrlDN P) (katoToPNat'_four (ctrlD P)) (ctrlD_odd P)
      (P.Z.z (ctrlD P)) m⟩

theorem ctrl_katoLvl0Lim (P : EllKatoCore K fam x invv invR h1 hloc C eM) :
    katoLvl0Lim P.Z.L (ctrlD P) (ctrlDN P) (katoToPNat'_four (ctrlD P)) (ctrlD_odd P) (P.Z.z (ctrlD P)) =
      (1 : ℚ_[2]) ⊗ₜ[ℤ_[2]] ctrlX P :=
  rfl

/-- **The coefficient map `Cₙ = Φₙ ≫ Res(katoDyE n) ≫ ctrlCoeffLocal n`** of the constituent's six-term layer. -/
def ctrlCk (P : EllKatoCore K fam x invv invR h1 hloc C eM) (hMk : k16S K.Mk = famS N fam x) (n : ℕ) :
    katoLCResDecomp.obj (katoNATA (katoShapT P.Z.L.L ((ctrlDN P : ℕ+) : ℕ)) (ctrlRhoN P) (ctrlHcN P) n) ⟶
      torsMod (ellE ℓ (fam.h x)) (MonoidHom.id (Gp 2)) isOpenStab2 n :=
  ctrlPhiCoeff P n ≫ katoLCResDecomp.map (katoDyE (ctrlχ P) (ctrlχ_isOpen P) n).hom ≫ ctrlCoeffLocal P hMk n

/-- `katoQbarEquiv s` is a square root of `h` in `ℚ̄₂` when `s` is one in `ℚ̄`. -/
theorem katoQbarEquiv_sq_of {s : katoGTOmega} {q : ℚ} (hs : s ^ 2 = (q : katoGTOmega)) :
    katoQbarEquiv s ^ 2 = algebraMap ℚ (algebraicClosure ℚ (PadicAlgCl 2)) q := by
  rw [← map_pow, hs, map_ratCast]
  exact (eq_ratCast _ _).symm

/-- **The points formula of `Cₙ`**: the class of `t₀` goes to the local coefficient image `qbarEmb (scale_s P)` of
the level-`n` point `P` of `Φ t₀`. -/
theorem ctrlCk_points (P : EllKatoCore K fam x invv invR h1 hloc C eM) (hMk : k16S K.Mk = famS N fam x) (n : ℕ)
    (t₀ : katoShapT P.Z.L.L ((ctrlDN P : ℕ+) : ℕ)) :
    ((show ellTorsion (ellE ℓ (fam.h x)) (Ωp 2) n from
        DiscMod.tauMap (ctrlCk P hMk n) (katoLTPi (ctrlRhoN P) (ctrlHcN P) (fun _ _ => rfl) n t₀)) :
        ellPoints (ellE ℓ (fam.h x)) (Ωp 2)) =
      Affine.Point.map (W' := ellE ℓ (fam.h x)) (qbarEmb (Ωp 2))
        (appEBdScale (qtwistScaleData (Ecurve ℓ) (ecurve_a₁ ℓ) (ecurve_a₃ ℓ) (ctrlCharEmb P.D P.s)
          (ctrlCharEmb_sq P.hs2) (ctrlCharEmb_ne_zero P.hs))
          (ellTateProj (Ecurve ℓ) katoGTOmega n (ctrlPhi P t₀) : ellPoints (Ecurve ℓ) katoGTOmega)) := by
  have e1 := ctrlCoeffLocal_apply P hMk n (ellTateProjTwist (Ecurve ℓ) Qb n (ctrlχ P) (ctrlPhi P t₀))
  have e2 : (katoDyE (ctrlχ P) (ctrlχ_isOpen P) n).hom.hom.hom
      ((katoNATAHom (ctrlHcN P) (katoRTTwistRep_cont (ctrlχ P) (ctrlχ_isOpen P)) (ctrlPhi_equivariant P) n).hom.hom
        (katoNATMk _ (ctrlRhoN P) n t₀)) = ellTateProjTwist (Ecurve ℓ) Qb n (ctrlχ P) (ctrlPhi P t₀) := by
    rw [katoNATAHom_apply, katoDyE_mk]
  exact (congrArg (fun Q => Subtype.val ((ctrlCoeffLocal P hMk n).hom.hom.hom Q)) e2).trans e1

-- `maxRecDepth 1024`: elaborating the layer formula as stated here identifies the coefficient map of the six-term
-- layer (a morphism between `katoLA` objects) with `functor.map (ctrlCk P hMk n)` between `katoNATA` objects by
-- unfolding; that check exceeds the default depth. Minimum measured singly: the default fails, 1024 passes.
set_option maxRecDepth 1024 in
/-- **The layer formula at the constituent** (lane (d)'s `compareLocal_nativeSix_induced`, in the form of
`tauPrime_beta_eq_map_phi_of_layers`). -/
theorem ctrl_layer (P : EllKatoCore K fam x invv invR h1 hloc C eM) (hMk : k16S K.Mk = famS N fam x)
    (hfin : ∀ n, Finite (Ext.{0} (trivialZDisc (Gp 2))
      (torsMod (ellE ℓ (fam.h x)) (MonoidHom.id (Gp 2)) isOpenStab2 n) 1))
    (Ξ : (sysLoc (famS N fam x) (ellE ℓ (fam.h x)) invv invR hloc
      (placeTwo _ (two_mem_ellS hNp.ne_zero (fam.h x) (unusedPrimes fam.support (fam.h x))))).L)
    (hΞ : ∀ n, Ξ.1 n = nativeSix P hMk (ctrlψ₄ P) (ctrlψ₂_eq P) n) (n : ℕ) :
    (compareLocal (famS N fam x) (ellE ℓ (fam.h x)) invv invR hloc
        (two_mem_ellS hNp.ne_zero (fam.h x) (unusedPrimes fam.support (fam.h x))) P.hM
        (ecurveTwistZ ℓ (fam.h x)) (ecurveTwistZ_map ℓ (fam.h x))
        (hgood_ell hℓ hNp (fam.sqfree x).ne_zero (unusedPrimes fam.support (fam.h x))) hfin Ξ).1 n =
      galoisExtEquiv ℚ_[2] katoLCOmega2 (torsMod (ellE ℓ (fam.h x)) (MonoidHom.id (Gp 2)) isOpenStab2 n) 1
        ((katoKLHqExtEquiv 1 (katoLCResDecomp.obj
            (katoNATA (katoShapT P.Z.L.L ((ctrlDN P : ℕ+) : ℕ)) (ctrlRhoN P) (ctrlHcN P) n))
          ((ctrlX P : katoLocPi 1 (katoNATA (katoShapT P.Z.L.L ((ctrlDN P : ℕ+) : ℕ)) (ctrlRhoN P) (ctrlHcN P))
            (katoNATA_tors _ _ (ctrlHcN P))) n)).comp
          (Abelian.Ext.mk₀ ((toFieldDiscreteGMod ℚ_[2] katoLCOmega2).functor.map (ctrlCk P hMk n))) (add_zero 1)) :=
  compareLocal_nativeSix_induced P hMk hfin Ξ hΞ n

attribute [local instance] free_ellTate finite_ellTate isModuleTopology_T2E

/-- **S4 at a constituent** (the integral class identity, unconditional): for every local class `Ξ` with layers
`nativeSix P hMk (ctrlψ₄ P) _`, `H¹(τ′)(β_h (compareLocal Ξ)) = H¹(Φ)(katoRPhi ctrlX)` in `H¹(T₂E′(χ))`, where
`τ′ = (tateBridge E′)⁻¹ ∘ (twist by √h)⁻¹` at `√h = katoQbarEquiv (ctrlCharEmb (4|h|) P.s)`. -/
theorem ctrl_tauPrime_beta_eq (P : EllKatoCore K fam x invv invR h1 hloc C eM) (hMk : k16S K.Mk = famS N fam x)
    (hfin : ∀ n, Finite (Ext.{0} (trivialZDisc (Gp 2))
      (torsMod (ellE ℓ (fam.h x)) (MonoidHom.id (Gp 2)) isOpenStab2 n) 1))
    (Ξ : (sysLoc (famS N fam x) (ellE ℓ (fam.h x)) invv invR hloc
      (placeTwo _ (two_mem_ellS hNp.ne_zero (fam.h x) (unusedPrimes fam.support (fam.h x))))).L)
    (hΞ : ∀ n, Ξ.1 n = nativeSix P hMk (ctrlψ₄ P) (ctrlψ₂_eq P) n)
    [DistribMulAction (katoLCOmega2 ≃ₐ[ℚ_[2]] katoLCOmega2) (ellTate (Ecurve ℓ) katoGTOmega)]
    (hact' : ∀ (σ : katoLCOmega2 ≃ₐ[ℚ_[2]] katoLCOmega2) (y : ellTate (Ecurve ℓ) katoGTOmega),
      σ • y = katoRTTwistRep (Ecurve ℓ) (ctrlχ P) (katoLCIota σ) y)
    [IsModuleTopology ℤ_[2] (ellTate (Ecurve ℓ) katoGTOmega)]
    [ContinuousSMul (katoLCOmega2 ≃ₐ[ℚ_[2]] katoLCOmega2) (ellTate (Ecurve ℓ) katoGTOmega)] :
    H1Z.map (T := T2E (ellE ℓ (fam.h x))) (T' := katoRTT (katoRTTwistRep (Ecurve ℓ) (ctrlχ P)))
        (tauPrime (fam.odd x) (katoQbarEquiv_sq_of (ctrlCharEmb_sq P.hs2)))
        (tauPrime_rtt_equivariant (fam.odd x) (katoQbarEquiv_sq_of (ctrlCharEmb_sq P.hs2))
          (ctrlCharEmb_sq P.hs2) (ctrlCharEmb_ne_zero P.hs) rfl)
        (continuous_tauPrime (fam.odd x) (katoQbarEquiv_sq_of (ctrlCharEmb_sq P.hs2)))
        (katoBetaH (ellE ℓ (fam.h x)) hfin
          (compareLocal (famS N fam x) (ellE ℓ (fam.h x)) invv invR hloc
            (two_mem_ellS hNp.ne_zero (fam.h x) (unusedPrimes fam.support (fam.h x))) P.hM
            (ecurveTwistZ ℓ (fam.h x)) (ecurveTwistZ_map ℓ (fam.h x))
            (hgood_ell hℓ hNp (fam.sqfree x).ne_zero (unusedPrimes fam.support (fam.h x))) hfin Ξ)) =
      H1Z.map (T := katoRTT (ctrlRhoN P)) (T' := katoRTT (katoRTTwistRep (Ecurve ℓ) (ctrlχ P))) (ctrlPhi P)
        (katoRTT_equivariant _ _ (ctrlPhi_equivariant P)) (IsModuleTopology.continuous_of_linearMap (ctrlPhi P))
        (katoRPhi (ctrlRhoN P) (ctrlHcN P) (fun _ _ => rfl) (ctrlX P)) :=
  tauPrime_beta_eq_map_phi_of_layers (fam.odd x) (katoQbarEquiv_sq_of (ctrlCharEmb_sq P.hs2))
    (ctrlCharEmb_sq P.hs2) (ctrlCharEmb_ne_zero P.hs) rfl hact' (ctrlRhoN P) (ctrlHcN P) (fun _ _ => rfl)
    (ctrlPhi_equivariant P) hfin _ (ctrlX P) (ctrlCk P hMk) (ctrlCk_points P hMk)
    (ctrl_layer P hMk hfin Ξ hΞ)

end Control

end ZInQ.Manuscript.RC.Even.ExpStar
