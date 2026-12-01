import ZInQKernel.Contrib.OneProof.RC.Even.ExpStarHiCoord

/-! # The native identification at a constituent (`hi`, modulo the Kato-side inputs)

`ctrl_nativeExpStarIdentificationLat` assembles PK-F's coordinate core `nativeExpStarIdentificationLat_of_class`
at a constituent from

* the pin conjunct `hK2 : K.loc2 = loc2V2Fam … (coordFamN coord₁) …` with the **canonical** `coord₁ = ctrlCoord1 Y₀`
  (the coordinate with value `1` at `f₀′ = fil0OfMeeting Y₀`), which makes `hdexp` definitional;
* the class identity `ctrl_hclass` (PK-F ed10a) and the meeting data `tauU`, `pinU`, `katoFormulaInput_rhoPrime`;
* the Kato-side inputs, as hypotheses: Kato's period `Y₀ ∈ Fil⁰` of the untwisted meeting object (`Y₀ ≠ 0`), the
  line `bU ∈ Fil⁰` of `ℚ₂ ⊗ T₂E′(χ)` with `bU = rB(√h) • Y₀`, Kato's formula input `hKm` on the node's rational
  representation and the projected formula `hproj`.

`ctrl_nativeTwistLinkLat` is the headline's `NativeTwistLinkLat` (through `nativeTwistLinkLat_of_lat`). -/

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

attribute [local instance] KatoNewformRep.acg KatoNewformRep.modQ KatoNewformRep.modZ KatoNewformRep.tower

attribute [local instance] katoShapT_free katoShapT_finite katoShapTTop katoShapT_isModuleTopology katoShapAction
  katoShapT_continuousSMul free_ellTate finite_ellTate isModuleTopology_T2E

section Coord1

variable {ℓ : ℕ} [(ellE ℓ 1).IsElliptic]

/-- **The canonical `coord₁`**: the coordinate on `Fil⁰ D_dR(V₂(E¹))` with value `1` at `f₀′ = fil0OfMeeting Y₀`
(L-C and L-D for `E¹` give `dim Fil⁰ = 1`). -/
def ctrlCoord1 (Y0 : Fil (katoRVV (katoRTTwistRep (Ecurve ℓ) 1)) 0) (hY0 : Y0 ≠ 0)
    (hC1 : V2DeRhamLeaf (ellE ℓ 1)) (hD1 : V2HodgeTateLeaf (ellE ℓ 1)) :
    Fil (V2E (ellE ℓ 1)) 0 →ₗ[ℚ_[2]] ℚ_[2] :=
  coordOfFil0 (fil0OfMeeting Y0) (fil0OfMeeting_ne_zero Y0 hY0) (finrank_Fil0_V2E (ellE ℓ 1) hC1 hD1).2

theorem ctrlCoord1_self (Y0 : Fil (katoRVV (katoRTTwistRep (Ecurve ℓ) 1)) 0) (hY0 : Y0 ≠ 0)
    (hC1 : V2DeRhamLeaf (ellE ℓ 1)) (hD1 : V2HodgeTateLeaf (ellE ℓ 1)) :
    ctrlCoord1 Y0 hY0 hC1 hD1 (fil0OfMeeting Y0) = 1 :=
  coordOfFil0_self _ _ _

theorem ker_ctrlCoord1 (Y0 : Fil (katoRVV (katoRTTwistRep (Ecurve ℓ) 1)) 0) (hY0 : Y0 ≠ 0)
    (hC1 : V2DeRhamLeaf (ellE ℓ 1)) (hD1 : V2HodgeTateLeaf (ellE ℓ 1)) :
    LinearMap.ker (ctrlCoord1 Y0 hY0 hC1 hD1) = ⊥ :=
  ker_coordOfFil0 _ _ _

end Coord1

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

/-- **`hdexp` under the pin** (definitional): once `K.loc2 = loc2V2Fam … (coordFamN coord₁) …`, the `2`-adic
`dexp` of a local class is `coordFamN coord₁ (expStar (ratV2 (β (compareLocal Ξ))))`. -/
theorem ellDexp_eq_of_pin (P : EllKatoCore K fam x invv invR h1 hloc C eM)
    (hfin : ∀ (h : ℤ), Odd h → ∀ n, Finite (Ext.{0} (trivialZDisc (Gp 2))
      (torsMod (ellE ℓ h) (MonoidHom.id (Gp 2)) isOpenStab2 n) 1))
    (β : (h : ℤ) → (hh : Odd h) → (sysΩ2 (ellE ℓ h) (hfin h hh)).L ≃ₗ[ℤ_[2]] H1Z (T2E (ellE ℓ h)))
    {ψ : GK 2 ⊥ →* Multiplicative ℚ_[2]} (hK : ∀ h : ℤ, Odd h → KatoFormulaInput ψ (V2E (ellE ℓ h)))
    (coord1 : Fil (V2E (ellE ℓ 1)) 0 →ₗ[ℚ_[2]] ℚ_[2]) (hc1 : LinearMap.ker coord1 = ⊥)
    (hP352 : ∀ (h : ℤ) (hh : Odd h) (y : (sysΩ2 (ellE ℓ h) (hfin h hh)).L),
      y ∈ @KΩ2 (ellE ℓ h) (ellE_isElliptic_of_odd hℓ hh) (hfin h hh) ↔
        @ratV2 (ellE ℓ h) (ellE_isElliptic_of_odd hℓ hh) (β h hh y) ∈ H1g (V2E (ellE ℓ h)))
    (hK2 : K.loc2 = loc2V2Fam (fun _ hh => ellE_isElliptic_of_odd hℓ hh) hfin β hK (coordFamN coord1)
      (ker_coordFamN coord1 hc1) hP352)
    (Ξ : (sysLoc (famS N fam x) (ellE ℓ (fam.h x)) invv invR hloc
      (placeTwo _ (two_mem_ellS hNp.ne_zero (fam.h x) (unusedPrimes fam.support (fam.h x))))).L) :
    ellDexp K fam x invv invR hloc P.hM Ξ =
      coordFamN coord1 (fam.h x) (fam.odd x)
        (expStar (V2E (ellE ℓ (fam.h x))) (hK _ (fam.odd x))
          (ratV2 (ellE ℓ (fam.h x)) (β (fam.h x) (fam.odd x)
            (compareLocal (famS N fam x) (ellE ℓ (fam.h x)) invv invR hloc
              (two_mem_ellS hNp.ne_zero (fam.h x) (unusedPrimes fam.support (fam.h x))) P.hM
              (ecurveTwistZ ℓ (fam.h x)) (ecurveTwistZ_map ℓ (fam.h x))
              (hgood_ell hℓ hNp (fam.sqfree x).ne_zero (unusedPrimes fam.support (fam.h x)))
              (hfin (fam.h x) (fam.odd x)) Ξ)))) := by
  unfold ellDexp
  rw [hK2]
  rfl

/-- **The native identification at a constituent** (`NativeExpStarIdentificationLat`), from the pin conjunct with the
canonical `coord₁`, the leaves (Tate–Sen, L-C for `E^h`, `dim Fil⁰ = 1` for `E¹`) and the Kato-side inputs (`Y₀`,
`bU = rB(√h) • Y₀`, `hKm`, `hproj`). -/
theorem ctrl_nativeExpStarIdentificationLat [(ellE ℓ 1).IsElliptic]
    (P : EllKatoCore K fam x invv invR h1 hloc C eM) (hMk : k16S K.Mk = famS N fam x)
    (hfin : ∀ (h : ℤ), Odd h → ∀ n, Finite (Ext.{0} (trivialZDisc (Gp 2))
      (torsMod (ellE ℓ h) (MonoidHom.id (Gp 2)) isOpenStab2 n) 1))
    (hKfam : ∀ h : ℤ, Odd h → KatoFormulaInput (logChi 2 ⊥) (V2E (ellE ℓ h)))
    (hTS : TateSenH1) (hLCh : V2DeRhamLeaf (ellE ℓ (fam.h x)))
    (hC1 : V2DeRhamLeaf (ellE ℓ 1)) (hD1 : V2HodgeTateLeaf (ellE ℓ 1))
    (Y0 : Fil (katoRVV (katoRTTwistRep (Ecurve ℓ) 1)) 0) (hY0 : Y0 ≠ 0)
    (hP352 : ∀ (h : ℤ) (hh : Odd h) (y : (sysΩ2 (ellE ℓ h) (hfin h hh)).L),
      y ∈ @KΩ2 (ellE ℓ h) (ellE_isElliptic_of_odd hℓ hh) (hfin h hh) ↔
        @ratV2 (ellE ℓ h) (ellE_isElliptic_of_odd hℓ hh)
          (katoBetaHFam (fun _ hh => ellE_isElliptic_of_odd hℓ hh) hfin h hh y) ∈ H1g (V2E (ellE ℓ h)))
    (hK2 : K.loc2 = loc2V2Fam (fun _ hh => ellE_isElliptic_of_odd hℓ hh) hfin
      (katoBetaHFam (fun _ hh => ellE_isElliptic_of_odd hℓ hh) hfin) hKfam
      (coordFamN (ctrlCoord1 Y0 hY0 hC1 hD1)) (ker_coordFamN _ (ker_ctrlCoord1 Y0 hY0 hC1 hD1)) hP352)
    [DistribMulAction (katoLCOmega2 ≃ₐ[ℚ_[2]] katoLCOmega2) (ellTate (Ecurve ℓ) katoGTOmega)]
    (hact' : ∀ (σ : katoLCOmega2 ≃ₐ[ℚ_[2]] katoLCOmega2) (y : ellTate (Ecurve ℓ) katoGTOmega),
      σ • y = katoRTTwistRep (Ecurve ℓ) (ctrlχ P) (katoLCIota σ) y)
    [IsModuleTopology ℤ_[2] (ellTate (Ecurve ℓ) katoGTOmega)]
    [ContinuousSMul (katoLCOmega2 ≃ₐ[ℚ_[2]] katoLCOmega2) (ellTate (Ecurve ℓ) katoGTOmega)]
    (bU : Fil (katoRVV (katoRTTwistRep (Ecurve ℓ) (ctrlχ P))) 0)
    (hbU : ((bU : DdR (katoRVV (katoRTTwistRep (Ecurve ℓ) (ctrlχ P)))) :
        BdR 2 ⊗[ℚ_[2]] katoRVV (katoRTTwistRep (Ecurve ℓ) (ctrlχ P))) =
      rB 2 ((katoQbarEquiv (ctrlCharEmb P.D P.s) : algebraicClosure ℚ (PadicAlgCl 2)) : PadicAlgCl 2) •
        ((Y0 : DdR (katoRVV (katoRTTwistRep (Ecurve ℓ) 1))) : BdR 2 ⊗[ℚ_[2]] katoRVV (katoRTTwistRep (Ecurve ℓ) 1)))
    (hKm : KatoFormulaInput (logChi 2 ⊥) (katoRVV (ctrlRhoN P)))
    (hproj : DdR.mapFil0 (katoRVMap (ctrlRhoN P) (katoRTTwistRep (Ecurve ℓ) (ctrlχ P)) (ctrlPhi P))
        (katoRVMap_equivariant _ _ (ctrlPhi_equivariant P))
        (expStar (katoRVV (ctrlRhoN P)) hKm
          (katoRRat (ctrlRhoN P) (katoRPhi (ctrlRhoN P) (ctrlHcN P) (fun _ _ => rfl) (ctrlX P)))) =
      ((2 : ℚ_[2]) ^ katoLatIdx P.Z.L * P.κ) • bU) :
    NativeExpStarIdentificationLat P hMk :=
  nativeExpStarIdentificationLat_of_class P hMk (katoQbarEquiv_sq_of (ctrlCharEmb_sq P.hs2))
    (pinU (ctrlCharEmb_sq P.hs2) (ctrlCharEmb_ne_zero P.hs)) (pinU_injective _ _)
    (tauU (fam.odd x) (katoQbarEquiv_sq_of (ctrlCharEmb_sq P.hs2)) (ctrlCharEmb_sq P.hs2) (ctrlCharEmb_ne_zero P.hs))
    (tauU_eq_pinU _ _ _ _)
    (tauU_equivariant (fam.odd x) (katoQbarEquiv_sq_of (ctrlCharEmb_sq P.hs2)) (ctrlCharEmb_sq P.hs2)
      (ctrlCharEmb_ne_zero P.hs) rfl)
    (tauU_continuous _ _ _ _)
    (ctrlCoord1 Y0 hY0 hC1 hD1) (fil0OfMeeting Y0) (ctrlCoord1_self Y0 hY0 hC1 hD1) bU
    (hbU.trans (by rw [lTensor_pinU_fil0OfMeeting]))
    (hKfam (fam.h x) (fam.odd x))
    (katoFormulaInput_rhoPrime (fam.odd x) (katoQbarEquiv_sq_of (ctrlCharEmb_sq P.hs2)) (ctrlCharEmb_sq P.hs2)
      (ctrlCharEmb_ne_zero P.hs) rfl hTS hLCh hact')
    hKm (katoRVMap (ctrlRhoN P) (katoRTTwistRep (Ecurve ℓ) (ctrlχ P)) (ctrlPhi P))
    (katoRVMap_equivariant _ _ (ctrlPhi_equivariant P)) (katoRVMap_continuous _ _)
    (fun Ξ => ratV2 (ellE ℓ (fam.h x))
      (katoBetaHFam (fun _ hh => ellE_isElliptic_of_odd hℓ hh) hfin (fam.h x) (fam.odd x)
        (compareLocal (famS N fam x) (ellE ℓ (fam.h x)) invv invR hloc
          (two_mem_ellS hNp.ne_zero (fam.h x) (unusedPrimes fam.support (fam.h x))) P.hM
          (ecurveTwistZ ℓ (fam.h x)) (ecurveTwistZ_map ℓ (fam.h x))
          (hgood_ell hℓ hNp (fam.sqfree x).ne_zero (unusedPrimes fam.support (fam.h x)))
          (hfin (fam.h x) (fam.odd x)) Ξ)))
    (ellDexp_eq_of_pin P hfin _ hKfam _ (ker_ctrlCoord1 Y0 hY0 hC1 hD1) hP352 hK2)
    _ (fun Ξ hΞ => ctrl_hclass P hMk (hfin (fam.h x) (fam.odd x)) Ξ hΞ hact') hproj

/-- **The headline's `NativeTwistLinkLat` at a constituent** (`nativeTwistLinkLat_of_lat` of
`ctrl_nativeExpStarIdentificationLat`), under the same hypotheses. -/
theorem ctrl_nativeTwistLinkLat [(ellE ℓ 1).IsElliptic]
    (P : EllKatoCore K fam x invv invR h1 hloc C eM) (hMk : k16S K.Mk = famS N fam x)
    (hfin : ∀ (h : ℤ), Odd h → ∀ n, Finite (Ext.{0} (trivialZDisc (Gp 2))
      (torsMod (ellE ℓ h) (MonoidHom.id (Gp 2)) isOpenStab2 n) 1))
    (hKfam : ∀ h : ℤ, Odd h → KatoFormulaInput (logChi 2 ⊥) (V2E (ellE ℓ h)))
    (hTS : TateSenH1) (hLCh : V2DeRhamLeaf (ellE ℓ (fam.h x)))
    (hC1 : V2DeRhamLeaf (ellE ℓ 1)) (hD1 : V2HodgeTateLeaf (ellE ℓ 1))
    (Y0 : Fil (katoRVV (katoRTTwistRep (Ecurve ℓ) 1)) 0) (hY0 : Y0 ≠ 0)
    (hP352 : ∀ (h : ℤ) (hh : Odd h) (y : (sysΩ2 (ellE ℓ h) (hfin h hh)).L),
      y ∈ @KΩ2 (ellE ℓ h) (ellE_isElliptic_of_odd hℓ hh) (hfin h hh) ↔
        @ratV2 (ellE ℓ h) (ellE_isElliptic_of_odd hℓ hh)
          (katoBetaHFam (fun _ hh => ellE_isElliptic_of_odd hℓ hh) hfin h hh y) ∈ H1g (V2E (ellE ℓ h)))
    (hK2 : K.loc2 = loc2V2Fam (fun _ hh => ellE_isElliptic_of_odd hℓ hh) hfin
      (katoBetaHFam (fun _ hh => ellE_isElliptic_of_odd hℓ hh) hfin) hKfam
      (coordFamN (ctrlCoord1 Y0 hY0 hC1 hD1)) (ker_coordFamN _ (ker_ctrlCoord1 Y0 hY0 hC1 hD1)) hP352)
    [DistribMulAction (katoLCOmega2 ≃ₐ[ℚ_[2]] katoLCOmega2) (ellTate (Ecurve ℓ) katoGTOmega)]
    (hact' : ∀ (σ : katoLCOmega2 ≃ₐ[ℚ_[2]] katoLCOmega2) (y : ellTate (Ecurve ℓ) katoGTOmega),
      σ • y = katoRTTwistRep (Ecurve ℓ) (ctrlχ P) (katoLCIota σ) y)
    [IsModuleTopology ℤ_[2] (ellTate (Ecurve ℓ) katoGTOmega)]
    [ContinuousSMul (katoLCOmega2 ≃ₐ[ℚ_[2]] katoLCOmega2) (ellTate (Ecurve ℓ) katoGTOmega)]
    (bU : Fil (katoRVV (katoRTTwistRep (Ecurve ℓ) (ctrlχ P))) 0)
    (hbU : ((bU : DdR (katoRVV (katoRTTwistRep (Ecurve ℓ) (ctrlχ P)))) :
        BdR 2 ⊗[ℚ_[2]] katoRVV (katoRTTwistRep (Ecurve ℓ) (ctrlχ P))) =
      rB 2 ((katoQbarEquiv (ctrlCharEmb P.D P.s) : algebraicClosure ℚ (PadicAlgCl 2)) : PadicAlgCl 2) •
        ((Y0 : DdR (katoRVV (katoRTTwistRep (Ecurve ℓ) 1))) : BdR 2 ⊗[ℚ_[2]] katoRVV (katoRTTwistRep (Ecurve ℓ) 1)))
    (hKm : KatoFormulaInput (logChi 2 ⊥) (katoRVV (ctrlRhoN P)))
    (hproj : DdR.mapFil0 (katoRVMap (ctrlRhoN P) (katoRTTwistRep (Ecurve ℓ) (ctrlχ P)) (ctrlPhi P))
        (katoRVMap_equivariant _ _ (ctrlPhi_equivariant P))
        (expStar (katoRVV (ctrlRhoN P)) hKm
          (katoRRat (ctrlRhoN P) (katoRPhi (ctrlRhoN P) (ctrlHcN P) (fun _ _ => rfl) (ctrlX P)))) =
      ((2 : ℚ_[2]) ^ katoLatIdx P.Z.L * P.κ) • bU) :
    NativeTwistLinkLat P hMk :=
  nativeTwistLinkLat_of_lat P hMk (ctrl_nativeExpStarIdentificationLat P hMk hfin hKfam hTS hLCh hC1 hD1 Y0 hY0 hP352
    hK2 hact' bU hbU hKm hproj)

end Control

end ZInQ.Manuscript.RC.Even.ExpStar
