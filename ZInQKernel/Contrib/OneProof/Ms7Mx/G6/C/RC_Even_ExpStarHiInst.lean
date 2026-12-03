import ZInQKernel.Contrib.OneProof.RC.Even.ExpStarHiInst
import ZInQKernel.Contrib.OneProof.Ms7Mx.G6.C.RC_Even_ExpStarHiFinal
import ZInQKernel.Contrib.OneProof.Ms7Mx.G6.C.RC_Even_AppEKatoRouteAWire
import ZInQKernel.Contrib.OneProof.Ms7Mx.G6.C.RC_Even_ExpStarS4Line

/-! Edition C copy of `ZInQKernel.Contrib.OneProof.RC.Even.ExpStarHiInst` (generated): its declarations over the central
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
attribute [local instance] KatoNewformRep.acg KatoNewformRep.modQ KatoNewformRep.modZ KatoNewformRep.tower
attribute [local instance] katoShapT_free katoShapT_finite katoShapTTop katoShapT_isModuleTopology katoShapAction
  katoShapT_continuousSMul free_ellTate finite_ellTate isModuleTopology_T2E

section Coord1U

variable {ℓ N : ℕ} {hℓ : ℓ ≠ 0} {hNp : EllPinnedN ℓ N} [(Ecurve ℓ).IsElliptic]
  {L : CentralNormalizationNC (Ecurve ℓ)} {cE : ℕ} [(ellE ℓ 1).IsElliptic]
open Classical in
/-- **The canonical `coord₁` of `K`**: `ctrlCoord1 (ctrlY0NC K)` (value `1` at `f₀′ = fil0OfMeeting (ctrlY0NC K)`) when
Kato's newform class `f₀` is nonzero, a fixed nonzero coordinate otherwise. -/
def ellCoord1NC (K : EllKatoUniformNC ℓ N hℓ hNp L cE) (hC1 : V2DeRhamLeaf (ellE ℓ 1))
    (hD1 : V2HodgeTateLeaf (ellE ℓ 1)) : Fil (V2E (ellE ℓ 1)) 0 →ₗ[ℚ_[2]] ℚ_[2] :=
  if hf : K.PdDR.f₀ = 0 then
    coordOfFil0 (exists_ne_zero_Fil0 hC1 hD1).choose (exists_ne_zero_Fil0 hC1 hD1).choose_spec
      (finrank_Fil0_V2E (ellE ℓ 1) hC1 hD1).2
  else ctrlCoord1 (ctrlY0NC K) (ctrlY0_ne_zeroNC K hf) hC1 hD1

theorem ellCoord1_eqNC (K : EllKatoUniformNC ℓ N hℓ hNp L cE) (hC1 : V2DeRhamLeaf (ellE ℓ 1))
    (hD1 : V2HodgeTateLeaf (ellE ℓ 1)) (hf : K.PdDR.f₀ ≠ 0) :
    ellCoord1NC K hC1 hD1 = ctrlCoord1 (ctrlY0NC K) (ctrlY0_ne_zeroNC K hf) hC1 hD1 := by
  unfold ellCoord1NC
  exact dite_eq_right_of_eq_false (eq_false hf)

theorem ker_ellCoord1NC (K : EllKatoUniformNC ℓ N hℓ hNp L cE) (hC1 : V2DeRhamLeaf (ellE ℓ 1))
    (hD1 : V2HodgeTateLeaf (ellE ℓ 1)) : LinearMap.ker (ellCoord1NC K hC1 hD1) = ⊥ := by
  unfold ellCoord1NC
  split_ifs with hf
  · exact ker_coordOfFil0 _ _ _
  · exact ker_ctrlCoord1 _ _ _ _

end Coord1U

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
/-- **Kato's newform class is nonzero at every constituent**: otherwise `hper` gives `Ω^± • (1 ⊗ e_B^±) = 0`, while
`Ω^± = r^± Ω^±_L` (`hcompat`) is nonzero and `e_B^± ≠ 0` (`heB`). -/
theorem ctrl_f₀_ne_zeroNC (P : EllKatoCoreNC K fam x invv invR h1 hloc C eM) : K.PdDR.f₀ ≠ 0 := by
  intro h0
  obtain ⟨hr, hΩeq⟩ := P.hcompat
  have hΩ : (P.Zl.toZetaDataWith P.zl).Ωper (decide (0 < fam.h x)) ≠ 0 := by
    rw [hΩeq]
    by_cases h : 0 < fam.h x
    · simp only [h, ↓reduceIte] at hr ⊢
      exact mul_ne_zero (mul_ne_zero (Rat.cast_ne_zero.2 hr) (Complex.ofReal_ne_zero.2 L.Ωp_pos.ne')) one_ne_zero
    · simp only [h, ↓reduceIte] at hr ⊢
      exact mul_ne_zero (mul_ne_zero (Rat.cast_ne_zero.2 hr) (Complex.ofReal_ne_zero.2 L.Ωm_pos.ne'))
        Complex.I_ne_zero
  have hper := P.hper
  rw [show (P.Zl.toZetaDataWith P.zl).f₀ = 0 from h0, map_zero, map_zero] at hper
  have e := congrArg (fun y => ((P.Zl.toZetaDataWith P.zl).Ωper (decide (0 < fam.h x)))⁻¹ • y) hper
  simp only [smul_zero, smul_smul, inv_mul_cancel₀ hΩ, one_smul] at e
  obtain ⟨φ, hφ⟩ : ∃ φ : Module.Dual ℚ (P.Zl.toZetaDataWith P.zl).VB,
      φ ((P.Zl.toZetaDataWith P.zl).eB (decide (0 < fam.h x))) ≠ 0 := by
    by_contra hcon
    push Not at hcon
    exact P.heB ((Module.forall_dual_apply_eq_zero_iff ℚ _).1 hcon)
  have e2 := congrArg (fun y => TensorProduct.rid ℚ ℂ (LinearMap.lTensor ℂ φ y)) e
  simp only [map_zero, LinearMap.lTensor_tmul, TensorProduct.rid_tmul, Rat.smul_one_eq_cast] at e2
  exact hφ (Rat.cast_eq_zero.1 e2.symm)

set_option maxRecDepth 672 in
/-- **The two spellings of Kato's class meet**: lane (b)'s bridge form of `katoExpStarF_chi`'s hypothesis, at the
level-`0` limit `z = 1 ⊗ ctrlXNC P`, is the hypothesis of `ctrl_hprojNC` (`katoNativeBridge_dom`, C2's
`katoH1locNatLCont_one_tmul`; the codomain map and the representation agree definitionally). -/
theorem ctrl_hx_of_bridgeNC (P : EllKatoCoreNC K fam x invv invR h1 hloc C eM) (hTS : TateSenH1)
    (hLCE : V2DeRhamLeaf (Ecurve ℓ)) (hKm : KatoFormulaInput (logChi 2 ⊥) (katoRVV (ctrlRhoNNC P)))
    (z : katoH1locNatL P.Zl₀.L (Nat.toPNat' (4 * ((ctrlDNC P : ℕ+) : ℕ))))
    (hz : z = (1 : ℚ_[2]) ⊗ₜ[ℤ_[2]] ctrlXNC P)
    (h0 : ∑ a : (ZMod (4 * ((ctrlDNC P : ℕ+) : ℕ)))ˣ,
        (((ctrlPsiNNC P (katoUnitsCast (4 * ((ctrlDNC P : ℕ+) : ℕ)) a) : ℤˣ) : ℤ) : ℚ_[2]) •
          katoCycAct K.PdDR.Sf (4 * ((ctrlDNC P : ℕ+) : ℕ)) a
            ((katoNativeBridge K.PdDR P.Zl₀ hTS hLCE).cod (4 * ((ctrlDNC P : ℕ+) : ℕ))
              (expStar ((katoNativeBridge K.PdDR P.Zl₀ hTS hLCE).Vm (4 * ((ctrlDNC P : ℕ+) : ℕ)))
                ((katoNativeBridge K.PdDR P.Zl₀ hTS hLCE).hK (4 * ((ctrlDNC P : ℕ+) : ℕ)))
                ((katoNativeBridge K.PdDR P.Zl₀ hTS hLCE).dom (4 * ((ctrlDNC P : ℕ+) : ℕ)) z))) =
      P.κ • ((1 : ℚ_[2]) ⊗ₜ[ℚ] (K.PdDR.f₀ ⊗ₜ[ℚ] (P.s : CyclotomicField (4 * ((ctrlDNC P : ℕ+) : ℕ)) ℚ)))) :
    ∑ a : (ZMod (4 * ((ctrlDNC P : ℕ+) : ℕ)))ˣ,
        (((ctrlPsiNNC P (katoUnitsCast (4 * ((ctrlDNC P : ℕ+) : ℕ)) a) : ℤˣ) : ℤ) : ℚ_[2]) •
          katoCycAct K.PdDR.Sf (4 * ((ctrlDNC P : ℕ+) : ℕ)) a
            (katoCod K.PdDR P.Zl (4 * ((ctrlDNC P : ℕ+) : ℕ))
              (katoArtinBasisDatum (4 * ((ctrlDNC P : ℕ+) : ℕ)))
              (expStar (katoRVV (ctrlRhoNNC P)) hKm (katoRRat (ctrlRhoNNC P)
                (katoRPhi (ctrlRhoNNC P) (ctrlHcNNC P) (fun _ _ => rfl) (ctrlXNC P))))) =
      P.κ • ((1 : ℚ_[2]) ⊗ₜ[ℚ] (K.PdDR.f₀ ⊗ₜ[ℚ]
        (P.s : CyclotomicField (4 * ((ctrlDNC P : ℕ+) : ℕ)) ℚ))) := by
  subst hz
  have hw : (katoNativeBridge K.PdDR P.Zl₀ hTS hLCE).dom (4 * ((ctrlDNC P : ℕ+) : ℕ))
      ((1 : ℚ_[2]) ⊗ₜ[ℤ_[2]] ctrlXNC P) =
      katoRRat (ctrlRhoNNC P) (katoRPhi (ctrlRhoNNC P) (ctrlHcNNC P) (fun _ _ => rfl) (ctrlXNC P)) :=
    katoH1locNatLCont_one_tmul P.Z.L (ctrlDNNC P) (ctrlXNC P)
  have hpt : katoCod K.PdDR P.Zl (4 * ((ctrlDNC P : ℕ+) : ℕ)) (katoArtinBasisDatum (4 * ((ctrlDNC P : ℕ+) : ℕ)))
        (expStar (katoRVV (ctrlRhoNNC P)) hKm (katoRRat (ctrlRhoNNC P)
          (katoRPhi (ctrlRhoNNC P) (ctrlHcNNC P) (fun _ _ => rfl) (ctrlXNC P)))) =
      (katoNativeBridge K.PdDR P.Zl₀ hTS hLCE).cod (4 * ((ctrlDNC P : ℕ+) : ℕ))
        (expStar ((katoNativeBridge K.PdDR P.Zl₀ hTS hLCE).Vm (4 * ((ctrlDNC P : ℕ+) : ℕ)))
          ((katoNativeBridge K.PdDR P.Zl₀ hTS hLCE).hK (4 * ((ctrlDNC P : ℕ+) : ℕ)))
          ((katoNativeBridge K.PdDR P.Zl₀ hTS hLCE).dom (4 * ((ctrlDNC P : ℕ+) : ℕ))
            ((1 : ℚ_[2]) ⊗ₜ[ℤ_[2]] ctrlXNC P))) :=
    (congrArg (fun w => katoCod K.PdDR P.Zl (4 * ((ctrlDNC P : ℕ+) : ℕ))
      (katoArtinBasisDatum (4 * ((ctrlDNC P : ℕ+) : ℕ))) (expStar (katoRVV (ctrlRhoNNC P)) hKm w)) hw.symm).trans rfl
  exact (Finset.sum_congr rfl fun a _ => congrArg (fun y =>
    (((ctrlPsiNNC P (katoUnitsCast (4 * ((ctrlDNC P : ℕ+) : ℕ)) a) : ℤˣ) : ℤ) : ℚ_[2]) •
      katoCycAct K.PdDR.Sf (4 * ((ctrlDNC P : ℕ+) : ℕ)) a y) hpt).trans h0

/-- **`katoExpStarF_chi`'s hypothesis at Kato's class** (from `P.hT` and the leaves): lane (b)'s
`katoCod_hx_of_twistLink_int` with `c a = ψ_N(a)` (`cycQuadChar = ψ_N` by `ctrl_cycSigma_sNC`, `P.s ≠ 0`). -/
theorem ctrl_hxNC (P : EllKatoCoreNC K fam x invv invR h1 hloc C eM) (hTS : TateSenH1)
    (hLCE : V2DeRhamLeaf (Ecurve ℓ)) (hKm : KatoFormulaInput (logChi 2 ⊥) (katoRVV (ctrlRhoNNC P))) :
    ∑ a : (ZMod (4 * ((ctrlDNC P : ℕ+) : ℕ)))ˣ,
        (((ctrlPsiNNC P (katoUnitsCast (4 * ((ctrlDNC P : ℕ+) : ℕ)) a) : ℤˣ) : ℤ) : ℚ_[2]) •
          katoCycAct K.PdDR.Sf (4 * ((ctrlDNC P : ℕ+) : ℕ)) a
            (katoCod K.PdDR P.Zl (4 * ((ctrlDNC P : ℕ+) : ℕ))
              (katoArtinBasisDatum (4 * ((ctrlDNC P : ℕ+) : ℕ)))
              (expStar (katoRVV (ctrlRhoNNC P)) hKm (katoRRat (ctrlRhoNNC P)
                (katoRPhi (ctrlRhoNNC P) (ctrlHcNNC P) (fun _ _ => rfl) (ctrlXNC P))))) =
      P.κ • ((1 : ℚ_[2]) ⊗ₜ[ℚ] (K.PdDR.f₀ ⊗ₜ[ℚ]
        (P.s : CyclotomicField (4 * ((ctrlDNC P : ℕ+) : ℕ)) ℚ))) :=
  ctrl_hx_of_bridgeNC P hTS hLCE hKm _ rfl
    (katoCod_hx_of_twistLink_int K.PdDR P.Zl₀ hTS hLCE P.zl _ _ _ _ _ P.hT
      (fun a => ((ctrlPsiNNC P (katoUnitsCast (4 * ((ctrlDNC P : ℕ+) : ℕ)) a) : ℤˣ) : ℤ)) (fun a => by
        have e := (cycSigma_eq_cycQuadChar_smul P.hs P.hs2 a).symm.trans (ctrl_cycSigma_sNC P a)
        rw [← Int.cast_smul_eq_zsmul ℚ] at e
        exact smul_left_injective ℚ P.hs e))

/-- **`hi` at a constituent, from headline-level inputs only** (`NativeTwistLinkLatNC`): the leaves (Tate–Sen, L-C for
`E′` and `E^h`, L-C and L-D for `E¹`, the family `hK`, `hP352`) and the pin conjunct with the canonical coordinate
`ellCoord1NC K`. PK-F ed10b's `ctrl_nativeTwistLinkLatNC` with `Y₀ = ctrlY0NC K`, `bU = ctrlBUNC P`, `hproj = ctrl_hprojNC`
(its hypothesis `ctrl_hxNC`), and the twisted action on `T₂E′` with its module topology and continuity. -/
theorem ell_nativeTwistLinkLatNC [(ellE ℓ 1).IsElliptic]
    (P : EllKatoCoreNC K fam x invv invR h1 hloc C eM) (hMk : k16S K.Mk = famS N fam x)
    (hfin : ∀ (h : ℤ), Odd h → ∀ n, Finite (Ext.{0} (trivialZDisc (Gp 2))
      (torsMod (ellE ℓ h) (MonoidHom.id (Gp 2)) isOpenStab2 n) 1))
    (hKfam : ∀ h : ℤ, Odd h → KatoFormulaInput (logChi 2 ⊥) (V2E (ellE ℓ h)))
    (hTS : TateSenH1) (hLCE : V2DeRhamLeaf (Ecurve ℓ)) (hLCh : V2DeRhamLeaf (ellE ℓ (fam.h x)))
    (hC1 : V2DeRhamLeaf (ellE ℓ 1)) (hD1 : V2HodgeTateLeaf (ellE ℓ 1))
    (hP352 : ∀ (h : ℤ) (hh : Odd h) (y : (sysΩ2 (ellE ℓ h) (hfin h hh)).L),
      y ∈ @KΩ2 (ellE ℓ h) (ellE_isElliptic_of_odd hℓ hh) (hfin h hh) ↔
        @ratV2 (ellE ℓ h) (ellE_isElliptic_of_odd hℓ hh)
          (katoBetaHFam (fun _ hh => ellE_isElliptic_of_odd hℓ hh) hfin h hh y) ∈ H1g (V2E (ellE ℓ h)))
    (hK2 : K.loc2 = loc2V2Fam (fun _ hh => ellE_isElliptic_of_odd hℓ hh) hfin
      (katoBetaHFam (fun _ hh => ellE_isElliptic_of_odd hℓ hh) hfin) hKfam
      (coordFamN (ellCoord1NC K hC1 hD1)) (ker_coordFamN _ (ker_ellCoord1NC K hC1 hD1)) hP352) :
    NativeTwistLinkLatNC P hMk := by
  let _ : DistribMulAction (katoLCOmega2 ≃ₐ[ℚ_[2]] katoLCOmega2) (ellTate (Ecurve ℓ) katoGTOmega) :=
    DistribMulAction.compHom _ ((katoRTTwistRep (Ecurve ℓ) (ctrlχNC P)).comp katoLCIota)
  have hact' : ∀ (σ : katoLCOmega2 ≃ₐ[ℚ_[2]] katoLCOmega2) (y : ellTate (Ecurve ℓ) katoGTOmega),
      σ • y = katoRTTwistRep (Ecurve ℓ) (ctrlχNC P) (katoLCIota σ) y := fun _ _ => rfl
  have := isModuleTopology_ellTateGT (Ecurve ℓ)
  have := katoLT_continuousSMul (katoRTTwistRep (Ecurve ℓ) (ctrlχNC P))
    (rhoPrime_cont (ℓ := ℓ) (ctrlCharEmb_sq P.hs2) (ctrlCharEmb_ne_zero P.hs)) hact'
  have hf := ctrl_f₀_ne_zeroNC P
  have hKm : KatoFormulaInput (logChi 2 ⊥) (katoRVV (ctrlRhoNNC P)) :=
    katoH1locNatV_katoFormulaInput hTS P.Z.L (4 * ((ctrlDNC P : ℕ+) : ℕ)) (katoVf1_isDeRham_of_leaf P.Z.L hLCE)
  have hK2' : K.loc2 = loc2V2Fam (fun _ hh => ellE_isElliptic_of_odd hℓ hh) hfin
      (katoBetaHFam (fun _ hh => ellE_isElliptic_of_odd hℓ hh) hfin) hKfam
      (coordFamN (ctrlCoord1 (ctrlY0NC K) (ctrlY0_ne_zeroNC K hf) hC1 hD1))
      (ker_coordFamN _ (ker_ctrlCoord1 (ctrlY0NC K) (ctrlY0_ne_zeroNC K hf) hC1 hD1)) hP352 :=
    hK2.trans (by congr 2; exact ellCoord1_eqNC K hC1 hD1 hf)
  exact ctrl_nativeTwistLinkLatNC P hMk hfin hKfam hTS hLCh hC1 hD1 (ctrlY0NC K) (ctrlY0_ne_zeroNC K hf) hP352 hK2'
    hact' (ctrlBUNC P) (coe_ctrlBUNC P) hKm (ctrl_hprojNC P hKm (ctrl_hxNC P hTS hLCE hKm))

end Control

end ZInQ.Manuscript.RC.Even.ExpStar
