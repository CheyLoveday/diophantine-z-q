import ZInQKernel.Contrib.OneProof.RC.Even.ExpStarS4Line
import ZInQKernel.Contrib.OneProof.Ms7Mx.G6.C.RC_Even_ExpStarS4Ctrl

/-! Edition C copy of `ZInQKernel.Contrib.OneProof.RC.Even.ExpStarS4Line` (generated): its declarations over the central
normalization, over the restated one (suffix `NC`), with the edition's patch records. -/

attribute [local instance] ZInQ.Manuscript.RC.Even.ExpStar.EllControlDataNC.instY
attribute [local instance] ZInQ.Manuscript.RC.Even.ExpStar.EllControlDataNC.modY

noncomputable section

namespace ZInQ.Manuscript.RC.Even.ExpStar

open CategoryTheory Limits Abelian ZInQ.Contrib.EtaleFieldGalois ZInQ.Contrib.HochschildSerre
  ZInQ.Contrib.GaloisPT ZInQ.Contrib.CloudB3RC53 ZInQ.Manuscript.RC.KatoSupport
  ZInQ.Contrib.K16KatoModular ZInQ.Manuscript.RC.Even.AppE ZInQ.Contrib.K16CoeffSheaf
  ZInQ.Contrib.PAdicHodge
open ZInQ.Contrib.G9.PkgI4 (BdR)
open scoped TensorProduct
attribute [local instance] KatoNewformRep.acg KatoNewformRep.modQ KatoNewformRep.modZ
  KatoNewformRep.tower KatoNewformRep.fin
attribute [local instance] katoRVTop katoRV_isModuleTopology katoRV_isTopologicalAddGroup
attribute [local instance] katoShapT_free katoShapT_finite katoShapTTop katoShapT_isModuleTopology
  katoShapAction katoShapT_continuousSMul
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
/-- **The uniform vector `Y₀ ∈ Fil⁰ D_dR(V(E))`** (untwisted): `katoY0Fil` at `K.PdDR` and its
`f₀`. It depends on the uniform datum `K` only. -/
def ctrlY0NC (K : EllKatoUniformNC ℓ N hℓ hNp L cE) : Fil (katoRVV (katoRTTwistRep (Ecurve ℓ) 1)) 0 :=
  katoY0Fil K.PdDR K.PdDR.f₀

/-- `Y₀ ≠ 0` when `f₀ ≠ 0`. -/
theorem ctrlY0_ne_zeroNC (K : EllKatoUniformNC ℓ N hℓ hNp L cE) (hf₀ : K.PdDR.f₀ ≠ 0) :
    ctrlY0NC K ≠ 0 := by
  intro h
  apply katoY0_ne_zero K.PdDR hf₀
  rw [← coe_katoY0Fil]
  change ((ctrlY0NC K : DdR (katoRVV (katoRTTwistRep (Ecurve ℓ) 1))) :
    BdR 2 ⊗[ℚ_[2]] ↑(katoRVV (katoRTTwistRep (Ecurve ℓ) 1))) = 0
  rw [h]
  rfl

/-- **The eigen-condition of `P.s`**: `σ_a s = ψ_N(a) · s` for every `a ∈ (ℤ/4d)ˣ`
(from `ctrlχNC = ψ_N ∘ κ`, `ctrlCharChi_smul` and `ctrlCharEmb_galois`). -/
theorem ctrl_hsNC (P : EllKatoCoreNC K fam x invv invR h1 hloc C eM) :
    ∀ a, katoArtinSig (4 * ((ctrlDNC P : ℕ+) : ℕ)) a P.s = ((ctrlPsiNNC P a : ℤˣ) : ℤ) • P.s := by
  intro a
  obtain ⟨σ, hσ⟩ := ctrlChar_katoCycD_surj (4 * ((ctrlDNC P : ℕ+) : ℕ))
    ((katoUnitsCast (4 * ((ctrlDNC P : ℕ+) : ℕ))).symm a)
  have ha : a = katoUnitsCast _ (katoCycD (4 * ((ctrlDNC P : ℕ+) : ℕ)) σ) := by
    rw [hσ, MulEquiv.apply_symm_apply]
  have hψ : ctrlPsiNNC P a = ctrlχNC P σ := by
    rw [ha, ctrl_unitsCast_cycD]
    exact (ctrlχ_eq_psiNNC P σ).symm
  rw [hψ, ha, katoArtinSig_unitsCast]
  refine (ctrlCharEmb (4 * ((ctrlDNC P : ℕ+) : ℕ))).injective ?_
  refine (ctrlCharEmb_galois (4 * ((ctrlDNC P : ℕ+) : ℕ)) σ P.s).symm.trans ?_
  refine (ctrlCharChi_smul (4 * ((ctrlDNC P : ℕ+) : ℕ)) P.s P.hs ((fam.h x : ℤ) : ℚ) P.hs2 σ).trans ?_
  exact (map_zsmul (ctrlCharEmb (4 * ((ctrlDNC P : ℕ+) : ℕ))) _ P.s).symm

/-- `ctrl_hsNC` at `a = katoUnitsCast _ g` for `g ∈ (ℤ/4d)ˣ`. -/
theorem ctrl_hs_unitsNC (P : EllKatoCoreNC K fam x invv invR h1 hloc C eM)
    (g : (ZMod (4 * ((ctrlDNC P : ℕ+) : ℕ)))ˣ) :
    katoArtinSig (4 * ((ctrlDNC P : ℕ+) : ℕ)) (katoUnitsCast _ g) P.s =
      ((ctrlPsiNNC P (katoUnitsCast _ g) : ℤˣ) : ℤ) • P.s :=
  ctrl_hsNC P (katoUnitsCast _ g)

/-- **`σ_g s = ψ_N(g) · s`** for `g ∈ (ℤ/4d)ˣ`, with `σ_g = cycSigma (4d) g`. -/
theorem ctrl_cycSigma_sNC (P : EllKatoCoreNC K fam x invv invR h1 hloc C eM)
    (g : (ZMod (4 * ((ctrlDNC P : ℕ+) : ℕ)))ˣ) :
    cycSigma (4 * ((ctrlDNC P : ℕ+) : ℕ)) g P.s =
      ((ctrlPsiNNC P (katoUnitsCast _ g) : ℤˣ) : ℤ) • P.s :=
  (congrArg (fun τ => τ P.s) (katoArtinSig_unitsCast (4 * ((ctrlDNC P : ℕ+) : ℕ)) g)).symm.trans
    (ctrl_hs_unitsNC P g)

/-- **The constituent's line `b_U ∈ Fil⁰ D_dR(U)`**, `U = ℚ₂ ⊗ T₂E′(χ)`: `katoS4Line` at level
`4d`, character `ψ_N`, `s = P.s` (eigen-condition `ctrl_hsNC`), lattice `P.Z.L`. -/
def ctrlBUNC (P : EllKatoCoreNC K fam x invv invR h1 hloc C eM) :
    Fil (katoRVV (katoRTTwistRep (Ecurve ℓ) (ctrlχNC P))) 0 :=
  katoS4Line K.PdDR P.Z.L (4 * ((ctrlDNC P : ℕ+) : ℕ)) (ctrlPsiNNC P) (ctrlχNC P) (ctrlχ_eq_psiNNC P) P.s
    (ctrl_hsNC P) K.PdDR.f₀

/-- **`b_U = rB(√h) · Y₀`**, with `√h = katoQbarEquiv (ctrlCharEmb P.D P.s)`. -/
theorem coe_ctrlBUNC (P : EllKatoCoreNC K fam x invv invR h1 hloc C eM) :
    ((ctrlBUNC P : DdR (katoRVV (katoRTTwistRep (Ecurve ℓ) (ctrlχNC P)))) :
      BdR 2 ⊗[ℚ_[2]] katoRVV (katoRTTwistRep (Ecurve ℓ) (ctrlχNC P))) =
      rB 2 ((katoQbarEquiv (ctrlCharEmb P.D P.s) : algebraicClosure ℚ (PadicAlgCl 2)) :
        PadicAlgCl 2) •
        ((ctrlY0NC K : DdR (katoRVV (katoRTTwistRep (Ecurve ℓ) 1))) :
          BdR 2 ⊗[ℚ_[2]] katoRVV (katoRTTwistRep (Ecurve ℓ) 1)) :=
  coe_katoS4Line_rB K.PdDR P.Z.L (4 * ((ctrlDNC P : ℕ+) : ℕ)) (ctrlPsiNNC P) (ctrlχNC P)
    (ctrlχ_eq_psiNNC P) P.s (ctrl_hsNC P) K.PdDR.f₀

/-- **`hproj` at the constituent**: for Kato's rational class `w = katoRRat (katoRPhi (ctrlXNC P))`
and any `hKm`, if `x = expStar (katoRVV (ctrlRhoNNC P)) hKm w` satisfies `katoExpStarF_chi`'s
hypothesis `Σ_a ψ_N(a) σ_a(cod x) = κ · (1 ⊗ f₀ ⊗ s)` at level `4d`, then
`D_dR(V(Φ))(x) = (2^{c_L} · κ) · b_U`. -/
theorem ctrl_hprojNC (P : EllKatoCoreNC K fam x invv invR h1 hloc C eM)
    (hKm : KatoFormulaInput (logChi 2 ⊥) (katoRVV (ctrlRhoNNC P)))
    (hx : ∑ a : (ZMod (4 * ((ctrlDNC P : ℕ+) : ℕ)))ˣ,
        (((ctrlPsiNNC P (katoUnitsCast (4 * ((ctrlDNC P : ℕ+) : ℕ)) a) : ℤˣ) : ℤ) : ℚ_[2]) •
          katoCycAct K.PdDR.Sf (4 * ((ctrlDNC P : ℕ+) : ℕ)) a
            (katoCod K.PdDR P.Zl (4 * ((ctrlDNC P : ℕ+) : ℕ))
              (katoArtinBasisDatum (4 * ((ctrlDNC P : ℕ+) : ℕ)))
              (expStar (katoRVV (ctrlRhoNNC P)) hKm (katoRRat (ctrlRhoNNC P)
                (katoRPhi (ctrlRhoNNC P) (ctrlHcNNC P) (fun _ _ => rfl) (ctrlXNC P))))) =
      P.κ • ((1 : ℚ_[2]) ⊗ₜ[ℚ] (K.PdDR.f₀ ⊗ₜ[ℚ]
        (P.s : CyclotomicField (4 * ((ctrlDNC P : ℕ+) : ℕ)) ℚ)))) :
    DdR.mapFil0 (katoRVMap (ctrlRhoNNC P) (katoRTTwistRep (Ecurve ℓ) (ctrlχNC P)) (ctrlPhiNC P))
        (katoRVMap_equivariant _ _ (ctrlPhi_equivariantNC P))
        (expStar (katoRVV (ctrlRhoNNC P)) hKm (katoRRat (ctrlRhoNNC P)
          (katoRPhi (ctrlRhoNNC P) (ctrlHcNNC P) (fun _ _ => rfl) (ctrlXNC P)))) =
      ((2 : ℚ_[2]) ^ katoLatIdx P.Z.L * P.κ) • ctrlBUNC P :=
  katoS4_hproj K.PdDR (4 * ((ctrlDNC P : ℕ+) : ℕ)) (ctrlPsiNNC P) (ctrlχNC P) (ctrlχ_eq_psiNNC P) P.s
    (ctrl_hsNC P) K.PdDR.f₀ P.Zl P.κ _ hx

end Control

end ZInQ.Manuscript.RC.Even.ExpStar
