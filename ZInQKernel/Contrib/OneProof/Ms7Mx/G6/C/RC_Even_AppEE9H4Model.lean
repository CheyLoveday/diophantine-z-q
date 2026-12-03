import ZInQKernel.Contrib.OneProof.RC.Even.AppEE9H4Model
import ZInQKernel.Contrib.OneProof.Ms7Mx.G6.C.RC_Even_AppEE9SigmaZero
import ZInQKernel.Contrib.OneProof.Ms7Mx.G6.C.RC_Even_AppEAssembledEllV2

/-! Edition C copy of `ZInQKernel.Contrib.OneProof.RC.Even.AppEE9H4Model` (generated): its declarations over the central
normalization, over the restated one (suffix `NC`), with the edition's patch records. -/

attribute [local instance] ZInQ.Manuscript.RC.Even.ExpStar.EllControlDataNC.instY
attribute [local instance] ZInQ.Manuscript.RC.Even.ExpStar.EllControlDataNC.modY

noncomputable section

namespace ZInQ.Manuscript.RC.Even.ExpStar

open CategoryTheory Limits Abelian ZInQ.Contrib.EtaleFieldGalois ZInQ.Contrib.HochschildSerre
  ZInQ.Contrib.GaloisPT ZInQ.Contrib.CloudB3RC53 ZInQ.Manuscript.RC.KatoSupport
  ZInQ.Contrib.K16KatoModular ZInQ.Manuscript.RC.Even.AppE ZInQ.Contrib.K16CoeffSheaf
  ZInQ.Contrib.EtaleGaloisComparison ZInQ.Contrib.MilneII29Printed ZInQ.Contrib.K16KatoTwist
  ZInQ.Contrib.KatoGaloisCoinduction ZInQ.Manuscript.RC.Even.Assembled ZInQ.Contrib.K16LocalCone
  ZInQ.Manuscript.RC.Even.AssembledV2
attribute [local instance] katoK16EllM_neZero katoK16Ell_isElliptic
attribute [local instance] PosTowerData.instAddCommGroup PosTowerData.instModule PosTowerData.instTopologicalSpace
  PosTowerData.instDiscreteTopology PosTowerData.instDistribMulAction PosTowerData.instSMulCommClass
  PosTowerData.instContinuousSMul PosTowerData.instFinite TwTensor.instAddCommGroup TwTensor.instModule
  TwTensor.instModuleRight TwTensor.instTopologicalSpace TwTensor.instDiscreteTopology
  TwTensor.instContinuousSMulRight TwTensor.instFinite TwTensor.instDistribMulAction TwTensor.instSMulCommClass
  fact_one_lt_two_pow towRTop discreteTopology_towR finite_cycLevel finite_towR isLocalRing_towR
  famS.instAddCommGroup famS.instAction e9FamDecEq
variable {ℓ N : ℕ} [NeZero ℓ] {hNp : EllPinnedN ℓ N} {L : CentralNormalizationNC (Ecurve ℓ)} {cE : ℕ}
  {K₀ : EllKatoUniformNC ℓ N (NeZero.ne ℓ) hNp L cE} {fam : BinaryFamily N} {x : Fin fam.b → ZMod 2}
  [(ellE ℓ (fam.h x)).IsElliptic]
  {invv : ∀ v : placesS (famS N fam x),
    Ext.{0} (trivialZDisc (GvS _ v)) ((pullbackDisc (φvS _ v)).obj (μS _)) 2 →+ Λ₂}
  {invR : Ext.{0} (trivialZDisc (HrealS (famS N fam x)))
    ((pullbackDisc (subgroupIncl (HrealS _))).obj (μS _)) 2 →+ Λ₂}
  {h1 : (gsDataS (famS N fam x) invv invR).FiniteCohGS}
  {hloc : (gsDataS (famS N fam x) invv invR).FiniteCohLocal}
  {C : CentralLengthGalois}
  {eM : C.M ≃ₗ[ℤ_[2]] ((gsTowerS (famS N fam x) (ellE ℓ (fam.h x)) invv invR).sysH 1 h1).L}
/-- **The constituent's characters are the family's standard `Ψ` at `x`** (PROVED: `famCentral_identNC` with lane (b)'s
`familyChar_famFac`): `(famPsiO · ε_x ∘ famPsiG) = ctrlψNC P ∘ red` and `famPsi2 = ctrlψ₂NC P`. -/
theorem e9Model_identNC (P : EllKatoCoreNC (ellKatoAtLevelNC ℓ K₀ (ellFamilyM ℓ fam)) fam x invv invR h1 hloc C eM)
    (hM : MilneEC2Prop81C (Ecurve ℓ) (k16S (ellFamilyM ℓ fam))) (Wm : WeierstrassCurve ℤ)
    (hW : Wm.map (Int.castRingHom ℚ) = Ecurve ℓ)
    (hgood : ∀ p : ℕ, p.Prime → p ∉ k16S (ellFamilyM ℓ fam) → padicValRat p (Ecurve ℓ).Δ = 0) :
    (∀ u, (famPsiO fam * (famEpsX fam x).comp (famPsiG fam _ (e9Ell_famψ ℓ fam hM Wm hW hgood))) u =
        ctrlψNC P (ZMod.unitsMap (famCentral_hdvdNC P (famRad fam) (famLevelPNat_eq_famRad fam x).symm) u)) ∧
      famPsi2 fam = ctrlψ₂NC P :=
  famCentral_identNC P (famRad fam) (famLevelPNat_eq_famRad fam x).symm
    (famCentral_hdvdNC P (famRad fam) (famLevelPNat_eq_famRad fam x).symm) _ _
    (familyChar_famFac fam _ (e9Ell_famψ ℓ fam hM Wm hW hgood) x)

set_option maxRecDepth 1000 in
set_option maxHeartbeats 600000 in
/-- **H4 at the model** (PROVED): cp33's `e9H4NC` at `K = ellKatoAtLevelNC ℓ K₀ (ellFamilyM ℓ fam)`, the tower
`ellTowerData`, lane (e)'s `e9EllFamLink`, the shared class `yE = e9EllYE … K₀.W P.Z` and cp35's σ₀ map at P's root;
the left side is the control step's central class `P.ctrlyF` (KC3). -/
theorem e9H4_modelNC (P : EllKatoCoreNC (ellKatoAtLevelNC ℓ K₀ (ellFamilyM ℓ fam)) fam x invv invR h1 hloc C eM)
    (hM : MilneEC2Prop81C (Ecurve ℓ) (k16S (ellFamilyM ℓ fam))) (Wm : WeierstrassCurve ℤ)
    (hW : Wm.map (Int.castRingHom ℚ) = Ecurve ℓ)
    (hgood : ∀ p : ℕ, p.Prime → p ∉ k16S (ellFamilyM ℓ fam) → padicValRat p (Ecurve ℓ).Δ = 0)
    (hM' : MilneEC2Prop81C (ellE ℓ (fam.h x)) (k16S (ellFamilyM ℓ fam))) (W' : WeierstrassCurve ℤ)
    (hW' : W'.map (Int.castRingHom ℚ) = ellE ℓ (fam.h x)) (h2 : 2 ∈ k16S (ellFamilyM ℓ fam))
    (hgood' : ∀ p : ℕ, p.Prime → p ∉ k16S (ellFamilyM ℓ fam) → padicValRat p (ellE ℓ (fam.h x)).Δ = 0)
    (invv' : ∀ v : placesS (k16S (ellFamilyM ℓ fam)),
      Ext.{0} (trivialZDisc (GvS (k16S (ellFamilyM ℓ fam)) v))
        ((pullbackDisc (φvS (k16S (ellFamilyM ℓ fam)) v)).obj (μS (k16S (ellFamilyM ℓ fam)))) 2 →+ Λ₂)
    (invR' : Ext.{0} (trivialZDisc (HrealS (k16S (ellFamilyM ℓ fam))))
      ((pullbackDisc (subgroupIncl (HrealS (k16S (ellFamilyM ℓ fam))))).obj (μS (k16S (ellFamilyM ℓ fam)))) 2 →+ Λ₂)
    (h1' : (gsDataS (k16S (ellFamilyM ℓ fam)) invv' invR').FiniteCohGS)
    (hB : ∀ N : DiscreteModCat (GS (k16S (ellFamilyM ℓ fam))),
      EtaleGaloisCqBij (ellFamilyM ℓ fam) (etaleGaloisExactE (ellFamilyM ℓ fam)) N 1) (k : ℕ) :
    (sixCqLim (ellFamilyM ℓ fam) (ellE ℓ (fam.h x)) invv' invR' h1'
        (globalCmpAt ℓ (fam.h x) (ellFamilyM ℓ fam) hM' W' hW' h2 hgood' (ctrlCharEmb P.D P.s)
          (ctrlCharEmb_sq P.hs2) (ctrlCharEmb_ne_zero P.hs) (katoK16HqU_equiv_sheafH (ellFamilyM ℓ fam) 1)
          (fun f x => katoK16HqU_equiv_sheafH_natural (ellFamilyM ℓ fam) 1 f x)
          (etaleGaloisExactE (ellFamilyM ℓ fam)) (fun _ => hB _) invv' invR' h1' P.ctrlyF)).1 (k + 1) =
      ((e9ExtCont (towMDisc (ellTowerData ℓ fam (NeZero.ne ℓ) hM Wm hW hgood) k)).symm
        (e9KC4aZ (e9Ell_hχ₀ ℓ fam hM Wm hW hgood) (e9Ell_hψ ℓ fam hM Wm hW hgood)
          (e9EllFamLink ℓ fam (NeZero.ne ℓ) hM Wm hW hgood) hB (e9EllYE ℓ fam hM Wm hW hgood K₀.W P.Z) k)).comp
        (Ext.mk₀ (e9SigmaCoeffCq ℓ fam (NeZero.ne ℓ) hM Wm hW hgood x (ctrlCharEmb P.D P.s) (ctrlCharEmb_sq P.hs2)
          (ctrlCharEmb_ne_zero P.hs) k)) (add_zero 1) := by
  obtain ⟨h3, hψ₂⟩ := e9Model_identNC P hM Wm hW hgood
  have hdvd := famCentral_hdvdNC P (famRad fam) (famLevelPNat_eq_famRad fam x).symm
  have hχ : IsOpen ((e9EllChiO fam * katoDyChar (ctrlψ₂NC P)).ker : Set Gal(katoGTOmega/ℚ)) := by
    rw [← hψ₂]
    exact e9Ell_hχ fam
  have hodd := famCentral_hoddNC P (famRad fam) (famPsiO fam) (famPsiG fam _ (e9Ell_famψ ℓ fam hM Wm hW hgood))
    (e9EllChiO fam) _ (fun _ => rfl) (famPsiG_spec fam _ (e9Ell_famψ ℓ fam hM Wm hW hgood)) (famEpsX fam x) hdvd h3
  have hodd' : ∀ σ, (e9EllChiO fam * katoDyChar (ctrlψ₂NC P) * (famEpsX fam x).comp
      ((ellTowerData ℓ fam (NeZero.ne ℓ) hM Wm hW hgood).ψ.comp (resKS (k16S (ellFamilyM ℓ fam))))) σ =
        ctrlχNC P σ := by
    intro σ
    rw [ctrlyDNC.ctrl_hfac' P σ, ← hodd σ]
    simp only [MonoidHom.mul_apply, MonoidHom.comp_apply]
    exact mul_right_comm _ _ _
  have hE : (ellTowerData ℓ fam (NeZero.ne ℓ) hM Wm hW hgood).χ₀.comp (resKS (k16S (ellFamilyM ℓ fam))) =
      e9EllChiO fam * katoDyChar (ctrlψ₂NC P) :=
    (e9Ell_hχeq ℓ fam hM Wm hW hgood).symm.trans (congrArg (fun φ => e9EllChiO fam * katoDyChar φ) hψ₂)
  have hcls : katoFamClassDy P.Z (famRad fam) (famPsiO fam) (famPsiG fam _ (e9Ell_famψ ℓ fam hM Wm hW hgood))
      (e9EllChiO fam) (e9Ell_hχoFam fam) _ (e9Ell_hψ ℓ fam hM Wm hW hgood) (fun _ => rfl)
      (famPsiG_spec fam _ (e9Ell_famψ ℓ fam hM Wm hW hgood)) (ctrlψ₂NC P) hχ =
        katoNATHCast hE (e9EllYE ℓ fam hM Wm hW hgood K₀.W P.Z) := by
    rw [katoFamClassDy_psi2 P.Z (famRad fam) (famPsiO fam) (famPsiG fam _ (e9Ell_famψ ℓ fam hM Wm hW hgood))
      (e9EllChiO fam) (e9Ell_hχoFam fam) _ (e9Ell_hψ ℓ fam hM Wm hW hgood) (fun _ => rfl)
      (famPsiG_spec fam _ (e9Ell_famψ ℓ fam hM Wm hW hgood)) hψ₂ (e9Ell_hχ fam) hχ]
    unfold e9EllYE
    rw [katoNATHCast_trans]
    rfl
  have H := e9H4NC P P.Z (famRad fam) (famPsiO fam) (famPsiG fam _ (e9Ell_famψ ℓ fam hM Wm hW hgood)) (e9EllChiO fam)
    (e9Ell_hχoFam fam) _ (e9Ell_hψ ℓ fam hM Wm hW hgood) (fun _ => rfl)
    (famPsiG_spec fam _ (e9Ell_famψ ℓ fam hM Wm hW hgood)) (famEpsX fam x) hodd hχ hodd' hM' W' hW' h2 hgood'
    invv' invR' h1' hB
    (e9FamLinkOfChar (e9EllFamLink ℓ fam (NeZero.ne ℓ) hM Wm hW hgood)
      fun σ => (congrArg (fun f : Gal(katoGTOmega/ℚ) →* ℤˣ => f σ) hE).symm) k
    (e9SigmaCoeffCq ℓ fam (NeZero.ne ℓ) hM Wm hW hgood x (ctrlCharEmb P.D P.s) (ctrlCharEmb_sq P.hs2)
      (ctrlCharEmb_ne_zero P.hs) k)
    (e9SigmaCoeffCq_hgen ℓ fam (NeZero.ne ℓ) hM Wm hW hgood x (ctrlCharEmb P.D P.s) (ctrlCharEmb_sq P.hs2)
      (ctrlCharEmb_ne_zero P.hs) hM' W' hW' h2 hgood' (ctrlχNC P) (ctrlχ_isOpenNC P) k)
  have hY := famCentralY_eq_ctrlyFNC P P.Z rfl (famRad fam) (famLevelPNat_eq_famRad fam x).symm (famPsiO fam)
    (famPsiG fam _ (e9Ell_famψ ℓ fam hM Wm hW hgood)) (e9EllChiO fam) (e9Ell_hχoFam fam) _
    (e9Ell_hψ ℓ fam hM Wm hW hgood) (fun _ => rfl) (famPsiG_spec fam _ (e9Ell_famψ ℓ fam hM Wm hW hgood))
    (famEpsX fam x) hdvd h3
  refine (congrArg (fun y => (sixCqLim (ellFamilyM ℓ fam) (ellE ℓ (fam.h x)) invv' invR' h1'
    (globalCmpAt ℓ (fam.h x) (ellFamilyM ℓ fam) hM' W' hW' h2 hgood' (ctrlCharEmb P.D P.s)
      (ctrlCharEmb_sq P.hs2) (ctrlCharEmb_ne_zero P.hs) (katoK16HqU_equiv_sheafH (ellFamilyM ℓ fam) 1)
      (fun f x => katoK16HqU_equiv_sheafH_natural (ellFamilyM ℓ fam) 1 f x)
      (etaleGaloisExactE (ellFamilyM ℓ fam)) (fun _ => hB _) invv' invR' h1' y)).1 (k + 1)) hY.symm).trans ?_
  refine H.trans (congrArg (fun z => ((e9ExtCont (towMDisc (ellTowerData ℓ fam (NeZero.ne ℓ) hM Wm hW hgood) k)).symm
    z).comp (Ext.mk₀ (e9SigmaCoeffCq ℓ fam (NeZero.ne ℓ) hM Wm hW hgood x (ctrlCharEmb P.D P.s) (ctrlCharEmb_sq P.hs2)
      (ctrlCharEmb_ne_zero P.hs) k)) (add_zero 1)) ?_)
  show e9KC4aZ hχ (e9Ell_hψ ℓ fam hM Wm hW hgood) (e9FamLinkOfChar (e9EllFamLink ℓ fam (NeZero.ne ℓ) hM Wm hW hgood)
      fun σ => (congrArg (fun f : Gal(katoGTOmega/ℚ) →* ℤˣ => f σ) hE).symm) hB _ k = _
  rw [hcls]
  exact e9KC4aZ_ofChar hE (e9Ell_hχ₀ ℓ fam hM Wm hW hgood) hχ (e9Ell_hψ ℓ fam hM Wm hW hgood)
    (e9EllFamLink ℓ fam (NeZero.ne ℓ) hM Wm hW hgood) hB (e9EllYE ℓ fam hM Wm hW hgood K₀.W P.Z) k

end ZInQ.Manuscript.RC.Even.ExpStar
