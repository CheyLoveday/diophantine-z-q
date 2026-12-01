import ZInQKernel.Contrib.OneProof.RC.Even.AppEE9SigmaZero
import ZInQKernel.Contrib.OneProof.RC.Even.AppEE9SigmaCoeff
import ZInQKernel.Contrib.OneProof.RC.Even.AppEE9HlocEll
import ZInQKernel.Contrib.OneProof.RC.Even.AppEAssembledEllV2

/-!
# ELLIOT E9: H4 at the model (`e9H4_model`)

Lane (d)'s H4 (`e9H4`, generic in the family link `F`, the family class and the Galois-side σ₀ map `g`) instantiated
at the `E_ℓ` model:

* the uniform Kato data at the family's level, `K := ellKatoAtLevel ℓ K₀ (ellFamilyM ℓ fam)` (so `K.Mk = ellFamilyM ℓ fam`
  by definition);
* the tower `ellTowerData`, lane (e)'s family link `e9EllFamLink`, the shared family class `yE = e9EllYE … K₀.W P.Z`
  (lane (d)'s `AppEE9HlocEll`, the class `hloc` uses);
* the σ₀ map `g = e9SigmaCoeffCq … (ctrlCharEmb P.D P.s) …` (lane (d)'s cp35) at P's Gauss-sum root;
* the left side at the control step's central class `P.ctrlyF`, through KC3's `famCentralY_eq_ctrlyF`.

**`e9H4_model`** (PROVED): `(sixCqLim … (globalCmpAt … P.ctrlyF)).1 (k+1) = ((e9ExtCont _).symm (vZ k)).comp (Ext.mk₀ g)`,
`vZ k = e9KC4aZ … (e9EllFamLink …) hB yE k` — lane (b)'s `bΛ` transport. Inside: the character identifications
(`famCentral_ident` with lane (b)'s `familyChar_famFac`: `famPsi2 = ctrlψ₂ P` and the odd part), `famCentral_hodd`,
the family link at `χo · χ_{ctrlψ₂ P}` with `e9EllFamLink`'s data (`e9FamLinkOfChar`), the casts to `yE`
(`e9KC4aZ_ofChar`, `katoFamClassDy_psi2`), and cp35's `e9SigmaCoeffCq_hgen`.
-/

noncomputable section

namespace ZInQ.Manuscript.RC.Even.AppE

open CategoryTheory ZInQ.Contrib.GaloisPT ZInQ.Manuscript.RC.KatoSupport ZInQ.Contrib.MilneII29Printed
  ZInQ.Contrib.EtaleGaloisComparison ZInQ.Contrib.K16CoeffSheaf

attribute [local instance] PosTowerData.instAddCommGroup PosTowerData.instModule PosTowerData.instTopologicalSpace
  PosTowerData.instDiscreteTopology PosTowerData.instDistribMulAction PosTowerData.instSMulCommClass
  PosTowerData.instContinuousSMul PosTowerData.instFinite TwTensor.instAddCommGroup TwTensor.instModule
  TwTensor.instModuleRight TwTensor.instTopologicalSpace TwTensor.instDiscreteTopology
  TwTensor.instContinuousSMulRight TwTensor.instFinite TwTensor.instDistribMulAction TwTensor.instSMulCommClass
  fact_one_lt_two_pow towRTop discreteTopology_towR finite_cycLevel finite_towR isLocalRing_towR

section Gen

variable {M nb : ℕ} [NeZero M] {D : PosTowerData (k16S M) nb} {E : WeierstrassCurve ℚ} [E.IsElliptic]

/-- **A family link at another base character, with the same data** (a definition): only the Prop field `hχ₀`
changes, so `φT`, `p` are definitionally those of `F`. -/
def e9FamLinkOfChar {χ₁ χ₂ : Gal(katoGTOmega/ℚ) →* ℤˣ}
    {ψ : Gal(katoGTOmega/ℚ) →* Multiplicative (Fin nb → ZMod 2)} (F : E9FamLink D E χ₁ ψ)
    (h : ∀ σ, χ₂ σ = χ₁ σ) : E9FamLink D E χ₂ ψ where
  φT := F.φT
  φT_surj := F.φT_surj
  φT_ker := F.φT_ker
  φT_equiv := F.φT_equiv
  φT_compat := F.φT_compat
  hχ₀ σ := (h σ).trans (F.hχ₀ σ)
  hψ := F.hψ
  hκ := F.hκ
  p := F.p
  p_cont := F.p_cont
  hp := F.hp

omit [E.IsElliptic] in
/-- Casts compose (PROVED). -/
theorem katoNATHCast_trans {χ₁ χ₂ χ₃ : Gal(katoGTOmega/ℚ) →* ℤˣ}
    {ψ : Gal(katoGTOmega/ℚ) →* Multiplicative (Fin nb → ZMod 2)}
    {hc₁ : KatoContinuous (famTate nb E) (famRep χ₁ ψ)} {hc₂ : KatoContinuous (famTate nb E) (famRep χ₂ ψ)}
    {hc₃ : KatoContinuous (famTate nb E) (famRep χ₃ ψ)} (h₁ : χ₁ = χ₂) (h₂ : χ₂ = χ₃)
    (z : katoNATH M (famTate nb E) (famRep χ₁ ψ) hc₁ 1) :
    katoNATHCast (hc₂ := hc₃) h₂ (katoNATHCast (hc₂ := hc₂) h₁ z) = katoNATHCast (hc₂ := hc₃) (h₁.trans h₂) z := by
  subst h₁ h₂
  rfl

/-- **The KC4a transport does not see the character change** (PROVED). -/
theorem e9KC4aZ_ofChar {χ₁ χ₂ : Gal(katoGTOmega/ℚ) →* ℤˣ} (h : χ₁ = χ₂)
    (hχ₁ : IsOpen (χ₁.ker : Set Gal(katoGTOmega/ℚ))) (hχ₂ : IsOpen (χ₂.ker : Set Gal(katoGTOmega/ℚ)))
    {ψ : Gal(katoGTOmega/ℚ) →* Multiplicative (Fin nb → ZMod 2)} (hψ : IsOpen (ψ.ker : Set Gal(katoGTOmega/ℚ)))
    (F : E9FamLink D E χ₁ ψ)
    (hB : ∀ N : DiscreteModCat (GS (k16S M)), EtaleGaloisCqBij M (etaleGaloisExactE M) N 1)
    (z : katoNATH M (famTate nb E) (famRep χ₁ ψ) (famRep_cont χ₁ hχ₁ ψ hψ) 1) (k : ℕ) :
    e9KC4aZ hχ₂ hψ (e9FamLinkOfChar F fun σ => (congrArg (fun f : Gal(katoGTOmega/ℚ) →* ℤˣ => f σ) h).symm) hB
        (katoNATHCast h z) k = e9KC4aZ hχ₁ hψ F hB z k := by
  subst h
  rfl

end Gen

end ZInQ.Manuscript.RC.Even.AppE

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

variable {ℓ N : ℕ} [NeZero ℓ] {hNp : EllPinnedN ℓ N} {L : CentralNormalization (Ecurve ℓ)} {cE : ℕ}
  {K₀ : EllKatoUniform ℓ N (NeZero.ne ℓ) hNp L cE} {fam : BinaryFamily N} {x : Fin fam.b → ZMod 2}
  [(ellE ℓ (fam.h x)).IsElliptic]
  {invv : ∀ v : placesS (famS N fam x),
    Ext.{0} (trivialZDisc (GvS _ v)) ((pullbackDisc (φvS _ v)).obj (μS _)) 2 →+ Λ₂}
  {invR : Ext.{0} (trivialZDisc (HrealS (famS N fam x)))
    ((pullbackDisc (subgroupIncl (HrealS _))).obj (μS _)) 2 →+ Λ₂}
  {h1 : (gsDataS (famS N fam x) invv invR).FiniteCohGS}
  {hloc : (gsDataS (famS N fam x) invv invR).FiniteCohLocal}
  {C : CentralLengthGalois}
  {eM : C.M ≃ₗ[ℤ_[2]] ((gsTowerS (famS N fam x) (ellE ℓ (fam.h x)) invv invR).sysH 1 h1).L}

/-- **The constituent's characters are the family's standard `Ψ` at `x`** (PROVED: `famCentral_ident` with lane (b)'s
`familyChar_famFac`): `(famPsiO · ε_x ∘ famPsiG) = ctrlψ P ∘ red` and `famPsi2 = ctrlψ₂ P`. -/
theorem e9Model_ident (P : EllKatoCore (ellKatoAtLevel ℓ K₀ (ellFamilyM ℓ fam)) fam x invv invR h1 hloc C eM)
    (hM : MilneEC2Prop81C (Ecurve ℓ) (k16S (ellFamilyM ℓ fam))) (Wm : WeierstrassCurve ℤ)
    (hW : Wm.map (Int.castRingHom ℚ) = Ecurve ℓ)
    (hgood : ∀ p : ℕ, p.Prime → p ∉ k16S (ellFamilyM ℓ fam) → padicValRat p (Ecurve ℓ).Δ = 0) :
    (∀ u, (famPsiO fam * (famEpsX fam x).comp (famPsiG fam _ (e9Ell_famψ ℓ fam hM Wm hW hgood))) u =
        ctrlψ P (ZMod.unitsMap (famCentral_hdvd P (famRad fam) (famLevelPNat_eq_famRad fam x).symm) u)) ∧
      famPsi2 fam = ctrlψ₂ P :=
  famCentral_ident P (famRad fam) (famLevelPNat_eq_famRad fam x).symm
    (famCentral_hdvd P (famRad fam) (famLevelPNat_eq_famRad fam x).symm) _ _
    (familyChar_famFac fam _ (e9Ell_famψ ℓ fam hM Wm hW hgood) x)

-- Matching `e9H4`'s statement (at `K.Mk` of `ellKatoAtLevel`) with the model's spelling (at `ellFamilyM ℓ fam`) is a
-- deep defeq check: measured, the default depth fails and 1000 passes; 400000 heartbeats fail and 600000 pass.
set_option maxRecDepth 1000 in
set_option maxHeartbeats 600000 in
/-- **H4 at the model** (PROVED): cp33's `e9H4` at `K = ellKatoAtLevel ℓ K₀ (ellFamilyM ℓ fam)`, the tower
`ellTowerData`, lane (e)'s `e9EllFamLink`, the shared class `yE = e9EllYE … K₀.W P.Z` and cp35's σ₀ map at P's root;
the left side is the control step's central class `P.ctrlyF` (KC3). -/
theorem e9H4_model (P : EllKatoCore (ellKatoAtLevel ℓ K₀ (ellFamilyM ℓ fam)) fam x invv invR h1 hloc C eM)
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
  obtain ⟨h3, hψ₂⟩ := e9Model_ident P hM Wm hW hgood
  have hdvd := famCentral_hdvd P (famRad fam) (famLevelPNat_eq_famRad fam x).symm
  have hχ : IsOpen ((e9EllChiO fam * katoDyChar (ctrlψ₂ P)).ker : Set Gal(katoGTOmega/ℚ)) := by
    rw [← hψ₂]
    exact e9Ell_hχ fam
  have hodd := famCentral_hodd P (famRad fam) (famPsiO fam) (famPsiG fam _ (e9Ell_famψ ℓ fam hM Wm hW hgood))
    (e9EllChiO fam) _ (fun _ => rfl) (famPsiG_spec fam _ (e9Ell_famψ ℓ fam hM Wm hW hgood)) (famEpsX fam x) hdvd h3
  have hodd' : ∀ σ, (e9EllChiO fam * katoDyChar (ctrlψ₂ P) * (famEpsX fam x).comp
      ((ellTowerData ℓ fam (NeZero.ne ℓ) hM Wm hW hgood).ψ.comp (resKS (k16S (ellFamilyM ℓ fam))))) σ =
        ctrlχ P σ := by
    intro σ
    rw [ctrlyD.ctrl_hfac' P σ, ← hodd σ]
    simp only [MonoidHom.mul_apply, MonoidHom.comp_apply]
    exact mul_right_comm _ _ _
  have hE : (ellTowerData ℓ fam (NeZero.ne ℓ) hM Wm hW hgood).χ₀.comp (resKS (k16S (ellFamilyM ℓ fam))) =
      e9EllChiO fam * katoDyChar (ctrlψ₂ P) :=
    (e9Ell_hχeq ℓ fam hM Wm hW hgood).symm.trans (congrArg (fun φ => e9EllChiO fam * katoDyChar φ) hψ₂)
  have hcls : katoFamClassDy P.Z (famRad fam) (famPsiO fam) (famPsiG fam _ (e9Ell_famψ ℓ fam hM Wm hW hgood))
      (e9EllChiO fam) (e9Ell_hχoFam fam) _ (e9Ell_hψ ℓ fam hM Wm hW hgood) (fun _ => rfl)
      (famPsiG_spec fam _ (e9Ell_famψ ℓ fam hM Wm hW hgood)) (ctrlψ₂ P) hχ =
        katoNATHCast hE (e9EllYE ℓ fam hM Wm hW hgood K₀.W P.Z) := by
    rw [katoFamClassDy_psi2 P.Z (famRad fam) (famPsiO fam) (famPsiG fam _ (e9Ell_famψ ℓ fam hM Wm hW hgood))
      (e9EllChiO fam) (e9Ell_hχoFam fam) _ (e9Ell_hψ ℓ fam hM Wm hW hgood) (fun _ => rfl)
      (famPsiG_spec fam _ (e9Ell_famψ ℓ fam hM Wm hW hgood)) hψ₂ (e9Ell_hχ fam) hχ]
    unfold e9EllYE
    rw [katoNATHCast_trans]
    rfl
  have H := e9H4 P P.Z (famRad fam) (famPsiO fam) (famPsiG fam _ (e9Ell_famψ ℓ fam hM Wm hW hgood)) (e9EllChiO fam)
    (e9Ell_hχoFam fam) _ (e9Ell_hψ ℓ fam hM Wm hW hgood) (fun _ => rfl)
    (famPsiG_spec fam _ (e9Ell_famψ ℓ fam hM Wm hW hgood)) (famEpsX fam x) hodd hχ hodd' hM' W' hW' h2 hgood'
    invv' invR' h1' hB
    (e9FamLinkOfChar (e9EllFamLink ℓ fam (NeZero.ne ℓ) hM Wm hW hgood)
      fun σ => (congrArg (fun f : Gal(katoGTOmega/ℚ) →* ℤˣ => f σ) hE).symm) k
    (e9SigmaCoeffCq ℓ fam (NeZero.ne ℓ) hM Wm hW hgood x (ctrlCharEmb P.D P.s) (ctrlCharEmb_sq P.hs2)
      (ctrlCharEmb_ne_zero P.hs) k)
    (e9SigmaCoeffCq_hgen ℓ fam (NeZero.ne ℓ) hM Wm hW hgood x (ctrlCharEmb P.D P.s) (ctrlCharEmb_sq P.hs2)
      (ctrlCharEmb_ne_zero P.hs) hM' W' hW' h2 hgood' (ctrlχ P) (ctrlχ_isOpen P) k)
  have hY := famCentralY_eq_ctrlyF P P.Z rfl (famRad fam) (famLevelPNat_eq_famRad fam x).symm (famPsiO fam)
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
