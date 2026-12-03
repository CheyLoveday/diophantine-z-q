import ZInQKernel.Contrib.OneProof.RC.Even.AppEControlCentralImage
import ZInQKernel.Contrib.OneProof.Ms7Mx.G6.C.RC_Even_AppEControlStep5V2
import ZInQKernel.Contrib.OneProof.Ms7Mx.G6.C.RC_Even_AppEAssembledEllV1

/-! Edition C copy of `ZInQKernel.Contrib.OneProof.RC.Even.AppEControlCentralImage` (generated): its declarations over the central
normalization, over the restated one (suffix `NC`), with the edition's patch records. -/

attribute [local instance] ZInQ.Manuscript.RC.Even.ExpStar.EllControlDataNC.instY
attribute [local instance] ZInQ.Manuscript.RC.Even.ExpStar.EllControlDataNC.modY

universe u v w
open scoped TensorProduct
noncomputable section
namespace ZInQ.Manuscript.RC.Even.ExpStar

open CategoryTheory Limits Abelian ZInQ.Contrib.EtaleFieldGalois ZInQ.Contrib.HochschildSerre
  ZInQ.Contrib.GaloisPT ZInQ.Contrib.CloudB3RC53 ZInQ.Manuscript.RC.KatoSupport
  ZInQ.Contrib.K16KatoModular ZInQ.Manuscript.RC.Even.AppE ZInQ.Contrib.K16CoeffSheaf
  ZInQ.Contrib.EtaleGaloisComparison ZInQ.Contrib.MilneII29Printed
attribute [local instance] gsDataSDecEq hasExt_gp2 omegaDecEq FinSys.md
variable {ℓ N : ℕ} {hℓ : ℓ ≠ 0} {hNp : EllPinnedN ℓ N} [(Ecurve ℓ).IsElliptic]
  {L : CentralNormalizationNC (Ecurve ℓ)} {cE : ℕ}
section CentralImage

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
/-- **`χ_h` from `s` is the family character at `x`** (PROVED): both are `σ ↦ σ(r)/r` for a square root `r` of `h`
in `Ω` (`quadChar_eq_of_sq_eq`). -/
theorem ctrlχ_eq_familyCharNC (P : EllKatoCoreNC K fam x invv invR h1 hloc C eM) (σ : Gal(katoGTOmega/ℚ)) :
    ctrlχNC P σ = familyChar Qb fam x σ := by
  have hsq : (familySqrt Qb fam x) ^ 2 = (ctrlCharEmb P.D P.s) ^ 2 := by
    rw [familySqrt_sq, ctrlCharEmb_sq P.hs2]
  exact quadChar_eq_of_sq_eq _ _ _ _ _ _ hsq σ

/-- **The constituent's factorization at the family level** (PROVED): `χ_h = (ψ ∘ red) ∘ κ_{D'} · ψ₂ ∘ κ₈` with
`D' = famLevelPNat fam x |h|`. -/
theorem ctrlχ_fac_famLevelNC (P : EllKatoCoreNC K fam x invv invR h1 hloc C eM) (σ : Gal(katoGTOmega/ℚ)) :
    ctrlχNC P σ = ((ctrlψNC P).comp (ZMod.unitsMap (dvd_famLevelPNat fam x (ctrlDNC P))))
      (katoCycD (famLevelPNat fam x (ctrlDNC P) : ℕ) σ) * katoDyChar (ctrlψ₂NC P) σ := by
  rw [ctrlyDNC.ctrl_hfac' P σ, P.ctrlHψ' σ]

/-- **The family factorization identifies the constituent's characters** (PROVED): if the family character at `x`
factors at the odd level `D = famLevelPNat fam x |h|` as `ψ'' ∘ κ_D · ψ₂' ∘ κ₈`, then `ψ''` is the constituent's
`ψ` pulled back to `D` and `ψ₂'` is its dyadic part (`fac_unique`). -/
theorem famCentral_identNC (P : EllKatoCoreNC K fam x invv invR h1 hloc C eM) (D : ℕ+)
    (hD : D = famLevelPNat fam x (ctrlDNC P)) (hdvd : ((ctrlDNC P : ℕ+) : ℕ) ∣ (D : ℕ))
    (ψ'' : (ZMod D)ˣ →* ℤˣ) (ψ₂' : FullGroup 1 →* ℤˣ)
    (hfam : ∀ σ, familyChar Qb fam x σ = ψ'' (katoCycD D σ) * katoDyChar ψ₂' σ) :
    (∀ u, ψ'' u = ctrlψNC P (ZMod.unitsMap hdvd u)) ∧ ψ₂' = ctrlψ₂NC P := by
  subst hD
  have hodd : Odd ((famLevelPNat fam x (ctrlDNC P) : ℕ+) : ℕ) :=
    famLevelPNat_odd hNp.ne_zero fam x (ctrlDNC P)
      (ctrlCharOddLevel_odd (fam.sqfree x).ne_zero (fam.odd x))
  have hP : ∀ σ, ψ'' (katoCycD (famLevelPNat fam x (ctrlDNC P) : ℕ) σ) * katoDyChar ψ₂' σ =
      ((ctrlψNC P).comp (ZMod.unitsMap hdvd)) (katoCycD (famLevelPNat fam x (ctrlDNC P) : ℕ) σ) *
        katoDyChar (ctrlψ₂NC P) σ := fun σ =>
    (hfam σ).symm.trans ((ctrlχ_eq_familyCharNC P σ).symm.trans (ctrlχ_fac_famLevelNC P σ))
  obtain ⟨h1', h2'⟩ := FamilyCharFac.fac_unique hodd hP
  exact ⟨fun u => by rw [h1']; rfl, h2'⟩

/-- `|h|` divides the family level (PROVED, from the level tie). -/
theorem famCentral_hdvdNC (P : EllKatoCoreNC K fam x invv invR h1 hloc C eM) (D : ℕ+)
    (hD : D = famLevelPNat fam x (ctrlDNC P)) : ((ctrlDNC P : ℕ+) : ℕ) ∣ (D : ℕ) := by
  subst hD
  exact dvd_famLevelPNat fam x (ctrlDNC P)

/-- **The odd part of the specialized family character is the constituent's** (PROVED): with `χ = ψo ∘ κ_D`,
`ψ = ψG ∘ κ_D` and `ψo · ε∘ψG` the constituent's `ψ` pulled back to `D`, `χ · ε∘ψ = ctrlχoNC P`. -/
theorem famCentral_hoddNC (P : EllKatoCoreNC K fam x invv invR h1 hloc C eM) {nb : ℕ} (D : ℕ+)
    (ψo : (ZMod D)ˣ →* ℤˣ) (ψG : (ZMod D)ˣ →* Multiplicative (Fin nb → ZMod 2))
    (χ : Gal(katoGTOmega/ℚ) →* ℤˣ) (ψ : Gal(katoGTOmega/ℚ) →* Multiplicative (Fin nb → ZMod 2))
    (hfo : ∀ σ, χ σ = ψo (katoCycD D σ)) (hfG : ∀ σ, ψ σ = ψG (katoCycD D σ))
    (ε : Multiplicative (Fin nb → ZMod 2) →* ℤˣ) (hdvd : ((ctrlDNC P : ℕ+) : ℕ) ∣ (D : ℕ))
    (h3 : ∀ u, (ψo * ε.comp ψG) u = ctrlψNC P (ZMod.unitsMap hdvd u)) :
    ∀ σ, (χ * ε.comp ψ) σ = ctrlχoNC P σ := by
  intro σ
  have h := h3 (katoCycD D σ)
  rw [MonoidHom.mul_apply, MonoidHom.comp_apply] at h
  rw [MonoidHom.mul_apply, MonoidHom.comp_apply, hfo σ, hfG σ, h,
    ← FamilyCharFac.katoCycD_compat hdvd σ]
  rfl

/-- **The σ₀-specialization of the family class at `x`, in the constituent's specialized module** (a
definition): `famSpec ε` applied to `katoFamClass`, then the dyadic twist `katoDyPsi`, the tower isomorphism and
`katoSpecialize`, exactly as `ctrlyF` is built from `katoZDDyNat`. -/
def famCentralYNC (P : EllKatoCoreNC K fam x invv invR h1 hloc C eM) {nb : ℕ} (Z : KatoZetaData K.W K.Mk)
    (D : ℕ+) (ψo : (ZMod D)ˣ →* ℤˣ) (ψG : (ZMod D)ˣ →* Multiplicative (Fin nb → ZMod 2))
    (χ : Gal(katoGTOmega/ℚ) →* ℤˣ) (hχ : IsOpen (χ.ker : Set Gal(katoGTOmega/ℚ)))
    (ψ : Gal(katoGTOmega/ℚ) →* Multiplicative (Fin nb → ZMod 2))
    (hψ : IsOpen (ψ.ker : Set Gal(katoGTOmega/ℚ)))
    (hfo : ∀ σ, χ σ = ψo (katoCycD D σ)) (hfG : ∀ σ, ψ σ = ψG (katoCycD D σ))
    (ε : Multiplicative (Fin nb → ZMod 2) →* ℤˣ) (hodd : ∀ σ, (χ * ε.comp ψ) σ = ctrlχoNC P σ) :
    ctrlYNC P :=
  katoSpecialize K.Mk (concτA (Ecurve ℓ) (ctrlχNC P) (ctrlχ_isOpenNC P))
    (katoGL_concA_tors (Ecurve ℓ) (ctrlχNC P) (ctrlχ_isOpenNC P))
    (ModuleCat.Hom.hom (katoTwTowerIso K.Mk (ctrlχNC P) (ctrlχ_isOpenNC P)).hom
      (katoDyPsi (ctrlχoNC P)
        (ctrlCharChiOdd_isOpen_ker P.D P.s P.hs (fam.h x) P.hs2 (fam.sqfree x) (fam.odd x))
        (ctrlψ₂NC P) (ctrlχNC P) (ctrlχ_isOpenNC P) (ctrlyDNC.ctrl_hfac' P)
        (katoNATHMap K.Mk (famRep_cont χ hχ ψ hψ)
          (katoRTTwistRep_cont (ctrlχoNC P)
            (ctrlCharChiOdd_isOpen_ker P.D P.s P.hs (fam.h x) P.hs2 (fam.sqfree x) (fam.odd x)))
          (famSpec_equivariant_of_eq ε χ ψ (ctrlχoNC P) hodd) 1
          (katoFamClass Z D ψo ψG χ hχ ψ hψ hfo hfG))))

/-- **The σ₀-specialization of the family class is the constituent's `yF`** (PROVED): under the node tie
`Z = P.Z`, the level tie `D = famLevelPNat fam x |h|` and `ψo · ε∘ψG = ψ ∘ red` (the character identification),
`famCentralYNC … = P.ctrlyF`. The proof is lane (b)'s computation `famSpec ∘ famPhiLat = katoPhiLat (ψo · ε∘ψG)`
(`famSpec_comp_famPhiLat`) inside the definitions. -/
theorem famCentralY_eq_ctrlyFNC (P : EllKatoCoreNC K fam x invv invR h1 hloc C eM) {nb : ℕ}
    (Z : KatoZetaData K.W K.Mk) (hZ : Z = P.Z) (D : ℕ+) (hD : D = famLevelPNat fam x (ctrlDNC P))
    (ψo : (ZMod D)ˣ →* ℤˣ) (ψG : (ZMod D)ˣ →* Multiplicative (Fin nb → ZMod 2))
    (χ : Gal(katoGTOmega/ℚ) →* ℤˣ) (hχ : IsOpen (χ.ker : Set Gal(katoGTOmega/ℚ)))
    (ψ : Gal(katoGTOmega/ℚ) →* Multiplicative (Fin nb → ZMod 2))
    (hψ : IsOpen (ψ.ker : Set Gal(katoGTOmega/ℚ)))
    (hfo : ∀ σ, χ σ = ψo (katoCycD D σ)) (hfG : ∀ σ, ψ σ = ψG (katoCycD D σ))
    (ε : Multiplicative (Fin nb → ZMod 2) →* ℤˣ) (hdvd : ((ctrlDNC P : ℕ+) : ℕ) ∣ (D : ℕ))
    (h3 : ∀ u, (ψo * ε.comp ψG) u = ctrlψNC P (ZMod.unitsMap hdvd u)) :
    famCentralYNC P Z D ψo ψG χ hχ ψ hψ hfo hfG ε (famCentral_hoddNC P D ψo ψG χ ψ hfo hfG ε hdvd h3) =
      P.ctrlyF := by
  subst hZ
  subst hD
  have hψeq : ψo * ε.comp ψG = (ctrlψNC P).comp (ZMod.unitsMap (dvd_famLevelPNat fam x (ctrlDNC P))) :=
    MonoidHom.ext h3
  have hmain : katoNATHMap K.Mk (famRep_cont χ hχ ψ hψ)
      (katoRTTwistRep_cont (ctrlχoNC P)
        (ctrlCharChiOdd_isOpen_ker P.D P.s P.hs (fam.h x) P.hs2 (fam.sqfree x) (fam.odd x)))
      (famSpec_equivariant_of_eq ε χ ψ (ctrlχoNC P) (famCentral_hoddNC P _ ψo ψG χ ψ hfo hfG ε hdvd h3)) 1
      (katoFamClass P.Z (famLevelPNat fam x (ctrlDNC P)) ψo ψG χ hχ ψ hψ hfo hfG) =
      katoZDPhiH P.Z (ctrlχoNC P)
        (ctrlCharChiOdd_isOpen_ker P.D P.s P.hs (fam.h x) P.hs2 (fam.sqfree x) (fam.odd x))
        (famLevelPNat fam x (ctrlDNC P))
        ((ctrlψNC P).comp (ZMod.unitsMap (dvd_famLevelPNat fam x (ctrlDNC P)))) (P.ctrlHψ')
        (P.Z.z (famLevelPNat fam x (ctrlDNC P))) := by
    have hlin : famSpec (E' := Ecurve ℓ) ε ∘ₗ famPhiLat P.Z.L ψo ψG =
        katoPhiLat P.Z.L (katoLatIdx P.Z.L) (katoLatIdx_spec P.Z.L)
          ((ctrlψNC P).comp (ZMod.unitsMap (dvd_famLevelPNat fam x (ctrlDNC P)))) := by
      rw [famSpec_comp_famPhiLat, hψeq]
    rw [katoFamClass, ← katoNATHMap_comp]
    exact congrArg (fun f => f (P.Z.z (famLevelPNat fam x (ctrlDNC P))))
      (katoNATHMap_congr K.Mk _ _ _ _ hlin 1)
  unfold famCentralYNC EllKatoCoreNC.ctrlyF katoZDDyNat
  rw [hmain]

end CentralImage

end ZInQ.Manuscript.RC.Even.ExpStar
