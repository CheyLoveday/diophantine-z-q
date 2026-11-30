import ZInQKernel.Contrib.OneProof.RC.Even.AppEControlStep5V2
import ZInQKernel.Contrib.OneProof.RC.Even.AppEE9KatoFam
import ZInQKernel.Contrib.OneProof.RC.Even.FamilyCharFac

/-!
# Theorem 5.3, Lane RC11-even, App E lane (d): the central image of the family class

The 11/5 manuscript (`diophantine_zq.tex`), Appendix E, tex 7519–7521 and 7755 (the retained class
`z = 2^{c_E} F_E (Z_F)_h` and the lift `b` of `2z`), with the family class `Z_F` of (K1), tex 6862–6866, as
lane (b) defines it (`katoFamClass`: the push-forward of Kato's `Z.z D` along `u ↦ ψo(u)·[ψG(u)]`).

The constituent's retained class `z = (ellKatoConstituentOfCmpV2 P …).z` is `sp (FE • yF)`, where `yF = P.ctrlyF`
is the specialization of Kato's dyadic class `katoZDDyNat P.Z … D' ψ' …` at the family level
`D' = famLevelPNat fam x |h|` (`ellKatoConstituentOfCmpV2_z`). This file shows that `yF` is the σ₀-specialization
of the family class at the constituent `x`, so that `z = sp (FE • (σ₀-specialization of Z_F at x))` exactly
(no unit, no power of `2`: the family class is Kato's integral class, `2^{c_E}·Z_F` in the manuscript's
normalization, and the factor `2^{c_E}` lives in `hTr` / `κ`).

* `famSpec_equivariant_of_eq` (PROVED): `famSpec ε` is equivariant into `T(χ')` whenever `χ · ε∘ψ = χ'`.
* `famCentralY` (a definition): the specialization `famSpec ε` of `katoFamClass`, followed by the dyadic twist
  `katoDyPsi`, the tower isomorphism and `katoSpecialize`, exactly as `ctrlyF` is built from `katoZDDyNat`.
* `ctrlχ_eq_familyChar` (PROVED): the constituent's character `σ ↦ σ(√h)/√h` (from `s`) is the family
  character at `x` (two square roots of `h`, `quadChar_eq_of_sq_eq`).
* `famCentral_ident` (PROVED): if the family character at `x` factors at the odd level `D = famLevelPNat fam x |h|`
  as `(ψo · ε∘ψG) ∘ κ_D · ψ₂'`, then `ψo · ε∘ψG` is the constituent's `ψ` pulled back to `D` and `ψ₂'` is its
  dyadic part (uniqueness of the factorization, `fac_unique`).
* `famCentral_hodd` (PROVED): then `χ · ε∘ψ` is the constituent's odd part `ctrlχo P`.
* **`famCentralY_eq_ctrlyF`** (PROVED): under the node tie `Z = P.Z`, the level tie `D = famLevelPNat fam x |h|`
  and the character identification, `famCentralY … = P.ctrlyF`.
* **`ellKatoConstituentOfCmpV2_z_famClass`** (PROVED): the exact σ₀ equation in `C.M`,
  `z = sp (FE • famCentralY …)`; `ellKatoConstituentOfCmpV2_z_famClass_spAdd` states it with the global
  comparison map `spAddCtrlW` (the constructor's `sp` is that map by definition).
* `ellKatoConstituentOfCmpV2_z_famClass_of_fam` (PROVED): the same with the character identification derived from
  a factorization of the family character at `x` at the level `D`.
* `ellKatoConstituentOfCmpV2_z_famClass_FE` (PROVED): the same with `FE` replaced by `F_E(0) =
  constantCoeff (F₂ · F_bad)`, under the tie `σ₀(F₂ · F_bad) = FE` (TRANSCRIPTION: the manuscript has one
  `F_E ∈ Λ`, tex 6868 / 7297 / 7312, with `FE = F_E(0)`).
-/

universe u v w

open scoped TensorProduct

noncomputable section

namespace ZInQ.Manuscript.RC.Even.ExpStar

open CategoryTheory Limits Abelian ZInQ.Contrib.EtaleFieldGalois ZInQ.Contrib.HochschildSerre
  ZInQ.Contrib.GaloisPT ZInQ.Contrib.CloudB3RC53 ZInQ.Manuscript.RC.KatoSupport
  ZInQ.Contrib.K16KatoModular ZInQ.Manuscript.RC.Even.AppE ZInQ.Contrib.K16CoeffSheaf
  ZInQ.Contrib.EtaleGaloisComparison ZInQ.Contrib.MilneII29Printed

attribute [local instance] gsDataSDecEq hasExt_gp2 omegaDecEq FinSys.md

/-! ## The specialization into a twist given by an equal character -/

/-- **`famSpec ε` is equivariant into `T(χ')` whenever `χ · ε∘ψ = χ'` pointwise** (PROVED, from
`famSpec_equivariant`). -/
theorem famSpec_equivariant_of_eq {nb : ℕ} {E' : WeierstrassCurve ℚ}
    (ε : Multiplicative (Fin nb → ZMod 2) →* ℤˣ) (χ : Gal(katoGTOmega/ℚ) →* ℤˣ)
    (ψ : Gal(katoGTOmega/ℚ) →* Multiplicative (Fin nb → ZMod 2)) (χ' : Gal(katoGTOmega/ℚ) →* ℤˣ)
    (h : ∀ σ, (χ * ε.comp ψ) σ = χ' σ) :
    KatoEquivariant (famSpec (E' := E') ε) (famRep χ ψ) (katoRTTwistRep E' χ') := by
  obtain rfl : χ * ε.comp ψ = χ' := MonoidHom.ext h
  exact famSpec_equivariant ε χ ψ

variable {ℓ N : ℕ} {hℓ : ℓ ≠ 0} {hNp : EllPinnedN ℓ N} [(Ecurve ℓ).IsElliptic]
  {L : CentralNormalization (Ecurve ℓ)} {cE : ℕ}

section CentralImage

variable {K : EllKatoUniform ℓ N hℓ hNp L cE} {fam : BinaryFamily N} {x : Fin fam.b → ZMod 2}
  [(ellE ℓ (fam.h x)).IsElliptic]
  {invv : ∀ v : placesS (famS N fam x),
    Ext.{0} (trivialZDisc (GvS _ v)) ((pullbackDisc (φvS _ v)).obj (μS _)) 2 →+ Λ₂}
  {invR : Ext.{0} (trivialZDisc (HrealS (famS N fam x)))
    ((pullbackDisc (subgroupIncl (HrealS _))).obj (μS _)) 2 →+ Λ₂}
  {h1 : (gsDataS (famS N fam x) invv invR).FiniteCohGS}
  {hloc : (gsDataS (famS N fam x) invv invR).FiniteCohLocal}
  {C : CentralLengthGalois}
  {eM : C.M ≃ₗ[ℤ_[2]] ((gsTowerS (famS N fam x) (ellE ℓ (fam.h x)) invv invR).sysH 1 h1).L}

/-! ## The constituent's character is the family character -/

/-- **`χ_h` from `s` is the family character at `x`** (PROVED): both are `σ ↦ σ(r)/r` for a square root `r` of `h`
in `Ω` (`quadChar_eq_of_sq_eq`). -/
theorem ctrlχ_eq_familyChar (P : EllKatoCore K fam x invv invR h1 hloc C eM) (σ : Gal(katoGTOmega/ℚ)) :
    ctrlχ P σ = familyChar Qb fam x σ := by
  have hsq : (familySqrt Qb fam x) ^ 2 = (ctrlCharEmb P.D P.s) ^ 2 := by
    rw [familySqrt_sq, ctrlCharEmb_sq P.hs2]
  exact quadChar_eq_of_sq_eq _ _ _ _ _ _ hsq σ

/-- **The constituent's factorization at the family level** (PROVED): `χ_h = (ψ ∘ red) ∘ κ_{D'} · ψ₂ ∘ κ₈` with
`D' = famLevelPNat fam x |h|`. -/
theorem ctrlχ_fac_famLevel (P : EllKatoCore K fam x invv invR h1 hloc C eM) (σ : Gal(katoGTOmega/ℚ)) :
    ctrlχ P σ = ((ctrlψ P).comp (ZMod.unitsMap (dvd_famLevelPNat fam x (ctrlD P))))
      (katoCycD (famLevelPNat fam x (ctrlD P) : ℕ) σ) * katoDyChar (ctrlψ₂ P) σ := by
  rw [ctrlyD.ctrl_hfac' P σ, P.ctrlHψ' σ]

/-- **The family factorization identifies the constituent's characters** (PROVED): if the family character at `x`
factors at the odd level `D = famLevelPNat fam x |h|` as `ψ'' ∘ κ_D · ψ₂' ∘ κ₈`, then `ψ''` is the constituent's
`ψ` pulled back to `D` and `ψ₂'` is its dyadic part (`fac_unique`). -/
theorem famCentral_ident (P : EllKatoCore K fam x invv invR h1 hloc C eM) (D : ℕ+)
    (hD : D = famLevelPNat fam x (ctrlD P)) (hdvd : ((ctrlD P : ℕ+) : ℕ) ∣ (D : ℕ))
    (ψ'' : (ZMod D)ˣ →* ℤˣ) (ψ₂' : FullGroup 1 →* ℤˣ)
    (hfam : ∀ σ, familyChar Qb fam x σ = ψ'' (katoCycD D σ) * katoDyChar ψ₂' σ) :
    (∀ u, ψ'' u = ctrlψ P (ZMod.unitsMap hdvd u)) ∧ ψ₂' = ctrlψ₂ P := by
  subst hD
  have hodd : Odd ((famLevelPNat fam x (ctrlD P) : ℕ+) : ℕ) :=
    famLevelPNat_odd hNp.ne_zero fam x (ctrlD P)
      (ctrlCharOddLevel_odd (fam.sqfree x).ne_zero (fam.odd x))
  have hP : ∀ σ, ψ'' (katoCycD (famLevelPNat fam x (ctrlD P) : ℕ) σ) * katoDyChar ψ₂' σ =
      ((ctrlψ P).comp (ZMod.unitsMap hdvd)) (katoCycD (famLevelPNat fam x (ctrlD P) : ℕ) σ) *
        katoDyChar (ctrlψ₂ P) σ := fun σ =>
    (hfam σ).symm.trans ((ctrlχ_eq_familyChar P σ).symm.trans (ctrlχ_fac_famLevel P σ))
  obtain ⟨h1', h2'⟩ := FamilyCharFac.fac_unique hodd hP
  exact ⟨fun u => by rw [h1']; rfl, h2'⟩

/-- `|h|` divides the family level (PROVED, from the level tie). -/
theorem famCentral_hdvd (P : EllKatoCore K fam x invv invR h1 hloc C eM) (D : ℕ+)
    (hD : D = famLevelPNat fam x (ctrlD P)) : ((ctrlD P : ℕ+) : ℕ) ∣ (D : ℕ) := by
  subst hD
  exact dvd_famLevelPNat fam x (ctrlD P)

/-- **The odd part of the specialized family character is the constituent's** (PROVED): with `χ = ψo ∘ κ_D`,
`ψ = ψG ∘ κ_D` and `ψo · ε∘ψG` the constituent's `ψ` pulled back to `D`, `χ · ε∘ψ = ctrlχo P`. -/
theorem famCentral_hodd (P : EllKatoCore K fam x invv invR h1 hloc C eM) {nb : ℕ} (D : ℕ+)
    (ψo : (ZMod D)ˣ →* ℤˣ) (ψG : (ZMod D)ˣ →* Multiplicative (Fin nb → ZMod 2))
    (χ : Gal(katoGTOmega/ℚ) →* ℤˣ) (ψ : Gal(katoGTOmega/ℚ) →* Multiplicative (Fin nb → ZMod 2))
    (hfo : ∀ σ, χ σ = ψo (katoCycD D σ)) (hfG : ∀ σ, ψ σ = ψG (katoCycD D σ))
    (ε : Multiplicative (Fin nb → ZMod 2) →* ℤˣ) (hdvd : ((ctrlD P : ℕ+) : ℕ) ∣ (D : ℕ))
    (h3 : ∀ u, (ψo * ε.comp ψG) u = ctrlψ P (ZMod.unitsMap hdvd u)) :
    ∀ σ, (χ * ε.comp ψ) σ = ctrlχo P σ := by
  intro σ
  have h := h3 (katoCycD D σ)
  rw [MonoidHom.mul_apply, MonoidHom.comp_apply] at h
  rw [MonoidHom.mul_apply, MonoidHom.comp_apply, hfo σ, hfG σ, h,
    ← FamilyCharFac.katoCycD_compat hdvd σ]
  rfl

/-! ## The σ₀-specialization of the family class -/

/-- **The σ₀-specialization of the family class at `x`, in the constituent's specialized module** (a
definition): `famSpec ε` applied to `katoFamClass`, then the dyadic twist `katoDyPsi`, the tower isomorphism and
`katoSpecialize`, exactly as `ctrlyF` is built from `katoZDDyNat`. -/
def famCentralY (P : EllKatoCore K fam x invv invR h1 hloc C eM) {nb : ℕ} (Z : KatoZetaData K.W K.Mk)
    (D : ℕ+) (ψo : (ZMod D)ˣ →* ℤˣ) (ψG : (ZMod D)ˣ →* Multiplicative (Fin nb → ZMod 2))
    (χ : Gal(katoGTOmega/ℚ) →* ℤˣ) (hχ : IsOpen (χ.ker : Set Gal(katoGTOmega/ℚ)))
    (ψ : Gal(katoGTOmega/ℚ) →* Multiplicative (Fin nb → ZMod 2))
    (hψ : IsOpen (ψ.ker : Set Gal(katoGTOmega/ℚ)))
    (hfo : ∀ σ, χ σ = ψo (katoCycD D σ)) (hfG : ∀ σ, ψ σ = ψG (katoCycD D σ))
    (ε : Multiplicative (Fin nb → ZMod 2) →* ℤˣ) (hodd : ∀ σ, (χ * ε.comp ψ) σ = ctrlχo P σ) :
    ctrlY P :=
  katoSpecialize K.Mk (concτA (Ecurve ℓ) (ctrlχ P) (ctrlχ_isOpen P))
    (katoGL_concA_tors (Ecurve ℓ) (ctrlχ P) (ctrlχ_isOpen P))
    (ModuleCat.Hom.hom (katoTwTowerIso K.Mk (ctrlχ P) (ctrlχ_isOpen P)).hom
      (katoDyPsi (ctrlχo P)
        (ctrlCharChiOdd_isOpen_ker P.D P.s P.hs (fam.h x) P.hs2 (fam.sqfree x) (fam.odd x))
        (ctrlψ₂ P) (ctrlχ P) (ctrlχ_isOpen P) (ctrlyD.ctrl_hfac' P)
        (katoNATHMap K.Mk (famRep_cont χ hχ ψ hψ)
          (katoRTTwistRep_cont (ctrlχo P)
            (ctrlCharChiOdd_isOpen_ker P.D P.s P.hs (fam.h x) P.hs2 (fam.sqfree x) (fam.odd x)))
          (famSpec_equivariant_of_eq ε χ ψ (ctrlχo P) hodd) 1
          (katoFamClass Z D ψo ψG χ hχ ψ hψ hfo hfG))))

/-- **The σ₀-specialization of the family class is the constituent's `yF`** (PROVED): under the node tie
`Z = P.Z`, the level tie `D = famLevelPNat fam x |h|` and `ψo · ε∘ψG = ψ ∘ red` (the character identification),
`famCentralY … = P.ctrlyF`. The proof is lane (b)'s computation `famSpec ∘ famPhiLat = katoPhiLat (ψo · ε∘ψG)`
(`famSpec_comp_famPhiLat`) inside the definitions. -/
theorem famCentralY_eq_ctrlyF (P : EllKatoCore K fam x invv invR h1 hloc C eM) {nb : ℕ}
    (Z : KatoZetaData K.W K.Mk) (hZ : Z = P.Z) (D : ℕ+) (hD : D = famLevelPNat fam x (ctrlD P))
    (ψo : (ZMod D)ˣ →* ℤˣ) (ψG : (ZMod D)ˣ →* Multiplicative (Fin nb → ZMod 2))
    (χ : Gal(katoGTOmega/ℚ) →* ℤˣ) (hχ : IsOpen (χ.ker : Set Gal(katoGTOmega/ℚ)))
    (ψ : Gal(katoGTOmega/ℚ) →* Multiplicative (Fin nb → ZMod 2))
    (hψ : IsOpen (ψ.ker : Set Gal(katoGTOmega/ℚ)))
    (hfo : ∀ σ, χ σ = ψo (katoCycD D σ)) (hfG : ∀ σ, ψ σ = ψG (katoCycD D σ))
    (ε : Multiplicative (Fin nb → ZMod 2) →* ℤˣ) (hdvd : ((ctrlD P : ℕ+) : ℕ) ∣ (D : ℕ))
    (h3 : ∀ u, (ψo * ε.comp ψG) u = ctrlψ P (ZMod.unitsMap hdvd u)) :
    famCentralY P Z D ψo ψG χ hχ ψ hψ hfo hfG ε (famCentral_hodd P D ψo ψG χ ψ hfo hfG ε hdvd h3) =
      P.ctrlyF := by
  subst hZ
  subst hD
  have hψeq : ψo * ε.comp ψG = (ctrlψ P).comp (ZMod.unitsMap (dvd_famLevelPNat fam x (ctrlD P))) :=
    MonoidHom.ext h3
  have hmain : katoNATHMap K.Mk (famRep_cont χ hχ ψ hψ)
      (katoRTTwistRep_cont (ctrlχo P)
        (ctrlCharChiOdd_isOpen_ker P.D P.s P.hs (fam.h x) P.hs2 (fam.sqfree x) (fam.odd x)))
      (famSpec_equivariant_of_eq ε χ ψ (ctrlχo P) (famCentral_hodd P _ ψo ψG χ ψ hfo hfG ε hdvd h3)) 1
      (katoFamClass P.Z (famLevelPNat fam x (ctrlD P)) ψo ψG χ hχ ψ hψ hfo hfG) =
      katoZDPhiH P.Z (ctrlχo P)
        (ctrlCharChiOdd_isOpen_ker P.D P.s P.hs (fam.h x) P.hs2 (fam.sqfree x) (fam.odd x))
        (famLevelPNat fam x (ctrlD P))
        ((ctrlψ P).comp (ZMod.unitsMap (dvd_famLevelPNat fam x (ctrlD P)))) (P.ctrlHψ')
        (P.Z.z (famLevelPNat fam x (ctrlD P))) := by
    have hlin : famSpec (E' := Ecurve ℓ) ε ∘ₗ famPhiLat P.Z.L ψo ψG =
        katoPhiLat P.Z.L (katoLatIdx P.Z.L) (katoLatIdx_spec P.Z.L)
          ((ctrlψ P).comp (ZMod.unitsMap (dvd_famLevelPNat fam x (ctrlD P)))) := by
      rw [famSpec_comp_famPhiLat, hψeq]
    rw [katoFamClass, ← katoNATHMap_comp]
    exact congrArg (fun f => f (P.Z.z (famLevelPNat fam x (ctrlD P))))
      (katoNATHMap_congr K.Mk _ _ _ _ hlin 1)
  unfold famCentralY EllKatoCore.ctrlyF katoZDDyNat
  rw [hmain]

/-! ## The exact σ₀ equation for the retained class -/

/-- **The retained class is the image of `FE` times the σ₀-specialization of the family class** (PROVED): the
exact equation in `C.M`, with the constructor's comparison `sp` (no unit, no power of `2`). -/
theorem ellKatoConstituentOfCmpV2_z_famClass (P : EllKatoCore K fam x invv invR h1 hloc C eM)
    (hMk : k16S K.Mk = famS N fam x) (hE : EtaleGaloisExactE K.Mk)
    (hB : ∀ n, EtaleGaloisCqBij K.Mk hE (towerCq (k16S K.Mk) (ellE ℓ (fam.h x)) n) 1)
    (hTr : ((2 : ℚ_[2]) ^ cE)⁻¹ * ellDexp K fam x invv invR hloc P.hM
      (locAddCtrlV2 P hMk hE hB (ctrlyD P)) = P.κ)
    (hP : KatoNorm812c P.Z) {e : ℕ} (hK5 : K5Shape K.W.N (familyF fam) e P.Z.c P.Z.ds)
    (FE : ℤ_[2]) (hFE : ((FE : ℤ_[2]) : ℚ_[2]) = P.FE0) (h2R : ∀ w : C.HR1, (2 : ℤ_[2]) • w = 0)
    {nb : ℕ} (Z : KatoZetaData K.W K.Mk) (hZ : Z = P.Z) (D : ℕ+) (hD : D = famLevelPNat fam x (ctrlD P))
    (ψo : (ZMod D)ˣ →* ℤˣ) (ψG : (ZMod D)ˣ →* Multiplicative (Fin nb → ZMod 2))
    (χ : Gal(katoGTOmega/ℚ) →* ℤˣ) (hχ : IsOpen (χ.ker : Set Gal(katoGTOmega/ℚ)))
    (ψ : Gal(katoGTOmega/ℚ) →* Multiplicative (Fin nb → ZMod 2))
    (hψ : IsOpen (ψ.ker : Set Gal(katoGTOmega/ℚ)))
    (hfo : ∀ σ, χ σ = ψo (katoCycD D σ)) (hfG : ∀ σ, ψ σ = ψG (katoCycD D σ))
    (ε : Multiplicative (Fin nb → ZMod 2) →* ℤˣ) (hdvd : ((ctrlD P : ℕ+) : ℕ) ∣ (D : ℕ))
    (h3 : ∀ u, (ψo * ε.comp ψG) u = ctrlψ P (ZMod.unitsMap hdvd u)) :
    (ellKatoConstituentOfCmpV2 P hMk hE hB hTr hP hK5 FE hFE h2R).z =
      (P.toControlDataF (ellKatoStep45OfCmpV2 P hMk hE hB hTr) hP hK5 FE hFE).sp
        ((P.toControlDataF (ellKatoStep45OfCmpV2 P hMk hE hB hTr) hP hK5 FE hFE).FE •
          (@id (P.toControlDataF (ellKatoStep45OfCmpV2 P hMk hE hB hTr) hP hK5 FE hFE).Y
            (famCentralY P Z D ψo ψG χ hχ ψ hψ hfo hfG ε
              (famCentral_hodd P D ψo ψG χ ψ hfo hfG ε hdvd h3)))) := by
  rw [ellKatoConstituentOfCmpV2_z,
    famCentralY_eq_ctrlyF P Z hZ D hD ψo ψG χ hχ ψ hψ hfo hfG ε hdvd h3]
  rfl

/-- **The same, with the global comparison map** (PROVED): the constructor's `sp` is `spAddCtrlW` by definition. -/
theorem ellKatoConstituentOfCmpV2_z_famClass_spAdd (P : EllKatoCore K fam x invv invR h1 hloc C eM)
    (hMk : k16S K.Mk = famS N fam x) (hE : EtaleGaloisExactE K.Mk)
    (hB : ∀ n, EtaleGaloisCqBij K.Mk hE (towerCq (k16S K.Mk) (ellE ℓ (fam.h x)) n) 1)
    (hTr : ((2 : ℚ_[2]) ^ cE)⁻¹ * ellDexp K fam x invv invR hloc P.hM
      (locAddCtrlV2 P hMk hE hB (ctrlyD P)) = P.κ)
    (hP : KatoNorm812c P.Z) {e : ℕ} (hK5 : K5Shape K.W.N (familyF fam) e P.Z.c P.Z.ds)
    (FE : ℤ_[2]) (hFE : ((FE : ℤ_[2]) : ℚ_[2]) = P.FE0) (h2R : ∀ w : C.HR1, (2 : ℤ_[2]) • w = 0)
    {nb : ℕ} (Z : KatoZetaData K.W K.Mk) (hZ : Z = P.Z) (D : ℕ+) (hD : D = famLevelPNat fam x (ctrlD P))
    (ψo : (ZMod D)ˣ →* ℤˣ) (ψG : (ZMod D)ˣ →* Multiplicative (Fin nb → ZMod 2))
    (χ : Gal(katoGTOmega/ℚ) →* ℤˣ) (hχ : IsOpen (χ.ker : Set Gal(katoGTOmega/ℚ)))
    (ψ : Gal(katoGTOmega/ℚ) →* Multiplicative (Fin nb → ZMod 2))
    (hψ : IsOpen (ψ.ker : Set Gal(katoGTOmega/ℚ)))
    (hfo : ∀ σ, χ σ = ψo (katoCycD D σ)) (hfG : ∀ σ, ψ σ = ψG (katoCycD D σ))
    (ε : Multiplicative (Fin nb → ZMod 2) →* ℤˣ) (hdvd : ((ctrlD P : ℕ+) : ℕ) ∣ (D : ℕ))
    (h3 : ∀ u, (ψo * ε.comp ψG) u = ctrlψ P (ZMod.unitsMap hdvd u)) :
    (ellKatoConstituentOfCmpV2 P hMk hE hB hTr hP hK5 FE hFE h2R).z =
      spAddCtrlW P hMk hE hB
        ((P.toControlDataF (ellKatoStep45OfCmpV2 P hMk hE hB hTr) hP hK5 FE hFE).FE •
          (@id (P.toControlDataF (ellKatoStep45OfCmpV2 P hMk hE hB hTr) hP hK5 FE hFE).Y
            (famCentralY P Z D ψo ψG χ hχ ψ hψ hfo hfG ε
              (famCentral_hodd P D ψo ψG χ ψ hfo hfG ε hdvd h3)))) := by
  rw [ellKatoConstituentOfCmpV2_z_famClass P hMk hE hB hTr hP hK5 FE hFE h2R Z hZ D hD ψo ψG χ hχ ψ hψ hfo
    hfG ε hdvd h3]
  rfl

/-- **The exact σ₀ equation with `F_E(0) = constantCoeff (F₂ · F_bad)`** (PROVED), under the tie
`hFEΛ : constantCoeff (F₂ · F_bad) = FE` (TRANSCRIPTION: one `F_E ∈ Λ`, tex 6868 / 7297 / 7312). -/
theorem ellKatoConstituentOfCmpV2_z_famClass_FE (P : EllKatoCore K fam x invv invR h1 hloc C eM)
    (hMk : k16S K.Mk = famS N fam x) (hE : EtaleGaloisExactE K.Mk)
    (hB : ∀ n, EtaleGaloisCqBij K.Mk hE (towerCq (k16S K.Mk) (ellE ℓ (fam.h x)) n) 1)
    (hTr : ((2 : ℚ_[2]) ^ cE)⁻¹ * ellDexp K fam x invv invR hloc P.hM
      (locAddCtrlV2 P hMk hE hB (ctrlyD P)) = P.κ)
    (hP : KatoNorm812c P.Z) {e : ℕ} (hK5 : K5Shape K.W.N (familyF fam) e P.Z.c P.Z.ds)
    (FE : ℤ_[2]) (hFE : ((FE : ℤ_[2]) : ℚ_[2]) = P.FE0) (h2R : ∀ w : C.HR1, (2 : ℤ_[2]) • w = 0)
    (F₂ Fbad : PowerSeries ℤ_[2]) (hFEΛ : PowerSeries.constantCoeff (F₂ * Fbad) = FE)
    {nb : ℕ} (Z : KatoZetaData K.W K.Mk) (hZ : Z = P.Z) (D : ℕ+) (hD : D = famLevelPNat fam x (ctrlD P))
    (ψo : (ZMod D)ˣ →* ℤˣ) (ψG : (ZMod D)ˣ →* Multiplicative (Fin nb → ZMod 2))
    (χ : Gal(katoGTOmega/ℚ) →* ℤˣ) (hχ : IsOpen (χ.ker : Set Gal(katoGTOmega/ℚ)))
    (ψ : Gal(katoGTOmega/ℚ) →* Multiplicative (Fin nb → ZMod 2))
    (hψ : IsOpen (ψ.ker : Set Gal(katoGTOmega/ℚ)))
    (hfo : ∀ σ, χ σ = ψo (katoCycD D σ)) (hfG : ∀ σ, ψ σ = ψG (katoCycD D σ))
    (ε : Multiplicative (Fin nb → ZMod 2) →* ℤˣ) (hdvd : ((ctrlD P : ℕ+) : ℕ) ∣ (D : ℕ))
    (h3 : ∀ u, (ψo * ε.comp ψG) u = ctrlψ P (ZMod.unitsMap hdvd u)) :
    (ellKatoConstituentOfCmpV2 P hMk hE hB hTr hP hK5 FE hFE h2R).z =
      (P.toControlDataF (ellKatoStep45OfCmpV2 P hMk hE hB hTr) hP hK5 FE hFE).sp
        (PowerSeries.constantCoeff (F₂ * Fbad) •
          (@id (P.toControlDataF (ellKatoStep45OfCmpV2 P hMk hE hB hTr) hP hK5 FE hFE).Y
            (famCentralY P Z D ψo ψG χ hχ ψ hψ hfo hfG ε
              (famCentral_hodd P D ψo ψG χ ψ hfo hfG ε hdvd h3)))) := by
  rw [hFEΛ]
  exact ellKatoConstituentOfCmpV2_z_famClass P hMk hE hB hTr hP hK5 FE hFE h2R Z hZ D hD ψo ψG χ hχ ψ hψ hfo
    hfG ε hdvd h3

/-- **The exact σ₀ equation from the family factorization** (PROVED): as
`ellKatoConstituentOfCmpV2_z_famClass`, with the character identification derived from a factorization of the
family character at `x` at the level `D` (`famCentral_ident`): `familyChar x = (ψo · ε∘ψG) ∘ κ_D · ψ₂' ∘ κ₈`. -/
theorem ellKatoConstituentOfCmpV2_z_famClass_of_fam (P : EllKatoCore K fam x invv invR h1 hloc C eM)
    (hMk : k16S K.Mk = famS N fam x) (hE : EtaleGaloisExactE K.Mk)
    (hB : ∀ n, EtaleGaloisCqBij K.Mk hE (towerCq (k16S K.Mk) (ellE ℓ (fam.h x)) n) 1)
    (hTr : ((2 : ℚ_[2]) ^ cE)⁻¹ * ellDexp K fam x invv invR hloc P.hM
      (locAddCtrlV2 P hMk hE hB (ctrlyD P)) = P.κ)
    (hP : KatoNorm812c P.Z) {e : ℕ} (hK5 : K5Shape K.W.N (familyF fam) e P.Z.c P.Z.ds)
    (FE : ℤ_[2]) (hFE : ((FE : ℤ_[2]) : ℚ_[2]) = P.FE0) (h2R : ∀ w : C.HR1, (2 : ℤ_[2]) • w = 0)
    {nb : ℕ} (Z : KatoZetaData K.W K.Mk) (hZ : Z = P.Z) (D : ℕ+) (hD : D = famLevelPNat fam x (ctrlD P))
    (ψo : (ZMod D)ˣ →* ℤˣ) (ψG : (ZMod D)ˣ →* Multiplicative (Fin nb → ZMod 2))
    (χ : Gal(katoGTOmega/ℚ) →* ℤˣ) (hχ : IsOpen (χ.ker : Set Gal(katoGTOmega/ℚ)))
    (ψ : Gal(katoGTOmega/ℚ) →* Multiplicative (Fin nb → ZMod 2))
    (hψ : IsOpen (ψ.ker : Set Gal(katoGTOmega/ℚ)))
    (hfo : ∀ σ, χ σ = ψo (katoCycD D σ)) (hfG : ∀ σ, ψ σ = ψG (katoCycD D σ))
    (ε : Multiplicative (Fin nb → ZMod 2) →* ℤˣ) (ψ₂' : FullGroup 1 →* ℤˣ)
    (hfam : ∀ σ, familyChar Qb fam x σ = (ψo * ε.comp ψG) (katoCycD D σ) * katoDyChar ψ₂' σ) :
    (ellKatoConstituentOfCmpV2 P hMk hE hB hTr hP hK5 FE hFE h2R).z =
      (P.toControlDataF (ellKatoStep45OfCmpV2 P hMk hE hB hTr) hP hK5 FE hFE).sp
        ((P.toControlDataF (ellKatoStep45OfCmpV2 P hMk hE hB hTr) hP hK5 FE hFE).FE •
          (@id (P.toControlDataF (ellKatoStep45OfCmpV2 P hMk hE hB hTr) hP hK5 FE hFE).Y
            (famCentralY P Z D ψo ψG χ hχ ψ hψ hfo hfG ε
              (famCentral_hodd P D ψo ψG χ ψ hfo hfG ε (famCentral_hdvd P D hD)
                (famCentral_ident P D hD (famCentral_hdvd P D hD) (ψo * ε.comp ψG) ψ₂' hfam).1)))) :=
  ellKatoConstituentOfCmpV2_z_famClass P hMk hE hB hTr hP hK5 FE hFE h2R Z hZ D hD ψo ψG χ hχ ψ hψ hfo hfG ε
    (famCentral_hdvd P D hD) (famCentral_ident P D hD (famCentral_hdvd P D hD) (ψo * ε.comp ψG) ψ₂' hfam).1

end CentralImage

end ZInQ.Manuscript.RC.Even.ExpStar
