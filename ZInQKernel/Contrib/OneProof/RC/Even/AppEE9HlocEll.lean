import ZInQKernel.Contrib.OneProof.RC.Even.AppEE9Hloc
import ZInQKernel.Contrib.OneProof.RC.Even.AppEE9BLamEll
import ZInQKernel.Contrib.OneProof.RC.Even.AppEPosKerFamSpec
import ZInQKernel.Contrib.OneProof.RC.Even.AppEE9FamCharKC
import ZInQKernel.Contrib.OneProof.RC.Even.AppEE9KC2

/-!
# ELLIOT E9 at `E_ℓ`: the assembly binders of `hloc`, discharged

Lane (e)'s `e9Ell_hloc` proves the local half of `hE9` from named inputs. This file supplies the assembly inputs for
ONE shared family class, the one lane (b)'s `hcen` also uses:

* **the family class** `e9EllYE … W Z`: lane (b)'s `katoFamClassDy` at `D = famRad fam`, `ψo = famPsiO`,
  `ψG = famPsiG`, `ψ₂ = famPsi2` (lane (b)'s standard `Ψ`, `familyChar_famFac`), transported by `katoNATHCast` along
  `e9Ell_hχeq : χo · χ_{ψ₂} = D.χ₀ ∘ resKS` to the characters of lane (e)'s `e9EllFamLink`;
* `w := e9BLamFam … (e9EllFamLink …) … (e9EllYE …)`, `FΛ := single 0 (F₂ · F_bad)`, `bΛ := e9BLam … FΛ` (lane (b));
* `aK` (`e9EllAK`, the `towSpec`-images of the KC4a transport, a compatible family in `e9LocDom1`), `wK`, `ha`
  (lane (d)'s `e9FamTransport_towSpec_ext`), `y` (KC2's `x`-constituent), `hy` (lane (d)'s `e9FamSpec_entry` through
  the casts), `hb₀` (`e9LocF_apply`, `e9LocKerLim_bc`, lane (c)'s `kerFam_levelX_posToCoh`, `e9BLamFam_spec`), `hKC2`
  (`katoK16Ell_KC2` at `c = toR FΛ · 2`, with lane (b)'s `famKC_h1` / `famKC_h2`, `famRad_eq_katoEllF`,
  `ellψ₂_eq_famPsi2`) and `hF` (`e9Ell_hF`).

**`e9Ell_hloc_discharged`** (PROVED) is then ELLIOT's `hloc` clause for
`Pm = Mo.posModel … (realA hR Mo) (e9BLam … (e9EllYE …) FΛ)`, from the `E_ℓ` data and leaves only.
For `hcen`, `e9EllFamLinkFac` (lane (e)'s link with its characters changed along `e9Ell_hχeq`) and
**`e9KC4aZ_famFac`** identify the transport of `katoFamClassDy` at that link with the transport of `e9EllYE`.
-/

noncomputable section

namespace ZInQ.Manuscript.RC.Even.AppE

open CategoryTheory Limits Abelian ZInQ.Contrib.EtaleFieldGalois ZInQ.Contrib.HochschildSerre
  ZInQ.Contrib.GaloisPT ZInQ.Manuscript.RC.KatoSupport ZInQ.Contrib.EtaleGaloisComparison
  ZInQ.Contrib.MilneII29Printed ZInQ.Contrib.KatoGaloisCoinduction ZInQ.Contrib.K16CoeffSheaf
  ZInQ.Manuscript.RC.IwasawaLimit ZInQ.Contrib.K16KatoModular

attribute [local instance] KatoNewformRep.acg KatoNewformRep.modQ KatoNewformRep.modZ KatoNewformRep.tower
  KatoNewformRep.fin

section Cast

variable {M : ℕ} [NeZero M] {nb : ℕ} {E' : WeierstrassCurve ℚ} [E'.IsElliptic]

/-- **Transport of a family class along an equality of base characters** (a definition). -/
def katoNATHCast {χ₁ χ₂ : Gal(katoGTOmega/ℚ) →* ℤˣ} {ψ : Gal(katoGTOmega/ℚ) →* Multiplicative (Fin nb → ZMod 2)}
    {hc₁ : KatoContinuous (famTate nb E') (famRep χ₁ ψ)} {hc₂ : KatoContinuous (famTate nb E') (famRep χ₂ ψ)}
    (h : χ₁ = χ₂) (z : katoNATH M (famTate nb E') (famRep χ₁ ψ) hc₁ 1) :
    katoNATH M (famTate nb E') (famRep χ₂ ψ) hc₂ 1 := by
  subst h
  exact z

omit [E'.IsElliptic] in
/-- The transport back (PROVED). -/
theorem katoNATHCast_symm {χ₁ χ₂ : Gal(katoGTOmega/ℚ) →* ℤˣ}
    {ψ : Gal(katoGTOmega/ℚ) →* Multiplicative (Fin nb → ZMod 2)}
    {hc₁ : KatoContinuous (famTate nb E') (famRep χ₁ ψ)} {hc₂ : KatoContinuous (famTate nb E') (famRep χ₂ ψ)}
    (h : χ₁ = χ₂) (z : katoNATH M (famTate nb E') (famRep χ₁ ψ) hc₁ 1) :
    katoNATHCast (hc₂ := hc₁) h.symm (katoNATHCast (hc₂ := hc₂) h z) = z := by
  subst h
  rfl

/-- **The `ε`-constituent of a family class, read at a character `χ`** (a definition): the specialization
`katoNATHMap (famSpec ε)`, Kato's tower isomorphism and the character cast. -/
abbrev famXCon {χ₀ : Gal(katoGTOmega/ℚ) →* ℤˣ} {ψ : Gal(katoGTOmega/ℚ) →* Multiplicative (Fin nb → ZMod 2)}
    {hc : KatoContinuous (famTate nb E') (famRep χ₀ ψ)} (ε : Multiplicative (Fin nb → ZMod 2) →* ℤˣ)
    (hχε : IsOpen ((χ₀ * ε.comp ψ).ker : Set Gal(katoGTOmega/ℚ))) {χ : Gal(katoGTOmega/ℚ) →* ℤˣ}
    {hχ : IsOpen (χ.ker : Set Gal(katoGTOmega/ℚ))} (h : χ₀ * ε.comp ψ = χ)
    (z : katoNATH M (famTate nb E') (famRep χ₀ ψ) hc 1) : katoNAH M E' χ hχ 1 :=
  katoNAHCast h ((katoTwTowerIso M _ hχε).hom.hom
    (katoNATHMap M hc (katoRTTwistRep_cont _ hχε) (famSpec_equivariant ε χ₀ ψ) 1 z))

/-- **The constituent does not see the cast of the base character** (PROVED). -/
theorem famXCon_cast {χ₁ χ₂ : Gal(katoGTOmega/ℚ) →* ℤˣ} (h : χ₁ = χ₂)
    {ψ : Gal(katoGTOmega/ℚ) →* Multiplicative (Fin nb → ZMod 2)}
    {hc₁ : KatoContinuous (famTate nb E') (famRep χ₁ ψ)} {hc₂ : KatoContinuous (famTate nb E') (famRep χ₂ ψ)}
    (ε : Multiplicative (Fin nb → ZMod 2) →* ℤˣ)
    (hχε₁ : IsOpen ((χ₁ * ε.comp ψ).ker : Set Gal(katoGTOmega/ℚ)))
    (hχε₂ : IsOpen ((χ₂ * ε.comp ψ).ker : Set Gal(katoGTOmega/ℚ))) {χ : Gal(katoGTOmega/ℚ) →* ℤˣ}
    {hχ : IsOpen (χ.ker : Set Gal(katoGTOmega/ℚ))} (h₁ : χ₁ * ε.comp ψ = χ) (h₂ : χ₂ * ε.comp ψ = χ)
    (z : katoNATH M (famTate nb E') (famRep χ₁ ψ) hc₁ 1) :
    famXCon (hc := hc₂) ε hχε₂ (hχ := hχ) h₂ (katoNATHCast h z) = famXCon (hc := hc₁) ε hχε₁ (hχ := hχ) h₁ z := by
  subst h
  rfl

/-- **The dyadic-twisted family class only depends on `ψ₂`** (PROVED). -/
theorem katoFamClassDy_psi2 {W : KatoNewformRep E'} (Z : KatoZetaData W M) (D : ℕ+) (ψo : (ZMod D)ˣ →* ℤˣ)
    (ψG : (ZMod D)ˣ →* Multiplicative (Fin nb → ZMod 2)) (χo : Gal(katoGTOmega/ℚ) →* ℤˣ)
    (hχo : IsOpen (χo.ker : Set Gal(katoGTOmega/ℚ))) (ψ : Gal(katoGTOmega/ℚ) →* Multiplicative (Fin nb → ZMod 2))
    (hψ : IsOpen (ψ.ker : Set Gal(katoGTOmega/ℚ))) (hfo : ∀ σ, χo σ = ψo (katoCycD D σ))
    (hfG : ∀ σ, ψ σ = ψG (katoCycD D σ)) {ψ₂ ψ₂' : FullGroup 1 →* ℤˣ} (h : ψ₂ = ψ₂')
    (hχ : IsOpen ((χo * katoDyChar ψ₂).ker : Set Gal(katoGTOmega/ℚ)))
    (hχ' : IsOpen ((χo * katoDyChar ψ₂').ker : Set Gal(katoGTOmega/ℚ))) :
    katoFamClassDy Z D ψo ψG χo hχo ψ hψ hfo hfG ψ₂' hχ' =
      katoNATHCast (congrArg (fun φ => χo * katoDyChar φ) h)
        (katoFamClassDy Z D ψo ψG χo hχo ψ hψ hfo hfG ψ₂ hχ) := by
  subst h
  rfl

end Cast

section Link

attribute [local instance] PosTowerData.instAddCommGroup PosTowerData.instModule PosTowerData.instTopologicalSpace
  PosTowerData.instDiscreteTopology PosTowerData.instDistribMulAction PosTowerData.instSMulCommClass
  PosTowerData.instContinuousSMul PosTowerData.instFinite TwTensor.instAddCommGroup TwTensor.instModule
  TwTensor.instModuleRight TwTensor.instTopologicalSpace TwTensor.instDiscreteTopology
  TwTensor.instContinuousSMulRight TwTensor.instFinite TwTensor.instDistribMulAction TwTensor.instSMulCommClass
  fact_one_lt_two_pow towRTop discreteTopology_towR finite_cycLevel finite_towR isLocalRing_towR

variable {M nb : ℕ} [NeZero M] {D : PosTowerData (k16S M) nb} {E : WeierstrassCurve ℚ} [E.IsElliptic]

/-- **A family link with its base character changed along an equality** (a definition). -/
def E9FamLink.withChar {χ₁ χ₂ : Gal(katoGTOmega/ℚ) →* ℤˣ}
    {ψ : Gal(katoGTOmega/ℚ) →* Multiplicative (Fin nb → ZMod 2)} (F : E9FamLink D E χ₁ ψ) (h : χ₁ = χ₂) :
    E9FamLink D E χ₂ ψ :=
  h ▸ F

/-- **The KC4a transport is invariant under the character change** (PROVED). -/
theorem e9KC4aZ_withChar {χ₁ χ₂ : Gal(katoGTOmega/ℚ) →* ℤˣ} (h : χ₁ = χ₂)
    (hχ₁ : IsOpen (χ₁.ker : Set Gal(katoGTOmega/ℚ))) (hχ₂ : IsOpen (χ₂.ker : Set Gal(katoGTOmega/ℚ)))
    {ψ : Gal(katoGTOmega/ℚ) →* Multiplicative (Fin nb → ZMod 2)} (hψ : IsOpen (ψ.ker : Set Gal(katoGTOmega/ℚ)))
    (F : E9FamLink D E χ₁ ψ)
    (hB : ∀ N : DiscreteModCat (GS (k16S M)), EtaleGaloisCqBij M (etaleGaloisExactE M) N 1)
    (z : katoNATH M (famTate nb E) (famRep χ₁ ψ) (famRep_cont χ₁ hχ₁ ψ hψ) 1) (k : ℕ) :
    e9KC4aZ hχ₂ hψ (F.withChar h) hB (katoNATHCast h z) k = e9KC4aZ hχ₁ hψ F hB z k := by
  subst h
  rfl

/-- **The KC4a transport in `Ext¹` is compatible along `towMu`** (PROVED: `e9ContSeq`'s compatibility). -/
theorem e9KC4aZ_ext_compat {χ₀ : Gal(katoGTOmega/ℚ) →* ℤˣ} (hχ₀ : IsOpen (χ₀.ker : Set Gal(katoGTOmega/ℚ)))
    {ψ : Gal(katoGTOmega/ℚ) →* Multiplicative (Fin nb → ZMod 2)} (hψ : IsOpen (ψ.ker : Set Gal(katoGTOmega/ℚ)))
    (F : E9FamLink D E χ₀ ψ)
    (hB : ∀ N : DiscreteModCat (GS (k16S M)), EtaleGaloisCqBij M (etaleGaloisExactE M) N 1)
    (y : katoNATH M (famTate nb E) (famRep χ₀ ψ) (famRep_cont χ₀ hχ₀ ψ hψ) 1) (k : ℕ) :
    ((e9ExtCont (towMDisc D (k + 1))).symm (e9KC4aZ hχ₀ hψ F hB y (k + 1))).comp (Ext.mk₀ (towMuDisc D k))
        (add_zero 1) =
      (e9ExtCont (towMDisc D k)).symm (e9KC4aZ hχ₀ hψ F hB y k) :=
  (e9ExtCont_symm_map (towMuDisc D k) _).symm.trans (congrArg (e9ExtCont (towMDisc D k)).symm
    ((e9FamTransport χ₀ hχ₀ ψ hψ M hB (e9ModelDesc F hχ₀ hψ) (e9ModelDescHom F hχ₀ hψ)
      (B := towMDisc D) (towMuDisc D) (e9CoeffMap F) (e9ModelDescHom_coeff F hχ₀ hψ) y).2 k))

omit [NeZero M] [E.IsElliptic] in
/-- **The `x`-specialization commutes with the transitions** (PROVED: `towSpec_towMu`). -/
theorem towSpecMap_towMxMuDisc (x : Fin nb → ZMod 2) (k : ℕ) :
    towSpecMap D x (k + 1) ≫ towMxMuDisc D x k = towMuDisc D k ≫ towSpecMap D x k := by
  apply ObjectProperty.hom_ext
  apply Action.Hom.ext
  ext m
  exact (RealX2.towSpec_towMu D x k m).symm

end Link

section Ell

open ZInQ.Manuscript.RC.Even.Assembled ZInQ.Contrib.CloudB3RC53 ZInQ.Contrib.K16KatoTwist
  ZInQ.Contrib.K16LocalCone

attribute [local instance] katoK16EllM_neZero katoK16Ell_isElliptic katoELAtPrimeAlgebra e9LevAddCommGroup
  e9ActModule

attribute [local instance] PosTowerData.instAddCommGroup PosTowerData.instModule PosTowerData.instTopologicalSpace
  PosTowerData.instDiscreteTopology PosTowerData.instDistribMulAction PosTowerData.instSMulCommClass
  PosTowerData.instContinuousSMul PosTowerData.instFinite TwTensor.instAddCommGroup TwTensor.instModule
  TwTensor.instModuleRight TwTensor.instTopologicalSpace TwTensor.instDiscreteTopology
  TwTensor.instContinuousSMulRight TwTensor.instFinite TwTensor.instDistribMulAction TwTensor.instSMulCommClass
  fact_one_lt_two_pow towRTop discreteTopology_towR finite_cycLevel finite_towR isLocalRing_towR
  continuousSMul_towM

variable {N₀ : ℕ} (ℓ : ℕ) [NeZero ℓ] (fam : BinaryFamily N₀)
  (hM : MilneEC2Prop81C (Ecurve ℓ) (k16S (ellFamilyM ℓ fam))) (Wm : WeierstrassCurve ℤ)
  (hW : Wm.map (Int.castRingHom ℚ) = Ecurve ℓ)
  (hgood : ∀ p : ℕ, p.Prime → p ∉ k16S (ellFamilyM ℓ fam) → padicValRat p (Ecurve ℓ).Δ = 0)

/-- The base character of lane (e)'s family link, `χ₀ = D.χ₀ ∘ resKS`, has open kernel (PROVED). -/
theorem e9Ell_hχ₀ : IsOpen (((ellTowerData ℓ fam (NeZero.ne ℓ) hM Wm hW hgood).χ₀.comp
    (resKS (k16S (ellFamilyM ℓ fam)))).ker : Set Gal(katoGTOmega/ℚ)) :=
  e9F_isOpen_ker_units _ ((ellTowerData ℓ fam (NeZero.ne ℓ) hM Wm hW hgood).χ₀_cont.comp (continuous_resKS _))

/-- The family map `ψ = D.ψ ∘ resKS` has open kernel (PROVED). -/
theorem e9Ell_hψ : IsOpen (((ellTowerData ℓ fam (NeZero.ne ℓ) hM Wm hW hgood).ψ.comp
    (resKS (k16S (ellFamilyM ℓ fam)))).ker : Set Gal(katoGTOmega/ℚ)) :=
  e9F_isOpen_ker_of_discrete _ ((ellTowerData ℓ fam (NeZero.ne ℓ) hM Wm hW hgood).ψ_cont.comp (continuous_resKS _))

/-- **Lane (c)'s `familyChar_eq` in lane (b)'s form `hψ`** (PROVED). -/
theorem e9Ell_famψ (x : Fin fam.b → ZMod 2) (σ : Gal(katoGTOmega/ℚ)) :
    familyChar katoGTOmega fam x σ = familyChar katoGTOmega fam 0 σ *
      (-1 : ℤˣ) ^ (x ⬝ᵥ Multiplicative.toAdd (((ellTowerData ℓ fam (NeZero.ne ℓ) hM Wm hW hgood).ψ.comp
        (resKS (k16S (ellFamilyM ℓ fam)))) σ)).val := by
  have hx := familyChar_eq fam (ker_resKS_le_familyChar_k16S fam (NeZero.ne ℓ)) x σ
  have h0 := familyChar_eq fam (ker_resKS_le_familyChar_k16S fam (NeZero.ne ℓ)) 0 σ
  rw [zero_dotProduct, ZMod.val_zero, pow_zero, mul_one] at h0
  exact hx.trans (congrArg (· * _) h0.symm)

/-- The odd part of the family's base character, at the level `famRad fam` (a definition). -/
abbrev e9EllChiO : Gal(katoGTOmega/ℚ) →* ℤˣ := (famPsiO fam).comp (katoCycD (famRad fam : ℕ))

/-- Its kernel is open (PROVED). -/
theorem e9Ell_hχoFam : IsOpen ((e9EllChiO fam).ker : Set Gal(katoGTOmega/ℚ)) :=
  Subgroup.isOpen_mono (fun σ hσ => by
    rw [MonoidHom.mem_ker] at hσ ⊢
    rw [MonoidHom.comp_apply, hσ, map_one]) (isOpen_ker_katoCycD _)

/-- **The shared base character** (PROVED): `χo · χ_{famPsi2} = D.χ₀ ∘ resKS` (lane (b)'s
`familyChar_zero_fac`, lane (c)'s `ellChi0_resKS`). -/
theorem e9Ell_hχeq : e9EllChiO fam * katoDyChar (famPsi2 fam) =
    (ellTowerData ℓ fam (NeZero.ne ℓ) hM Wm hW hgood).χ₀.comp (resKS (k16S (ellFamilyM ℓ fam))) :=
  MonoidHom.ext fun σ => (familyChar_zero_fac fam σ).symm.trans
    (ellChi0_resKS fam (ker_resKS_le_familyChar_k16S fam (NeZero.ne ℓ)) σ).symm

/-- The family's base character `familyChar 0` is `χo · χ_{famPsi2}` (PROVED: lane (b)'s `familyChar_zero_fac`). -/
theorem e9EllChiO_dy : e9EllChiO fam * katoDyChar (famPsi2 fam) = familyChar katoGTOmega fam 0 :=
  MonoidHom.ext fun σ => (familyChar_zero_fac fam σ).symm

/-- The shared base character has open kernel (PROVED). -/
theorem e9Ell_hχ : IsOpen ((e9EllChiO fam * katoDyChar (famPsi2 fam)).ker : Set Gal(katoGTOmega/ℚ)) := by
  rw [e9EllChiO_dy fam]
  exact isOpen_ker_familyChar _ fam 0

/-- **The family class at the standard `Ψ`** (a definition): lane (b)'s `katoFamClassDy` at `famRad`, `famPsiO`,
`famPsiG`, `famPsi2`. -/
def e9EllFamClass (W : KatoNewformRep (Ecurve ℓ)) (Z : KatoZetaData W (ellFamilyM ℓ fam)) :
    katoNATH (ellFamilyM ℓ fam) (famTate fam.b (Ecurve ℓ))
      (famRep (e9EllChiO fam * katoDyChar (famPsi2 fam))
        ((ellTowerData ℓ fam (NeZero.ne ℓ) hM Wm hW hgood).ψ.comp (resKS (k16S (ellFamilyM ℓ fam)))))
      (famRep_cont _ (e9Ell_hχ fam) _ (e9Ell_hψ ℓ fam hM Wm hW hgood)) 1 :=
  katoFamClassDy Z (famRad fam) (famPsiO fam) (famPsiG fam _ (e9Ell_famψ ℓ fam hM Wm hW hgood)) (e9EllChiO fam)
    (e9Ell_hχoFam fam) _ (e9Ell_hψ ℓ fam hM Wm hW hgood) (fun _ => rfl)
    (famPsiG_spec fam _ (e9Ell_famψ ℓ fam hM Wm hW hgood)) (famPsi2 fam) (e9Ell_hχ fam)

/-- **The shared family class** `yE` (a definition), at the characters of lane (e)'s `e9EllFamLink`. -/
def e9EllYE (W : KatoNewformRep (Ecurve ℓ)) (Z : KatoZetaData W (ellFamilyM ℓ fam)) :
    katoNATH (ellFamilyM ℓ fam) (famTate fam.b (Ecurve ℓ))
      (famRep ((ellTowerData ℓ fam (NeZero.ne ℓ) hM Wm hW hgood).χ₀.comp (resKS (k16S (ellFamilyM ℓ fam))))
        ((ellTowerData ℓ fam (NeZero.ne ℓ) hM Wm hW hgood).ψ.comp (resKS (k16S (ellFamilyM ℓ fam)))))
      (e9Ell_hc ℓ fam (NeZero.ne ℓ) hM Wm hW hgood) 1 :=
  katoNATHCast (e9Ell_hχeq ℓ fam hM Wm hW hgood) (e9EllFamClass ℓ fam hM Wm hW hgood W Z)

/-- **Lane (e)'s family link at the characters of `katoFamClassDy`** (a definition), for `hcen`. -/
def e9EllFamLinkFac : E9FamLink (ellTowerData ℓ fam (NeZero.ne ℓ) hM Wm hW hgood) (Ecurve ℓ)
    (e9EllChiO fam * katoDyChar (famPsi2 fam))
    ((ellTowerData ℓ fam (NeZero.ne ℓ) hM Wm hW hgood).ψ.comp (resKS (k16S (ellFamilyM ℓ fam)))) :=
  (e9EllFamLink ℓ fam (NeZero.ne ℓ) hM Wm hW hgood).withChar (e9Ell_hχeq ℓ fam hM Wm hW hgood).symm

/-- **Coherence for `hcen`** (PROVED): the KC4a transport of `katoFamClassDy` at `e9EllFamLinkFac` is the transport of
the shared class `e9EllYE` at `e9EllFamLink`. -/
theorem e9KC4aZ_famFac (W : KatoNewformRep (Ecurve ℓ)) (Z : KatoZetaData W (ellFamilyM ℓ fam))
    (hB : ∀ N : DiscreteModCat (GS (k16S (ellFamilyM ℓ fam))),
      EtaleGaloisCqBij (ellFamilyM ℓ fam) (etaleGaloisExactE (ellFamilyM ℓ fam)) N 1) (k : ℕ) :
    e9KC4aZ (e9Ell_hχ fam) (e9Ell_hψ ℓ fam hM Wm hW hgood)
        (e9EllFamLinkFac ℓ fam hM Wm hW hgood) hB (e9EllFamClass ℓ fam hM Wm hW hgood W Z) k =
      e9KC4aZ (e9Ell_hχ₀ ℓ fam hM Wm hW hgood) (e9Ell_hψ ℓ fam hM Wm hW hgood)
        (e9EllFamLink ℓ fam (NeZero.ne ℓ) hM Wm hW hgood) hB (e9EllYE ℓ fam hM Wm hW hgood W Z) k := by
  rw [← e9KC4aZ_withChar (e9Ell_hχeq ℓ fam hM Wm hW hgood).symm (e9Ell_hχ₀ ℓ fam hM Wm hW hgood)
    (e9Ell_hχ fam) (e9Ell_hψ ℓ fam hM Wm hW hgood)
    (e9EllFamLink ℓ fam (NeZero.ne ℓ) hM Wm hW hgood) hB (e9EllYE ℓ fam hM Wm hW hgood W Z) k]
  unfold e9EllYE
  rw [katoNATHCast_symm]
  rfl

/-- **The level classes of `aK`** (a definition): the `x`-specialization of the KC4a transport of `yE`, in `Ext¹`. -/
def e9EllAKLev (W : KatoNewformRep (Ecurve ℓ)) (Z : KatoZetaData W (ellFamilyM ℓ fam))
    (hB1 : ∀ N : DiscreteModCat (GS (k16S (ellFamilyM ℓ fam))),
      EtaleGaloisCqBij (ellFamilyM ℓ fam) (etaleGaloisExactE (ellFamilyM ℓ fam)) N 1)
    (x : Fin fam.b → ZMod 2) (k : ℕ) :
    Ext (trivialZS (GS (k16S (ellFamilyM ℓ fam)))) (towMxDisc (ellTowerData ℓ fam (NeZero.ne ℓ) hM Wm hW hgood) x k) 1 :=
  ((e9ExtCont (towMDisc (ellTowerData ℓ fam (NeZero.ne ℓ) hM Wm hW hgood) k)).symm
    (e9KC4aZ (e9Ell_hχ₀ ℓ fam hM Wm hW hgood) (e9Ell_hψ ℓ fam hM Wm hW hgood)
      (e9EllFamLink ℓ fam (NeZero.ne ℓ) hM Wm hW hgood) hB1 (e9EllYE ℓ fam hM Wm hW hgood W Z) k)).comp
    (Ext.mk₀ (towSpecMap (ellTowerData ℓ fam (NeZero.ne ℓ) hM Wm hW hgood) x k)) (add_zero 1)

/-- The level classes are compatible along the transitions (PROVED). -/
theorem e9EllAKLev_trans (W : KatoNewformRep (Ecurve ℓ)) (Z : KatoZetaData W (ellFamilyM ℓ fam))
    (hB1 : ∀ N : DiscreteModCat (GS (k16S (ellFamilyM ℓ fam))),
      EtaleGaloisCqBij (ellFamilyM ℓ fam) (etaleGaloisExactE (ellFamilyM ℓ fam)) N 1)
    (x : Fin fam.b → ZMod 2) (k : ℕ) :
    (e9EllAKLev ℓ fam hM Wm hW hgood W Z hB1 x (k + 1)).comp
        (Ext.mk₀ (towMxMuDisc (ellTowerData ℓ fam (NeZero.ne ℓ) hM Wm hW hgood) x k)) (add_zero 1) =
      e9EllAKLev ℓ fam hM Wm hW hgood W Z hB1 x k := by
  unfold e9EllAKLev
  refine (Ext.comp_assoc_of_third_deg_zero _ _ _ _).trans ?_
  refine (congrArg (fun z => Ext.comp _ z (add_zero 1)) (Ext.mk₀_comp_mk₀ _ _)).trans ?_
  refine (congrArg (fun f => Ext.comp _ (Ext.mk₀ f) (add_zero 1))
    (towSpecMap_towMxMuDisc (D := ellTowerData ℓ fam (NeZero.ne ℓ) hM Wm hW hgood) x k)).trans ?_
  refine (congrArg (fun z => Ext.comp _ z (add_zero 1)) (Ext.mk₀_comp_mk₀ _ _).symm).trans ?_
  refine (Ext.comp_assoc_of_third_deg_zero _ _ _ _).symm.trans ?_
  exact congrArg (fun z => Ext.comp z _ (add_zero 1))
    (e9KC4aZ_ext_compat (e9Ell_hχ₀ ℓ fam hM Wm hW hgood) (e9Ell_hψ ℓ fam hM Wm hW hgood)
      (e9EllFamLink ℓ fam (NeZero.ne ℓ) hM Wm hW hgood) hB1 (e9EllYE ℓ fam hM Wm hW hgood W Z) k)

-- The defeq of the level type with `e9LimMod`'s carrier needs depth > 512 (as for `e9LocF`; 600 suffices).
set_option maxRecDepth 600 in
/-- **`aK x`** (a definition): the compatible family `e9EllAKLev` in `e9LocDom1`. -/
def e9EllAK (W : KatoNewformRep (Ecurve ℓ)) (Z : KatoZetaData W (ellFamilyM ℓ fam))
    (hB1 : ∀ N : DiscreteModCat (GS (k16S (ellFamilyM ℓ fam))),
      EtaleGaloisCqBij (ellFamilyM ℓ fam) (etaleGaloisExactE (ellFamilyM ℓ fam)) N 1)
    (x : Fin fam.b → ZMod 2) : e9LocDom1 ℓ fam x (e9EllXLink ℓ fam (NeZero.ne ℓ) hM Wm hW hgood x) :=
  ⟨fun k => e9EllAKLev ℓ fam hM Wm hW hgood W Z hB1 x k,
    (mem_seqLim _).mpr fun k => e9EllAKLev_trans ℓ fam hM Wm hW hgood W Z hB1 x k⟩

-- The statement compares `e9LocDom1`'s levels with `Ext¹(ℤ, towMxDisc …)` (1000 fails, 2000 passes).
set_option maxRecDepth 2000 in
/-- **`ha`** (PROVED): the levels of `aK` are lane (a)'s chain classes of `wK` (lane (d)'s
`e9FamTransport_towSpec_ext`). -/
theorem e9EllAK_ha (W : KatoNewformRep (Ecurve ℓ)) (Z : KatoZetaData W (ellFamilyM ℓ fam))
    (hB1 : ∀ N : DiscreteModCat (GS (k16S (ellFamilyM ℓ fam))),
      EtaleGaloisCqBij (ellFamilyM ℓ fam) (etaleGaloisExactE (ellFamilyM ℓ fam)) N 1)
    (x : Fin fam.b → ZMod 2) (k : ℕ) :
    (e9EllAK ℓ fam hM Wm hW hgood W Z hB1 x).1 k =
      e9ChainLev x (e9Ell_hc ℓ fam (NeZero.ne ℓ) hM Wm hW hgood) (e9EllFamLink ℓ fam (NeZero.ne ℓ) hM Wm hW hgood)
        hB1 k ((e9EllYE ℓ fam hM Wm hW hgood W Z : katoKOH (ellFamilyM ℓ fam) 1
          (katoNATA (famTate fam.b (Ecurve ℓ)) _ (e9Ell_hc ℓ fam (NeZero.ne ℓ) hM Wm hW hgood))
          (katoNATτ (famTate fam.b (Ecurve ℓ)) _ (e9Ell_hc ℓ fam (NeZero.ne ℓ) hM Wm hW hgood))).1 (k + 1) (k + 1)) :=
  e9FamTransport_towSpec_ext (e9Ell_hχ₀ ℓ fam hM Wm hW hgood) (e9Ell_hψ ℓ fam hM Wm hW hgood)
    (e9EllFamLink ℓ fam (NeZero.ne ℓ) hM Wm hW hgood) hB1 x (e9EllYE ℓ fam hM Wm hW hgood W Z) k

/-- KC2's family class at `ψ₂ = ellψ₂ fam x` has open kernel (PROVED: lane (b)'s `ellψ₂_eq_famPsi2`). -/
theorem e9Ell_hχx (x : Fin fam.b → ZMod 2) :
    IsOpen ((e9EllChiO fam * katoDyChar (ellψ₂ fam x)).ker : Set Gal(katoGTOmega/ℚ)) := by
  rw [ellψ₂_eq_famPsi2 fam x]
  exact e9Ell_hχ fam

/-- KC2's specialized character has open kernel (PROVED: lane (b)'s `famKC_h2`). -/
theorem e9Ell_hχεx (x : Fin fam.b → ZMod 2) :
    IsOpen ((e9EllChiO fam * katoDyChar (ellψ₂ fam x) * (famEpsX fam x).comp
      ((ellTowerData ℓ fam (NeZero.ne ℓ) hM Wm hW hgood).ψ.comp (resKS (k16S (ellFamilyM ℓ fam))))).ker :
        Set Gal(katoGTOmega/ℚ)) := by
  rw [famKC_h2 fam _ (e9Ell_famψ ℓ fam hM Wm hW hgood) x]
  exact isOpen_ker_familyChar _ fam x

/-- **`y x`, KC2's `x`-constituent** (a definition): the `ε_x`-constituent of `katoFamClassDy` at KC2's
`ψ₂ = ellψ₂ fam x`, read at `familyChar x`. -/
def e9EllY (W : KatoNewformRep (Ecurve ℓ)) (Z : KatoZetaData W (ellFamilyM ℓ fam)) (x : Fin fam.b → ZMod 2) :
    katoNAH (ellFamilyM ℓ fam) (Ecurve ℓ) (familyChar Qb fam x) (isOpen_ker_familyChar Qb fam x) 1 :=
  famXCon (famEpsX fam x) (e9Ell_hχεx ℓ fam hM Wm hW hgood x)
    (famKC_h2 fam _ (e9Ell_famψ ℓ fam hM Wm hW hgood) x)
    (katoFamClassDy Z (famRad fam) (famPsiO fam) (famPsiG fam _ (e9Ell_famψ ℓ fam hM Wm hW hgood)) (e9EllChiO fam)
      (e9Ell_hχoFam fam) _ (e9Ell_hψ ℓ fam hM Wm hW hgood) (fun _ => rfl)
      (famPsiG_spec fam _ (e9Ell_famψ ℓ fam hM Wm hW hgood)) (ellψ₂ fam x) (e9Ell_hχx fam x))

/-- `χo · χ_{famPsi2} · ε_x ∘ ψ = familyChar x` (PROVED: lane (b)'s `famKC_h2`, `ellψ₂_eq_famPsi2`). -/
theorem e9Ell_h2P (x : Fin fam.b → ZMod 2) :
    e9EllChiO fam * katoDyChar (famPsi2 fam) * (famEpsX fam x).comp
      ((ellTowerData ℓ fam (NeZero.ne ℓ) hM Wm hW hgood).ψ.comp (resKS (k16S (ellFamilyM ℓ fam)))) =
        familyChar katoGTOmega fam x := by
  rw [← ellψ₂_eq_famPsi2 fam x]
  exact famKC_h2 fam _ (e9Ell_famψ ℓ fam hM Wm hW hgood) x

theorem e9Ell_hχεP (x : Fin fam.b → ZMod 2) :
    IsOpen ((e9EllChiO fam * katoDyChar (famPsi2 fam) * (famEpsX fam x).comp
      ((ellTowerData ℓ fam (NeZero.ne ℓ) hM Wm hW hgood).ψ.comp (resKS (k16S (ellFamilyM ℓ fam))))).ker :
        Set Gal(katoGTOmega/ℚ)) := by
  rw [e9Ell_h2P ℓ fam hM Wm hW hgood x]
  exact isOpen_ker_familyChar _ fam x

/-- **KC2's `x`-constituent is the `x`-constituent of the shared class** (PROVED: the casts are invisible). -/
theorem e9EllY_eq (W : KatoNewformRep (Ecurve ℓ)) (Z : KatoZetaData W (ellFamilyM ℓ fam)) (x : Fin fam.b → ZMod 2) :
    e9EllY ℓ fam hM Wm hW hgood W Z x =
      famXCon (hc := e9Ell_hc ℓ fam (NeZero.ne ℓ) hM Wm hW hgood) (famEpsX fam x)
        (e9Ell_hχoF ℓ fam (NeZero.ne ℓ) hM Wm hW hgood x) (hχ := isOpen_ker_familyChar Qb fam x)
        (e9EllChiF_eq ℓ fam (NeZero.ne ℓ) hM Wm hW hgood x) (e9EllYE ℓ fam hM Wm hW hgood W Z) := by
  have h1 := katoFamClassDy_psi2 Z (famRad fam) (famPsiO fam) (famPsiG fam _ (e9Ell_famψ ℓ fam hM Wm hW hgood))
    (e9EllChiO fam) (e9Ell_hχoFam fam) _ (e9Ell_hψ ℓ fam hM Wm hW hgood) (fun _ => rfl)
    (famPsiG_spec fam _ (e9Ell_famψ ℓ fam hM Wm hW hgood)) (ellψ₂_eq_famPsi2 fam x).symm (e9Ell_hχ fam)
    (e9Ell_hχx fam x)
  refine (congrArg (famXCon (famEpsX fam x) (e9Ell_hχεx ℓ fam hM Wm hW hgood x)
    (famKC_h2 fam _ (e9Ell_famψ ℓ fam hM Wm hW hgood) x)) h1).trans ?_
  refine (famXCon_cast _ _ (e9Ell_hχεP ℓ fam hM Wm hW hgood x) _ (e9Ell_h2P ℓ fam hM Wm hW hgood x) _ _).trans ?_
  exact (famXCon_cast (e9Ell_hχeq ℓ fam hM Wm hW hgood) _ (e9Ell_hχεP ℓ fam hM Wm hW hgood x) _
    (e9Ell_h2P ℓ fam hM Wm hW hgood x) _ _).symm

/-- **`hy`** (PROVED): the `(k+1, k+1)` entries of `y x` are the `e9FamSpecAOf`-specializations of `wK k` (lane (d)'s
`e9FamSpec_entry`). -/
theorem e9Ell_hy (W : KatoNewformRep (Ecurve ℓ)) (Z : KatoZetaData W (ellFamilyM ℓ fam)) (x : Fin fam.b → ZMod 2)
    (k : ℕ) :
    ((katoNAHModAddEquiv (ellFamilyM ℓ fam) 1 (concτA (Ecurve ℓ) _ (isOpen_ker_familyChar Qb fam x))
        (katoGL_concA_tors (Ecurve ℓ) _ (isOpen_ker_familyChar Qb fam x))).symm
          (e9EllY ℓ fam hM Wm hW hgood W Z x)).1 (k + 1) (k + 1) =
      (katoKOKatoMap (ellFamilyM ℓ fam) 1 (k + 1) ((katoKOSheaf (ellFamilyM ℓ fam)).map
        (e9FamSpecAOf x (e9Ell_hc ℓ fam (NeZero.ne ℓ) hM Wm hW hgood)
          (e9EllChiF_eq ℓ fam (NeZero.ne ℓ) hM Wm hW hgood x).symm (isOpen_ker_familyChar Qb fam x) (k + 1)))).hom
        ((e9EllYE ℓ fam hM Wm hW hgood W Z : katoKOH (ellFamilyM ℓ fam) 1
          (katoNATA (famTate fam.b (Ecurve ℓ)) _ (e9Ell_hc ℓ fam (NeZero.ne ℓ) hM Wm hW hgood))
          (katoNATτ (famTate fam.b (Ecurve ℓ)) _ (e9Ell_hc ℓ fam (NeZero.ne ℓ) hM Wm hW hgood))).1 (k + 1) (k + 1)) := by
  rw [e9EllY_eq]
  exact e9FamSpec_entry x (e9Ell_hc ℓ fam (NeZero.ne ℓ) hM Wm hW hgood)
    (e9EllChiF_eq ℓ fam (NeZero.ne ℓ) hM Wm hW hgood x).symm (isOpen_ker_familyChar Qb fam x)
    (e9Ell_hχoF ℓ fam (NeZero.ne ℓ) hM Wm hW hgood x) (e9EllYE ℓ fam hM Wm hW hgood W Z) (k + 1) (k + 1)

/-- **`hKC2`** (PROVED): lane (b)'s KC2 (`katoK16Ell_KC2`) at `x`, with `c = toR F · 2`, the standard `Ψ`
(`D = famRad fam`, lane (b)'s `famRad_eq_katoEllF`, `famKC_h1`, `famKC_h2`) and `ε = famEpsX fam x`. -/
theorem e9Ell_hKC2 (W : KatoNewformRep (Ecurve ℓ)) (Z : KatoZetaData W (ellFamilyM ℓ fam)) (hP : KatoNorm812c Z)
    (hcd6 : Nat.Coprime (Z.c * Z.ds) (6 * W.N)) (hFcop : Nat.Coprime (familyF fam) (Z.c * Z.ds)) (hN0 : W.N ≠ 0)
    (hWN : ∀ p, p.Prime → p ∣ W.N → p ∣ 6 * ℓ) (hNpin : EllPinnedN ℓ N₀) (F : Outer.LamGroupRing fam.b)
    (x : Fin fam.b → ZMod 2) (𝔭 : Ideal lamHalf) [𝔭.IsPrime] :
    (katoK16EllConeData ℓ (NeZero.ne ℓ) fam x 𝔭).f₁
        ((Outer.lamGroupToAtPrime lamHalf Outer.coeLam_mem_lamHalf x 𝔭 F * 2) •
          katoConeClass (katoELConeMj ℓ (NeZero.ne ℓ) fam x 𝔭) (e9EllY ℓ fam hM Wm hW hgood W Z x)) =
      (katoK16EllConeData ℓ (NeZero.ne ℓ) fam x 𝔭).f₁
        ((Outer.lamGroupToAtPrime lamHalf Outer.coeLam_mem_lamHalf x 𝔭 F * 2 *
          ∏ q ∈ @Finset.filter (ellCone ℓ fam x 𝔭).ι (fun q => katoK16EllType ℓ fam x q = .inactiveGood)
            (fun _ => instDecidableEqOddPrimeType _ _) Finset.univ, katoK16EllE ℓ fam x 𝔭 q) •
          katoK16EllY 𝔭 W Z (ellψ fam x) (ellψ₂ fam x) (ellψ_spec fam x)) := by
  have hχoε : IsOpen ((e9EllChiO fam * (famEpsX fam x).comp
      ((ellTowerData ℓ fam (NeZero.ne ℓ) hM Wm hW hgood).ψ.comp (resKS (k16S (ellFamilyM ℓ fam))))).ker :
        Set Gal(katoGTOmega/ℚ)) := by
    rw [famKC_h1 fam _ (e9Ell_famψ ℓ fam hM Wm hW hgood) x]
    exact isOpen_ker_katoEllChiO fam x (ellψ fam x)
  exact katoK16Ell_KC2 𝔭 W Z (ellψ fam x) (ellψ₂ fam x) (ellψ_spec fam x) hP hcd6 hFcop hN0 hWN hNpin
    (famRad fam) (famRad_eq_katoEllF fam) (famPsiO fam) (famPsiG fam _ (e9Ell_famψ ℓ fam hM Wm hW hgood))
    (e9EllChiO fam) (e9Ell_hχoFam fam) _ (e9Ell_hψ ℓ fam hM Wm hW hgood) (fun _ => rfl)
    (famPsiG_spec fam _ (e9Ell_famψ ℓ fam hM Wm hW hgood)) (e9Ell_hχx fam x) (famEpsX fam x) hχoε
    (e9Ell_hχεx ℓ fam hM Wm hW hgood x)
    (fun σ => congrArg (fun g => famPsiO fam (katoCycD (famRad fam : ℕ) σ) * famEpsX fam x g)
      (famPsiG_spec fam _ (e9Ell_famψ ℓ fam hM Wm hW hgood) σ))
    (famKC_h1 fam _ (e9Ell_famψ ℓ fam hM Wm hW hgood) x) (famKC_h2 fam _ (e9Ell_famψ ℓ fam hM Wm hW hgood) x)
    (Outer.lamGroupToAtPrime lamHalf Outer.coeLam_mem_lamHalf x 𝔭 F * 2)

omit [NeZero ℓ] in
/-- **`hF`** (PROVED): `FΛ = single 0 (F₂ · F_bad)` evaluates at every `(x, 𝔭)` to `F₂ · F_bad`. -/
theorem e9Ell_hF (F₂ Fbad : PowerSeries ℤ_[2]) (x : Fin fam.b → ZMod 2) (𝔭 : Ideal lamHalf) [𝔭.IsPrime] :
    Outer.lamGroupToAtPrime lamHalf Outer.coeLam_mem_lamHalf x 𝔭 (AddMonoidAlgebra.single 0 (F₂ * Fbad)) =
      algebraMap lamHalf (Localization.AtPrime 𝔭) (lamOf F₂) *
        algebraMap lamHalf (Localization.AtPrime 𝔭) (lamOf Fbad) := by
  rw [← map_mul]
  unfold Outer.lamGroupToAtPrime
  rw [RingHom.comp_apply, RingHom.comp_apply]
  congr 1
  apply Subtype.ext
  change Outer.coeLam ((Outer.charEvalB (PowerSeries ℤ_[2]) x) (AddMonoidAlgebra.single 0 (F₂ * Fbad))) =
    Outer.coeLam F₂ * Outer.coeLam Fbad
  rw [Outer.charEvalB_single, ← map_mul]
  simp [chi]

-- The level of `e9LocF` is compared with `Ext¹(ℤ, towMxDisc …)` (deeper than the default 512; 1000 passes).
set_option maxRecDepth 1000 in
/-- **`hb₀` at level `k`** (PROVED): `e9LocF_apply`, the six-term `e9LocKerLim_bc`, lane (c)'s
`kerFam_levelX_posToCoh`, lane (b)'s `e9BLamFam_spec` (`posToCohomology (towLevelH1 w_k) = 2 • vZ k`). -/
theorem e9Ell_hb₀_level (Mo : TowerModel (ellTowerData ℓ fam (NeZero.ne ℓ) hM Wm hW hgood))
    (hN : NSW8610ii (k16S (ellFamilyM ℓ fam)))
    (hB1 : ∀ N : DiscreteModCat (GS (k16S (ellFamilyM ℓ fam))),
      EtaleGaloisCqBij (ellFamilyM ℓ fam) (etaleGaloisExactE (ellFamilyM ℓ fam)) N 1)
    [Fintype (HrealS (k16S (ellFamilyM ℓ fam)))] (hH : Fintype.card (HrealS (k16S (ellFamilyM ℓ fam))) = 2)
    (hfin : ∀ k, Finite ((posComplex (TauCeti.ofDiscreteModule ℤ (GS (k16S (ellFamilyM ℓ fam)))
      (towM (ellTowerData ℓ fam (NeZero.ne ℓ) hM Wm hW hgood) k)) (HrealS (k16S (ellFamilyM ℓ fam)))).homology
        ((1 : ℕ) : ℤ)))
    (W : KatoNewformRep (Ecurve ℓ)) (Z : KatoZetaData W (ellFamilyM ℓ fam)) (x : Fin fam.b → ZMod 2) (k : ℕ) :
    (e9LocF ℓ fam x Mo (e9EllXLink ℓ fam (NeZero.ne ℓ) hM Wm hW hgood x) hN (AppE.two_mem_ellS ℓ fam (NeZero.ne ℓ))
        (e9Hloc_smulCoeff ℓ fam x) ⟨_, towLamX_mem_ker Mo x (Mo.kerLimEquiv.symm
          (e9BLamFam (e9Ell_hχ₀ ℓ fam hM Wm hW hgood) (e9Ell_hψ ℓ fam hM Wm hW hgood)
            (e9EllFamLink ℓ fam (NeZero.ne ℓ) hM Wm hW hgood) hB1 Mo hH hfin
            (e9EllYE ℓ fam hM Wm hW hgood W Z)))⟩).1 k =
      (2 : ℤ) • e9EllAKLev ℓ fam hM Wm hW hgood W Z hB1 x k := by
  rw [e9LocF_apply, e9LocKerLim_bc, AddEquiv.apply_symm_apply, e9LocLev_eq, TowerModel.kerFam_levelX_posToCoh,
    e9BLamFam_spec, map_zsmul]
  refine (map_zsmul (e9ExtCont (towMxDisc (ellTowerData ℓ fam (NeZero.ne ℓ) hM Wm hW hgood) x k)).symm (2 : ℤ) _).trans ?_
  exact congrArg ((2 : ℤ) • ·) (e9ExtCont_symm_map (towSpecMap (ellTowerData ℓ fam (NeZero.ne ℓ) hM Wm hW hgood) x k)
    (e9KC4aZ (e9Ell_hχ₀ ℓ fam hM Wm hW hgood) (e9Ell_hψ ℓ fam hM Wm hW hgood)
      (e9EllFamLink ℓ fam (NeZero.ne ℓ) hM Wm hW hgood) hB1 (e9EllYE ℓ fam hM Wm hW hgood W Z) k))

/-- **`hb₀`** (PROVED): `e9LocF` of the specialized kernel family of `w = e9BLamFam … yE` is `2 • aK x`. -/
theorem e9Ell_hb₀ (Mo : TowerModel (ellTowerData ℓ fam (NeZero.ne ℓ) hM Wm hW hgood))
    (hN : NSW8610ii (k16S (ellFamilyM ℓ fam)))
    (hB1 : ∀ N : DiscreteModCat (GS (k16S (ellFamilyM ℓ fam))),
      EtaleGaloisCqBij (ellFamilyM ℓ fam) (etaleGaloisExactE (ellFamilyM ℓ fam)) N 1)
    [Fintype (HrealS (k16S (ellFamilyM ℓ fam)))] (hH : Fintype.card (HrealS (k16S (ellFamilyM ℓ fam))) = 2)
    (hfin : ∀ k, Finite ((posComplex (TauCeti.ofDiscreteModule ℤ (GS (k16S (ellFamilyM ℓ fam)))
      (towM (ellTowerData ℓ fam (NeZero.ne ℓ) hM Wm hW hgood) k)) (HrealS (k16S (ellFamilyM ℓ fam)))).homology
        ((1 : ℕ) : ℤ)))
    (W : KatoNewformRep (Ecurve ℓ)) (Z : KatoZetaData W (ellFamilyM ℓ fam)) (x : Fin fam.b → ZMod 2) :
    e9LocF ℓ fam x Mo (e9EllXLink ℓ fam (NeZero.ne ℓ) hM Wm hW hgood x) hN (AppE.two_mem_ellS ℓ fam (NeZero.ne ℓ))
        (e9Hloc_smulCoeff ℓ fam x) ⟨_, towLamX_mem_ker Mo x (Mo.kerLimEquiv.symm
          (e9BLamFam (e9Ell_hχ₀ ℓ fam hM Wm hW hgood) (e9Ell_hψ ℓ fam hM Wm hW hgood)
            (e9EllFamLink ℓ fam (NeZero.ne ℓ) hM Wm hW hgood) hB1 Mo hH hfin
            (e9EllYE ℓ fam hM Wm hW hgood W Z)))⟩ =
      (2 : cycIwasawaRing) • e9EllAK ℓ fam hM Wm hW hgood W Z hB1 x := by
  rw [two_smul]
  apply Subtype.ext
  funext k
  exact (e9Ell_hb₀_level ℓ fam hM Wm hW hgood Mo hN hB1 hH hfin W Z x k).trans (two_zsmul _)

/-- **`hloc` at `E_ℓ` with every assembly binder closed** (PROVED): lane (e)'s `e9Ell_hloc` at the shared family
class `e9EllYE`, `w = e9BLamFam … yE`, `FΛ = single 0 (F₂ · F_bad)`, so that its `bLam Mo FΛ w` is lane (b)'s
`e9BLam … yE FΛ`. Only the `E_ℓ` data and leaves remain (`hR`, `hN`, `hB1`, `hB2`, `TL`, `hSerre`, `hNoCM`, `hM8`, `hK`,
`W`, `Z`, `F₂`, `F_bad`, `cE`, KC2's `hP` / `hcd6` / `hFcop` / `hN0` / `hWN` / `hNpin`, and KC4b's `hH` / `hfin`). -/
theorem e9Ell_hloc_discharged (Mo : TowerModel (ellTowerData ℓ fam (NeZero.ne ℓ) hM Wm hW hgood))
    (hR : RealX2.RealSplit (ellTowerData ℓ fam (NeZero.ne ℓ) hM Wm hW hgood))
    (hN : NSW8610ii (k16S (ellFamilyM ℓ fam)))
    (hB1 : ∀ N : DiscreteModCat (GS (k16S (ellFamilyM ℓ fam))),
      EtaleGaloisCqBij (ellFamilyM ℓ fam) (etaleGaloisExactE (ellFamilyM ℓ fam)) N 1)
    (TL : RealX2.TateLink (ellTowerData ℓ fam (NeZero.ne ℓ) hM Wm hW hgood) (Ecurve ℓ))
    (hSerre : ZInQ.Contrib.K16Kato134IVV.SerreOpenImage2 (Ecurve ℓ)) (hNoCM : EllNoCMQbar (Ecurve ℓ))
    (hM8 : MilneEC2Prop81C (Ecurve ℓ) (ellBadSet ℓ))
    (hK : ∀ x : Fin fam.b → ZMod 2, KatoNAProp1242 (ellFamilyM ℓ fam) (ellTate (ellTwCurve ℓ fam x) Qb)
      (katoTwInvRep (katoRTTwistRep (ellTwCurve ℓ fam x) 1)))
    (W : KatoNewformRep (Ecurve ℓ)) (Z : KatoZetaData W (ellFamilyM ℓ fam)) (F₂ Fbad : PowerSeries ℤ_[2])
    (cE : ℕ) [Fintype (HrealS (k16S (ellFamilyM ℓ fam)))]
    (hH : Fintype.card (HrealS (k16S (ellFamilyM ℓ fam))) = 2)
    (hfin : ∀ k, Finite ((posComplex (TauCeti.ofDiscreteModule ℤ (GS (k16S (ellFamilyM ℓ fam)))
      (towM (ellTowerData ℓ fam (NeZero.ne ℓ) hM Wm hW hgood) k)) (HrealS (k16S (ellFamilyM ℓ fam)))).homology
        ((1 : ℕ) : ℤ)))
    (hP : KatoNorm812c Z) (hcd6 : Nat.Coprime (Z.c * Z.ds) (6 * W.N))
    (hFcop : Nat.Coprime (familyF fam) (Z.c * Z.ds)) (hN0 : W.N ≠ 0)
    (hWN : ∀ p, p.Prime → p ∣ W.N → p ∣ 6 * ℓ) (hNpin : EllPinnedN ℓ N₀)
    (hB2 : ∀ N : DiscreteModCat (GS (k16S (ellFamilyM ℓ fam))),
      EtaleGaloisCqBij (ellFamilyM ℓ fam) (etaleGaloisExactE (ellFamilyM ℓ fam)) N 2) :
    ∀ (x : Fin fam.b → ZMod 2) (𝔭 : Ideal lamHalf) [𝔭.IsPrime], 𝔭.height = 1 →
      Nonempty ((Mo.posModel Outer.coeLam_mem_lamHalf (TowerModel.realA hR Mo)
        (e9BLam (e9Ell_hχ₀ ℓ fam hM Wm hW hgood) (e9Ell_hψ ℓ fam hM Wm hW hgood)
          (e9EllFamLink ℓ fam (NeZero.ne ℓ) hM Wm hW hgood) hB1 Mo hH hfin (e9EllYE ℓ fam hM Wm hW hgood W Z)
          (AddMonoidAlgebra.single 0 (F₂ * Fbad)))).LocalCmpPre cE x
        (Localization.AtPrime 𝔭) (Outer.lamGroupToAtPrime lamHalf Outer.coeLam_mem_lamHalf x 𝔭)
        (ellCone ℓ fam x 𝔭).Mj (ellY ℓ W fam Z x 𝔭) (ellF ℓ F₂ Fbad fam x 𝔭) (ellCone ℓ fam x 𝔭).H2full) :=
  e9Ell_hloc ℓ fam hM Wm hW hgood Mo hR hN hB1 TL hSerre hNoCM hM8 hK W Z F₂ Fbad cE
    (AddMonoidAlgebra.single 0 (F₂ * Fbad))
    (e9BLamFam (e9Ell_hχ₀ ℓ fam hM Wm hW hgood) (e9Ell_hψ ℓ fam hM Wm hW hgood)
      (e9EllFamLink ℓ fam (NeZero.ne ℓ) hM Wm hW hgood) hB1 Mo hH hfin (e9EllYE ℓ fam hM Wm hW hgood W Z))
    (fun x 𝔭 _ => e9Ell_hF fam F₂ Fbad x 𝔭) (e9EllAK ℓ fam hM Wm hW hgood W Z hB1)
    (fun k => (e9EllYE ℓ fam hM Wm hW hgood W Z : katoKOH (ellFamilyM ℓ fam) 1
      (katoNATA (famTate fam.b (Ecurve ℓ)) _ (e9Ell_hc ℓ fam (NeZero.ne ℓ) hM Wm hW hgood))
      (katoNATτ (famTate fam.b (Ecurve ℓ)) _ (e9Ell_hc ℓ fam (NeZero.ne ℓ) hM Wm hW hgood))).1 (k + 1) (k + 1))
    (e9EllAK_ha ℓ fam hM Wm hW hgood W Z hB1) (e9EllY ℓ fam hM Wm hW hgood W Z)
    (e9Ell_hy ℓ fam hM Wm hW hgood W Z) (e9Ell_hb₀ ℓ fam hM Wm hW hgood Mo hN hB1 hH hfin W Z)
    (fun x 𝔭 _ => e9Ell_hKC2 ℓ fam hM Wm hW hgood W Z hP hcd6 hFcop hN0 hWN hNpin _ x 𝔭) hB2

end Ell

end ZInQ.Manuscript.RC.Even.AppE
