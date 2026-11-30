import ZInQKernel.Contrib.OneProof.K16KatoE1EllFinal
import ZInQKernel.Contrib.OneProof.RC.Even.AppEE9KatoDyNat

/-!
# ELLIOT E9, KC2: the `x`-constituent of the family class is `∏ E_q · y` exactly in the cone

For `E_ℓ`, a binary family, a constituent `x` and a height-one prime `𝔭` of `Λ[1/2]`, with the
cone `C = katoK16EllConeData ℓ _ fam x 𝔭` and `e = katoELConeMj` as in `K16KatoE1EllFinal` (PROVED):

* `katoCycD_surjective`: `katoCycD D : Gal(ℚ̄/ℚ) → (ℤ/D)ˣ` is onto
  (`Gal(ℚ(ζ_D)/ℚ) ≅ (ℤ/D)ˣ`, lifted);
  `katoNAHCast`, `katoNAHCast_dyNat`: the dyadic-twisted class depends only on the characters;
* `katoK16EllYF`: the level-`F` class `e⁻¹(1 ⊗ Ψ(Φ_{ψ∘res}(z_F)))` in `C.Mj`
  (`F = familyF fam`), the class inside `katoK16EllZ`;
* **`katoK16EllYF_eq`**: `katoK16EllYF = (∏_{inactiveGood} E_q) • katoK16EllY` in `C.Mj`,
  EXACTLY (no `aⁿ`, no `det φ_q`, no unit, no cancellation), from (E.1) in `C.Mj`
  (`katoZDE1_dyMj`, Kato's Prop. 8.12 through `KatoNorm812c`) and the place matching
  `katoK16Ell_hmatch_dy`;
* **`katoK16EllYF_eq_fam`**: the `ε`-constituent of lane (b)'s dyadic-twisted family class
  `katoFamClassDy` (at level `D = F`), transported to `χ_x` and pushed into `C.Mj` by
  `e⁻¹(1 ⊗ ·)`, is `katoK16EllYF`, given `χo · ε∘ψ = χ_odd` and `χo · ψ₂∘κ₈ · ε∘ψ = χ_x`
  (lane (b)'s family data);
* **`katoK16Ell_KC2`**: for every `c ∈ A_𝔭` (e.g. `c = 2 · F₂ · F_bad`),
  `C.f₁ (c • (x-constituent)) = C.f₁ ((c · ∏_{inactiveGood} E_q) • katoK16EllY)`.

Hypotheses of the last two: those of `katoK16Ell_hE1`, the level `D = katoEllF fam`, and the two
character identities. Local instances: the place instances of `K16KatoE1EllFinal`,
`katoELAtPrimeAlgebra`, `katoNAAlgOfCyc`, `katoNAAlgLamOfCyc` (as there), and `KatoNewformRep.*`
(section `Cast`).
-/

open IsLocalRing NumberField
open scoped TensorProduct
open ZInQ.Manuscript.RC.IwasawaLimit ZInQ.Manuscript.RC.Even ZInQ.Contrib.K16LocalCone
  ZInQ.Contrib.K16CoeffSheaf ZInQ.Contrib.K16KatoModular ZInQ.Contrib.CloudB3RC53

noncomputable section

namespace ZInQ.Manuscript.RC.KatoSupport

section Surj

open IntermediateField in
/-- **`katoCycD D` is surjective** (PROVED): `Gal(ℚ(ζ_D)/ℚ) ≅ (ℤ/D)ˣ`, lifted to `Gal(ℚ̄/ℚ)`. -/
theorem katoCycD_surjective (D : ℕ) [NeZero D] : Function.Surjective (katoCycD D) := by
  intro u
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot katoGTOmega D
  have hcyc := hζ.intermediateField_adjoin_isCyclotomicExtension ℚ
  let e := IsCyclotomicExtension.autEquivPow (ℚ⟮ζ⟯)
    (Polynomial.cyclotomic.irreducible_rat (n := D) (NeZero.pos D))
  let τ := e.symm u
  let σ : katoGTOmega ≃ₐ[ℚ] katoGTOmega := τ.liftNormal katoGTOmega
  refine ⟨σ, ?_⟩
  have hz := IsCyclotomicExtension.zeta_spec D ℚ (ℚ⟮ζ⟯)
  set z := IsCyclotomicExtension.zeta D ℚ (ℚ⟮ζ⟯) with hzdef
  have hτ : τ z = z ^ (u : ZMod D).val := by
    have h1 : (hz.autToPow ℚ τ : ZMod D) = u := by
      have : e τ = u := e.apply_symm_apply u
      exact congrArg Units.val this
    rw [← hz.autToPow_spec ℚ τ, h1]
  set η : katoGTOmega := algebraMap (ℚ⟮ζ⟯) katoGTOmega z with hη
  have hηp : IsPrimitiveRoot η D := hz.map_of_injective (algebraMap (ℚ⟮ζ⟯) katoGTOmega).injective
  have hσ : σ η = η ^ (u : ZMod D).val := by
    rw [hη, AlgEquiv.liftNormal_commutes, hτ, map_pow]
  have hs := katoCycD_spec D σ hηp.pow_eq_one
  rw [hσ] at hs
  apply Units.ext
  exact ZMod.val_injective _ (hηp.pow_inj (ZMod.val_lt _) (ZMod.val_lt _) hs.symm)

theorem katoCycD_hom_ext {D : ℕ} [NeZero D] {ψ₁ ψ₂ : (ZMod D)ˣ →* ℤˣ}
    (h : ∀ σ, ψ₁ (katoCycD D σ) = ψ₂ (katoCycD D σ)) : ψ₁ = ψ₂ := by
  ext g
  obtain ⟨σ, rfl⟩ := katoCycD_surjective D g
  rw [h σ]

end Surj

section Cast

variable {E' : WeierstrassCurve ℚ} [E'.IsElliptic] {M : ℕ} [NeZero M]

/-- Transport of `katoNAH` along an equality of characters. -/
def katoNAHCast {χ₁ χ₂ : (katoGTOmega ≃ₐ[ℚ] katoGTOmega) →* ℤˣ}
    {hχ₁ : IsOpen (χ₁.ker : Set (katoGTOmega ≃ₐ[ℚ] katoGTOmega))}
    {hχ₂ : IsOpen (χ₂.ker : Set (katoGTOmega ≃ₐ[ℚ] katoGTOmega))} (h : χ₁ = χ₂)
    (m : katoNAH M E' χ₁ hχ₁ 1) : katoNAH M E' χ₂ hχ₂ 1 := by
  subst h
  exact m

attribute [local instance] KatoNewformRep.acg KatoNewformRep.modQ KatoNewformRep.modZ
  KatoNewformRep.tower KatoNewformRep.fin

/-- **The dyadic-twisted class only depends on the characters** (PROVED). -/
theorem katoNAHCast_dyNat {W : KatoNewformRep E'} (Z : KatoZetaData W M)
    {χo₁ χo₂ : (katoGTOmega ≃ₐ[ℚ] katoGTOmega) →* ℤˣ}
    (hχo₁ : IsOpen (χo₁.ker : Set (katoGTOmega ≃ₐ[ℚ] katoGTOmega)))
    (hχo₂ : IsOpen (χo₂.ker : Set (katoGTOmega ≃ₐ[ℚ] katoGTOmega))) (ψb : FullGroup 1 →* ℤˣ)
    {χ₁ χ₂ : (katoGTOmega ≃ₐ[ℚ] katoGTOmega) →* ℤˣ}
    (hχ₁ : IsOpen (χ₁.ker : Set (katoGTOmega ≃ₐ[ℚ] katoGTOmega)))
    (hχ₂ : IsOpen (χ₂.ker : Set (katoGTOmega ≃ₐ[ℚ] katoGTOmega)))
    (hfac₁ : ∀ σ, χ₁ σ = χo₁ σ * katoDyChar ψb σ) (hfac₂ : ∀ σ, χ₂ σ = χo₂ σ * katoDyChar ψb σ)
    (D : ℕ+) (ψ₁ ψ₂ : (ZMod D)ˣ →* ℤˣ) (hψ₁ : ∀ σ, χo₁ σ = ψ₁ (katoCycD D σ))
    (hψ₂ : ∀ σ, χo₂ σ = ψ₂ (katoCycD D σ)) (ho : χo₁ = χo₂) (h : χ₁ = χ₂) :
    katoNAHCast h (katoZDDyNat Z χo₁ hχo₁ ψb χ₁ hχ₁ hfac₁ D ψ₁ hψ₁) =
      katoZDDyNat Z χo₂ hχo₂ ψb χ₂ hχ₂ hfac₂ D ψ₂ hψ₂ := by
  subst ho h
  have hψ : ψ₁ = ψ₂ := katoCycD_hom_ext fun σ => (hψ₁ σ).symm.trans (hψ₂ σ)
  subst hψ
  rfl

end Cast

section KC2

attribute [local instance] katoOddPlaceStrict_faithfulSMul_fractionRing katoOddPlaceFracAlgebra
  katoGapAResidueTowerAlgebra katoGapAResidueAlgebra
  katoGapAΩAlgebra katoGapAΩ_isScalarTower katoGapAΩ'FracAlgebra katoGapAΩ'StrictAlgebra
  katoGapAΩ'_isScalarTowerFrac katoGapAΩ'_isScalarTowerStrict katoGapAΩ_isSeparableHensel
  katoK16ConcΩField katoK16ConcΩ'Field katoK16ConcΩResAlgebra katoK16ConcΩ'FracStrictAlgebra
  katoK16ConcΩ_isSepClosure katoK16ConcΩ'_isSepClosure katoK16ConcΩ_isSepClosed
  katoK16ConcΩ'_isSepClosed k16Place_compactSpace k16Place_t2Space k16Place_totallyDisconnectedSpace

attribute [local instance] katoK16EllM_neZero katoK16Ell_isElliptic katoEllNeZero katoEllFNeZero
  katoELAtPrimeAlgebra katoNAAlgOfCyc katoNAAlgLamOfCyc

variable {N₀ : ℕ} {ℓ : ℕ} [NeZero ℓ] {fam : BinaryFamily N₀} {x : Fin fam.b → ZMod 2}
  (𝔭 : Ideal lamHalf) [𝔭.IsPrime]
  (W : KatoNewformRep (Ecurve ℓ)) (Z : KatoZetaData W (ellFamilyM ℓ fam))
  (ψ : (ZMod (fam.h x).natAbs)ˣ →* ℤˣ) (ψ₂ : FullGroup 1 →* ℤˣ)
  (hψ : ∀ σ, familyChar Qb fam x σ = ψ (katoCycD (fam.h x).natAbs σ) * ψ₂ (katoCycD 8 σ))

/-- **The level-`F` class** `(Z_F)_x` in `C.Mj` (the class inside `katoK16EllZ`). -/
def katoK16EllYF : (katoK16EllConeData ℓ (NeZero.ne ℓ) fam x 𝔭).Mj :=
  letI _iA : Algebra cycIwasawaRing (Localization.AtPrime 𝔭) := katoELAtPrimeAlgebra 𝔭
  katoZDDyMj Z (katoEllChiO fam x ψ) (isOpen_ker_katoEllChiO fam x ψ) ψ₂ (familyChar Qb fam x)
    (isOpen_ker_familyChar Qb fam x) hψ (katoELConeMj ℓ (NeZero.ne ℓ) fam x 𝔭) (katoEllF fam)
    (ψ.comp (ZMod.unitsMap (katoEllD_dvd_F fam x)))
    (fun σ => congrArg ψ (katoCycD_unitsMap (natAbs_dvd_familyF fam x) σ).symm)

/-- **(E.1) at `E_ℓ`, exactly in the cone** (PROVED): `(Z_F)_x = (∏_{inactiveGood} E_q) • y`. -/
theorem katoK16EllYF_eq (hP : KatoNorm812c Z) (hcd6 : Nat.Coprime (Z.c * Z.ds) (6 * W.N))
    (hFcop : Nat.Coprime (familyF fam) (Z.c * Z.ds)) (hN0 : W.N ≠ 0)
    (hWN : ∀ p, p.Prime → p ∣ W.N → p ∣ 6 * ℓ) (hN : EllPinnedN ℓ N₀) :
    katoK16EllYF 𝔭 W Z ψ ψ₂ hψ =
      (∏ q ∈ Finset.univ.filter (fun q => katoK16EllTypeC ℓ fam x 𝔭 q = .inactiveGood),
        katoK16EllEC ℓ fam x 𝔭 q) • katoK16EllY 𝔭 W Z ψ ψ₂ hψ := by
  let _iA : Algebra cycIwasawaRing (Localization.AtPrime 𝔭) := katoELAtPrimeAlgebra 𝔭
  let _iF : Fintype (oddClosedSupport ℚ (ellFamilyM ℓ fam)) :=
    (katoK16EllConeData ℓ (NeZero.ne ℓ) fam x 𝔭).finι
  have hmatch := katoK16Ell_hmatch_dy ℓ fam x 𝔭 W hN0 hWN
    (ell_hgood (NeZero.ne ℓ) hN fam x) ψ ψ₂ hψ
  have h := katoZDE1_dyMj Z (katoEllChiO fam x ψ) (isOpen_ker_katoEllChiO fam x ψ) ψ₂
    (familyChar Qb fam x) (isOpen_ker_familyChar Qb fam x) hψ
    (katoELConeMj ℓ (NeZero.ne ℓ) fam x 𝔭) (katoNorm812_of_six Z hP hcd6)
    (katoCoprime_two_of_six hcd6) (katoEllD_dvd_F fam x) (katoFamilyF_odd fam) hFcop ψ
    (fun _ => rfl)
  rw [Finset.prod_map_toList] at h
  change katoK16EllYF 𝔭 W Z ψ ψ₂ hψ = _ • katoK16EllY 𝔭 W Z ψ ψ₂ hψ at h
  rw [h]
  congr 1
  exact hmatch.symm

/-- **The `x`-constituent of the dyadic-twisted family class, in the cone, is the level-`F` class**
(PROVED): for lane (b)'s family data at level `D = F` with `χo · ε∘ψ = χ_odd` and
`χo · ψ₂∘κ₈ · ε∘ψ = χ_x`. -/
theorem katoK16EllYF_eq_fam {nb : ℕ} (D : ℕ+) (hD : D = katoEllF fam) (ψo : (ZMod D)ˣ →* ℤˣ)
    (ψG : (ZMod D)ˣ →* Multiplicative (Fin nb → ZMod 2))
    (χo : (katoGTOmega ≃ₐ[ℚ] katoGTOmega) →* ℤˣ)
    (hχo : IsOpen (χo.ker : Set (katoGTOmega ≃ₐ[ℚ] katoGTOmega)))
    (ψf : (katoGTOmega ≃ₐ[ℚ] katoGTOmega) →* Multiplicative (Fin nb → ZMod 2))
    (hψf : IsOpen (ψf.ker : Set (katoGTOmega ≃ₐ[ℚ] katoGTOmega)))
    (hfo : ∀ σ, χo σ = ψo (katoCycD D σ)) (hfG : ∀ σ, ψf σ = ψG (katoCycD D σ))
    (hχ : IsOpen ((χo * katoDyChar ψ₂).ker : Set (katoGTOmega ≃ₐ[ℚ] katoGTOmega)))
    (ε : Multiplicative (Fin nb → ZMod 2) →* ℤˣ)
    (hχoε : IsOpen ((χo * ε.comp ψf).ker : Set (katoGTOmega ≃ₐ[ℚ] katoGTOmega)))
    (hχε : IsOpen ((χo * katoDyChar ψ₂ * ε.comp ψf).ker : Set (katoGTOmega ≃ₐ[ℚ] katoGTOmega)))
    (hε : ∀ σ, (χo * ε.comp ψf) σ = (ψo * ε.comp ψG) (katoCycD D σ))
    (h1 : χo * ε.comp ψf = katoEllChiO fam x ψ)
    (h2 : χo * katoDyChar ψ₂ * ε.comp ψf = familyChar Qb fam x) :
    katoConeClass (katoELConeMj ℓ (NeZero.ne ℓ) fam x 𝔭)
        (katoNAHCast h2 ((katoTwTowerIso (ellFamilyM ℓ fam) _ hχε).hom.hom
          (katoNATHMap (ellFamilyM ℓ fam) (AppE.famRep_cont _ hχ ψf hψf)
            (katoRTTwistRep_cont _ hχε) (AppE.famSpec_equivariant ε (χo * katoDyChar ψ₂) ψf) 1
            (AppE.katoFamClassDy Z D ψo ψG χo hχo ψf hψf hfo hfG ψ₂ hχ)))) =
      katoK16EllYF 𝔭 W Z ψ ψ₂ hψ := by
  subst hD
  rw [AppE.famSpec_katoFamClassDy Z (katoEllF fam) ψo ψG χo hχo ψf hψf hfo hfG ψ₂ hχ ε hχoε hχε hε]
  have hfac : ∀ σ, (χo * katoDyChar ψ₂ * ε.comp ψf) σ = (χo * ε.comp ψf) σ * katoDyChar ψ₂ σ := by
    intro σ
    simp only [MonoidHom.mul_apply]
    rw [mul_assoc, mul_comm (katoDyChar ψ₂ σ), ← mul_assoc]
  have key := katoNAHCast_dyNat Z hχoε (isOpen_ker_katoEllChiO fam x ψ) ψ₂ hχε
    (isOpen_ker_familyChar Qb fam x) hfac hψ (katoEllF fam) (ψo * ε.comp ψG)
    (ψ.comp (ZMod.unitsMap (katoEllD_dvd_F fam x))) hε
    (fun σ => congrArg ψ (katoCycD_unitsMap (natAbs_dvd_familyF fam x) σ).symm) h1 h2
  exact congrArg (katoConeClass (katoELConeMj ℓ (NeZero.ne ℓ) fam x 𝔭)) key

/-- **KC2 at `(x, 𝔭)`** (PROVED): for every `c ∈ A_𝔭` (e.g. `c = 2 · F₂ · F_bad`),
`C.f₁ (c • (x-constituent of the family class)) = C.f₁ ((c · ∏_{inactiveGood} E_q) • y)`. -/
theorem katoK16Ell_KC2 (hP : KatoNorm812c Z) (hcd6 : Nat.Coprime (Z.c * Z.ds) (6 * W.N))
    (hFcop : Nat.Coprime (familyF fam) (Z.c * Z.ds)) (hN0 : W.N ≠ 0)
    (hWN : ∀ p, p.Prime → p ∣ W.N → p ∣ 6 * ℓ) (hN : EllPinnedN ℓ N₀)
    {nb : ℕ} (D : ℕ+) (hD : D = katoEllF fam) (ψo : (ZMod D)ˣ →* ℤˣ)
    (ψG : (ZMod D)ˣ →* Multiplicative (Fin nb → ZMod 2))
    (χo : (katoGTOmega ≃ₐ[ℚ] katoGTOmega) →* ℤˣ)
    (hχo : IsOpen (χo.ker : Set (katoGTOmega ≃ₐ[ℚ] katoGTOmega)))
    (ψf : (katoGTOmega ≃ₐ[ℚ] katoGTOmega) →* Multiplicative (Fin nb → ZMod 2))
    (hψf : IsOpen (ψf.ker : Set (katoGTOmega ≃ₐ[ℚ] katoGTOmega)))
    (hfo : ∀ σ, χo σ = ψo (katoCycD D σ)) (hfG : ∀ σ, ψf σ = ψG (katoCycD D σ))
    (hχ : IsOpen ((χo * katoDyChar ψ₂).ker : Set (katoGTOmega ≃ₐ[ℚ] katoGTOmega)))
    (ε : Multiplicative (Fin nb → ZMod 2) →* ℤˣ)
    (hχoε : IsOpen ((χo * ε.comp ψf).ker : Set (katoGTOmega ≃ₐ[ℚ] katoGTOmega)))
    (hχε : IsOpen ((χo * katoDyChar ψ₂ * ε.comp ψf).ker : Set (katoGTOmega ≃ₐ[ℚ] katoGTOmega)))
    (hε : ∀ σ, (χo * ε.comp ψf) σ = (ψo * ε.comp ψG) (katoCycD D σ))
    (h1 : χo * ε.comp ψf = katoEllChiO fam x ψ)
    (h2 : χo * katoDyChar ψ₂ * ε.comp ψf = familyChar Qb fam x) (c : Localization.AtPrime 𝔭) :
    (katoK16EllConeData ℓ (NeZero.ne ℓ) fam x 𝔭).f₁ (c • katoConeClass
        (katoELConeMj ℓ (NeZero.ne ℓ) fam x 𝔭)
        (katoNAHCast h2 ((katoTwTowerIso (ellFamilyM ℓ fam) _ hχε).hom.hom
          (katoNATHMap (ellFamilyM ℓ fam) (AppE.famRep_cont _ hχ ψf hψf)
            (katoRTTwistRep_cont _ hχε) (AppE.famSpec_equivariant ε (χo * katoDyChar ψ₂) ψf) 1
            (AppE.katoFamClassDy Z D ψo ψG χo hχo ψf hψf hfo hfG ψ₂ hχ))))) =
      (katoK16EllConeData ℓ (NeZero.ne ℓ) fam x 𝔭).f₁
        ((c * ∏ q ∈ Finset.univ.filter (fun q => katoK16EllTypeC ℓ fam x 𝔭 q = .inactiveGood),
          katoK16EllEC ℓ fam x 𝔭 q) • katoK16EllY 𝔭 W Z ψ ψ₂ hψ) := by
  rw [katoK16EllYF_eq_fam 𝔭 W Z ψ ψ₂ hψ D hD ψo ψG χo hχo ψf hψf hfo hfG hχ ε hχoε hχε hε h1 h2,
    katoK16EllYF_eq 𝔭 W Z ψ ψ₂ hψ hP hcd6 hFcop hN0 hWN hN, smul_smul]

end KC2

end ZInQ.Manuscript.RC.KatoSupport
