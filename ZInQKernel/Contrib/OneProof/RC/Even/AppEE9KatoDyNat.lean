import ZInQKernel.Contrib.OneProof.RC.Even.AppEE9KatoFam

/-! # Naturality of the dyadic twist, and the twisted family class

* `katoPsiPhi_natural`, `katoTwE_natural` and **`katoPsiTwH_natural`**: the generic dyadic twist
  `katoPsiTwH` (module `K16KatoPsiH`) commutes with `katoNATHMap` of a map equivariant for both the untwisted
  and the twisted actions;
* **`famSpec_katoFamClassDy`**: the `ε`-specialization of the dyadic-twisted family class
  `katoFamClassDy` is the dyadic twist (`katoPsiTwH`, i.e. lane (a)'s `katoDyPsi` shape) of the world's
  `katoZDPhiH` class. Hence, after `katoTwTowerIso`, it is `katoZDDyNat` at the same level.
-/

noncomputable section

open CategoryTheory ZInQ.Contrib.K16KatoTwist ZInQ.Manuscript.RC.KatoSupport
  ZInQ.Contrib.KatoGaloisCoinduction ZInQ.Manuscript.RC.Even ZInQ.Contrib.KatoDeltaComponent
  ZInQ.Contrib.K16KatoModular

namespace ZInQ.Manuscript.RC.Even.AppE

section Nat

variable (ψb : FullGroup 1 →* ℤˣ) (ψ : (katoGTOmega ≃ₐ[ℚ] katoGTOmega) →* ℤˣ)
  (hψ : ∀ σ, ψ σ = ψb (deltaCChi 1 (katoGBQ 1 σ)))
  {T T' : Type} [AddCommGroup T] [Module ℤ_[2] T] [AddCommGroup T'] [Module ℤ_[2] T']
  (ρ₀ ρ₁ : (katoGTOmega ≃ₐ[ℚ] katoGTOmega) →* (T →ₗ[ℤ_[2]] T))
  (ρ₀' ρ₁' : (katoGTOmega ≃ₐ[ℚ] katoGTOmega) →* (T' →ₗ[ℤ_[2]] T'))
  (hρ : ∀ σ, ρ₁ σ = (((ψ σ : ℤˣ) : ℤ) : ℤ_[2]) • ρ₀ σ)
  (hρ' : ∀ σ, ρ₁' σ = (((ψ σ : ℤˣ) : ℤ) : ℤ_[2]) • ρ₀' σ)
  (hc₀ : KatoContinuous T ρ₀) (hc₁ : KatoContinuous T ρ₁)
  (hc₀' : KatoContinuous T' ρ₀') (hc₁' : KatoContinuous T' ρ₁')
  {φ : T →ₗ[ℤ_[2]] T'} (hφ₀ : KatoEquivariant φ ρ₀ ρ₀') (hφ₁ : KatoEquivariant φ ρ₁ ρ₁')

theorem katoPsiPhi_natural (n m : ℕ) (hn : 1 ≤ n ∨ m = 0) :
    (galCoindTensor (katoGBQ n) (katoGBQ_continuous n)).map (katoNATAHom hc₀ hc₀' hφ₀ m) ≫
        katoPsiPhi ψb ψ hψ T' ρ₀' ρ₁' hρ' hc₀' hc₁' n m hn =
      katoPsiPhi ψb ψ hψ T ρ₀ ρ₁ hρ hc₀ hc₁ n m hn ≫
        (galCoindTensor (katoGBQ n) (katoGBQ_continuous n)).map (katoNATAHom hc₁ hc₁' hφ₁ m) := by
  ext f
  revert f
  intro (f : katoTowG n → katoNATLevel T ρ₀ m)
  funext x
  obtain ⟨t, ht⟩ := katoNATMk_surjective T ρ₀ m (f x)
  change katoPsiCG ψb n x • katoTwCast T' m ρ₀' ρ₁' (katoNATLevelHom ρ₀ ρ₀' φ m (f x)) =
    katoNATLevelHom ρ₁ ρ₁' φ m (katoPsiCG ψb n x • katoTwCast T m ρ₀ ρ₁ (f x))
  rw [← ht, katoNATLevelHom_mk, katoTwCast_mk, katoTwCast_mk, map_zsmul, katoNATLevelHom_mk]

variable (M : ℕ) [NeZero M] (q : ℕ)

theorem katoTwE_natural {ρ : (katoGTOmega ≃ₐ[ℚ] katoGTOmega) →* (T →ₗ[ℤ_[2]] T)}
    {ρ' : (katoGTOmega ≃ₐ[ℚ] katoGTOmega) →* (T' →ₗ[ℤ_[2]] T')}
    (hc : KatoContinuous T ρ) (hc' : KatoContinuous T' ρ') (hφ : KatoEquivariant φ ρ ρ')
    (x : katoNATH M T ρ hc q) (k : ℕ) :
    (katoTwE M q T' ρ' hc' (katoNATHMap M hc hc' hφ q x)).1 k =
      ((katoK16HqY ℚ M q).map ((katoKOSheaf M).map
        ((galCoindTensor (katoGBQ k) (katoGBQ_continuous k)).map (katoNATAHom hc hc' hφ k)))).hom
        ((katoTwE M q T ρ hc x).1 k) := by
  have h := ConcreteCategory.congr_hom (katoKOPsiIso_naturality M q k (katoNATAHom hc hc' hφ k))
    (((katoTwToKO M q T ρ hc x : katoKOHMod M q _ _) : katoKOH M q _ _).1 k k)
  simp only [ConcreteCategory.comp_apply] at h
  exact h

theorem katoPsiTwH_natural (x : katoNATH M T ρ₀ hc₀ q) :
    katoNATHMap M hc₁ hc₁' hφ₁ q (katoPsiTwH M q ψb ψ hψ T ρ₀ ρ₁ hρ hc₀ hc₁ x) =
      katoPsiTwH M q ψb ψ hψ T' ρ₀' ρ₁' hρ' hc₀' hc₁' (katoNATHMap M hc₀ hc₀' hφ₀ q x) := by
  apply katoTwE_injective M q T' ρ₁' hc₁'
  apply Subtype.ext
  funext k
  rw [katoTwE_natural M q hc₁ hc₁' hφ₁]
  change ((katoK16HqY ℚ M q).map ((katoKOSheaf M).map
      ((galCoindTensor (katoGBQ k) (katoGBQ_continuous k)).map (katoNATAHom hc₁ hc₁' hφ₁ k)))).hom
      ((katoTwE M q T ρ₁ hc₁ (katoTwEInv M q T ρ₁ hc₁
        (katoPsiThetaD M q ψb ψ hψ T ρ₀ ρ₁ hρ hc₀ hc₁ (katoTwE M q T ρ₀ hc₀ x)))).1 k) =
    (katoTwE M q T' ρ₁' hc₁' (katoTwEInv M q T' ρ₁' hc₁'
        (katoPsiThetaD M q ψb ψ hψ T' ρ₀' ρ₁' hρ' hc₀' hc₁'
          (katoTwE M q T' ρ₀' hc₀' (katoNATHMap M hc₀ hc₀' hφ₀ q x))))).1 k
  rw [katoTwE_inv, katoTwE_inv]
  change ((katoK16HqY ℚ M q).map ((katoKOSheaf M).map
      ((galCoindTensor (katoGBQ k) (katoGBQ_continuous k)).map (katoNATAHom hc₁ hc₁' hφ₁ k)))).hom
      ((katoPsiTheta M q ψb ψ hψ T ρ₀ ρ₁ hρ hc₀ hc₁ k k (katoPsi_diag_hn k)).hom
        ((katoTwE M q T ρ₀ hc₀ x).1 k)) =
    (katoPsiTheta M q ψb ψ hψ T' ρ₀' ρ₁' hρ' hc₀' hc₁' k k (katoPsi_diag_hn k)).hom
      ((katoTwE M q T' ρ₀' hc₀' (katoNATHMap M hc₀ hc₀' hφ₀ q x)).1 k)
  rw [katoTwE_natural M q hc₀ hc₀' hφ₀]
  have h := ConcreteCategory.congr_hom (congrArg (fun f => (katoK16HqY ℚ M q).map ((katoKOSheaf M).map f))
    (katoPsiPhi_natural ψb ψ hψ ρ₀ ρ₁ ρ₀' ρ₁' hρ hρ' hc₀ hc₁ hc₀' hc₁' hφ₀ hφ₁ k k (katoPsi_diag_hn k)))
    ((katoTwE M q T ρ₀ hc₀ x).1 k)
  simp only [Functor.map_comp] at h
  exact h.symm

end Nat

section Fam

variable {nb : ℕ} {E' : WeierstrassCurve ℚ} [E'.IsElliptic] {W : KatoNewformRep E'} {M : ℕ} [NeZero M]

omit [E'.IsElliptic] in
theorem katoRTTwistRep_dy_smul (χo ε' : (katoGTOmega ≃ₐ[ℚ] katoGTOmega) →* ℤˣ) (ψ₂ : FullGroup 1 →* ℤˣ)
    (σ : katoGTOmega ≃ₐ[ℚ] katoGTOmega) :
    katoRTTwistRep E' (χo * katoDyChar ψ₂ * ε') σ =
      (((katoDyChar ψ₂ σ : ℤˣ) : ℤ) : ℤ_[2]) • katoRTTwistRep E' (χo * ε') σ := by
  ext t
  rw [LinearMap.smul_apply, katoRTTwistRep_apply, katoRTTwistRep_apply, smul_smul]
  congr 1
  simp only [MonoidHom.mul_apply, Units.val_mul, Int.cast_mul]
  ring_nf

/-- **The `ε`-constituent of the dyadic-twisted family class** is the dyadic twist of the world's
`katoZDPhiH` class for `χo · ε∘ψ` (lane (a)'s `katoDyPsi` shape), at the same level `D`. -/
theorem famSpec_katoFamClassDy (Z : KatoZetaData W M) (D : ℕ+) (ψo : (ZMod D)ˣ →* ℤˣ)
    (ψG : (ZMod D)ˣ →* Multiplicative (Fin nb → ZMod 2))
    (χo : (katoGTOmega ≃ₐ[ℚ] katoGTOmega) →* ℤˣ)
    (hχo : IsOpen (χo.ker : Set (katoGTOmega ≃ₐ[ℚ] katoGTOmega)))
    (ψ : (katoGTOmega ≃ₐ[ℚ] katoGTOmega) →* Multiplicative (Fin nb → ZMod 2))
    (hψ : IsOpen (ψ.ker : Set (katoGTOmega ≃ₐ[ℚ] katoGTOmega)))
    (hfo : ∀ σ, χo σ = ψo (katoCycD D σ)) (hfG : ∀ σ, ψ σ = ψG (katoCycD D σ))
    (ψ₂ : FullGroup 1 →* ℤˣ)
    (hχ : IsOpen ((χo * katoDyChar ψ₂).ker : Set (katoGTOmega ≃ₐ[ℚ] katoGTOmega)))
    (ε : Multiplicative (Fin nb → ZMod 2) →* ℤˣ)
    (hχoε : IsOpen ((χo * ε.comp ψ).ker : Set (katoGTOmega ≃ₐ[ℚ] katoGTOmega)))
    (hχε : IsOpen ((χo * katoDyChar ψ₂ * ε.comp ψ).ker : Set (katoGTOmega ≃ₐ[ℚ] katoGTOmega)))
    (hε : ∀ σ, (χo * ε.comp ψ) σ = (ψo * ε.comp ψG) (katoCycD D σ)) :
    katoNATHMap M (famRep_cont _ hχ ψ hψ) (katoRTTwistRep_cont _ hχε)
        (famSpec_equivariant ε (χo * katoDyChar ψ₂) ψ) 1
        (katoFamClassDy Z D ψo ψG χo hχo ψ hψ hfo hfG ψ₂ hχ) =
      katoPsiTwH M 1 ψ₂ (katoDyChar ψ₂) (katoDyChar_spec ψ₂) (ellTate E' katoGTOmega)
        (katoRTTwistRep E' (χo * ε.comp ψ)) (katoRTTwistRep E' (χo * katoDyChar ψ₂ * ε.comp ψ))
        (katoRTTwistRep_dy_smul χo (ε.comp ψ) ψ₂) (katoRTTwistRep_cont _ hχoε)
        (katoRTTwistRep_cont _ hχε)
        (katoZDPhiH Z (χo * ε.comp ψ) hχoε D (ψo * ε.comp ψG) hε (Z.z D)) := by
  rw [katoFamClassDy, katoPsiTwH_natural ψ₂ (katoDyChar ψ₂) (katoDyChar_spec ψ₂) (famRep χo ψ)
    (famRep (χo * katoDyChar ψ₂) ψ) (katoRTTwistRep E' (χo * ε.comp ψ))
    (katoRTTwistRep E' (χo * katoDyChar ψ₂ * ε.comp ψ)) (famRep_mul_smul χo (katoDyChar ψ₂) ψ)
    (katoRTTwistRep_dy_smul χo (ε.comp ψ) ψ₂) (famRep_cont χo hχo ψ hψ) (famRep_cont _ hχ ψ hψ)
    (katoRTTwistRep_cont _ hχoε) (katoRTTwistRep_cont _ hχε) (famSpec_equivariant ε χo ψ)
    (famSpec_equivariant ε (χo * katoDyChar ψ₂) ψ) M 1, famSpec_katoFamClass]

end Fam

end ZInQ.Manuscript.RC.Even.AppE
