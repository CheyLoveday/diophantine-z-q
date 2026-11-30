import ZInQKernel.Contrib.OneProof.KatoEtaleKatoR1LocTate
import ZInQKernel.Contrib.OneProof.K16KatoPsiH

/-! # The ψ-twist on the local side and Kato's localisation map

Let `ψ : Gal(ℚ̄/ℚ) →* ℤˣ` factor through `Gal(ℚ(ζ₈)/ℚ)` (`hψ`, as in `K16KatoPsiH`) and let
`ρ_{χ₁} = ψ · ρ_{χ₀}` on `T = T₂E` (`hρ`). On the global side `katoPsiTwH` is the pointwise twist
`Φ_ψ : f ↦ (x ↦ ψ̄(χ(x)) f(x))` on our levels `H^q(Y, j_* (T/2ᵐ ⊗ ℤ[G_n])~)`.

* `katoR1PsiRes n f`: a global coefficient map `N₀ ⊗ ℤ[G_n] ⟶ N₁ ⊗ ℤ[G_n]` read through `Res_ι`
  (`katoLCResTensorIso`); `katoR1LocT_psiRes`: the coefficient-form local restriction `katoR1LocT`
  intertwines `f` and `katoR1PsiRes n f` (naturality of `katoGPLocRes` in the coefficient module).
* `katoR1PsiCoeff`: `Φ_ψ` transported to the glue's coefficients `A_m = katoKLA E χ m` along the
  tower isomorphisms `katoNATowerIso` (`katoRTLevelEquiv`).
* `katoR1PsiLoc : 𝐇²_loc,Kato(χ₀) →ₛₗ[katoPsiTau ψ̄] 𝐇²_loc,Kato(χ₁)`: the same pointwise twist on
  the local coefficient levels `H^q(Spec ℚ₂, (Res_ι A_m ⊗ ℤ[G_n])~)`, on the diagonal limit, read
  through `katoKLHIso`; `katoR1PsiLoc_bijective`.
* **`katoR1LocTate_psiTw`**: `katoR1LocTate hc₁ (katoPsiTwH x) = katoR1PsiLoc (katoR1LocTate hc₀ x)`.
* **`katoR1LocTate_ker_psiTw`**: `ker (katoR1LocTate hc₁) = katoPsiTwH '' ker (katoR1LocTate hc₀)`
  (as sets), from `katoR1PsiTwH_bijective` and the injectivity of `katoR1PsiLoc`.

No instances are added. -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

noncomputable section

namespace ZInQ.Manuscript.RC.KatoSupport

open ZInQ.Manuscript.RC.IwasawaLimit ZInQ.Manuscript.RC.Even ZInQ.Contrib.KatoDeltaComponent
  ZInQ.Contrib.KatoGaloisCoinduction ZInQ.Contrib.EtaleFieldGalois ZInQ.Contrib.HochschildSerre
  ZInQ.Contrib.DiscreteTensor ZInQ.Contrib.K16CoeffSheaf ZInQ.Contrib.EtaleGaloisComparison
  ZInQ.Contrib.K16Finiteness ZInQ.Contrib.K16LocalCone ZInQ.Manuscript.RC.K16Shapiro
  ZInQ.Contrib.K16KatoTwist

attribute [local instance] etaleInverseImageDerivedCategory etaleInverseImageDerivedAb
  katoLCAlgebraQbar katoLCScalarTowerQbar katoLCOmega2Separable

/-! ## Global coefficient maps through `Res_ι` -/

section Res

variable (n : ℕ)

/-- **A global coefficient map `N₀ ⊗ ℤ[G_n] ⟶ N₁ ⊗ ℤ[G_n]` read through `Res_ι`**:
`(Res_ι N₀) ⊗ ℤ[G_n] = Res_ι (N₀ ⊗ ℤ[G_n]) ⟶ Res_ι (N₁ ⊗ ℤ[G_n]) = (Res_ι N₁) ⊗ ℤ[G_n]`. -/
def katoR1PsiRes {N₀ N₁ : DiscreteGMod (katoGTOmega ≃ₐ[ℚ] katoGTOmega)}
    (f : (galCoindTensor (katoGBQ n) (katoGBQ_continuous n)).obj N₀ ⟶
      (galCoindTensor (katoGBQ n) (katoGBQ_continuous n)).obj N₁) :
    (galCoindTensor (katoLCQ2 n) (katoLCQ2_continuous n)).obj (katoLCResDecomp.obj N₀) ⟶
      (galCoindTensor (katoLCQ2 n) (katoLCQ2_continuous n)).obj (katoLCResDecomp.obj N₁) :=
  (katoLCResTensorIso n).hom.app N₀ ≫ katoLCResDecomp.map f ≫ (katoLCResTensorIso n).inv.app N₁

theorem katoR1PsiRes_comp {N₀ N₁ N₂ : DiscreteGMod (katoGTOmega ≃ₐ[ℚ] katoGTOmega)}
    (f : (galCoindTensor (katoGBQ n) (katoGBQ_continuous n)).obj N₀ ⟶
      (galCoindTensor (katoGBQ n) (katoGBQ_continuous n)).obj N₁)
    (g : (galCoindTensor (katoGBQ n) (katoGBQ_continuous n)).obj N₁ ⟶
      (galCoindTensor (katoGBQ n) (katoGBQ_continuous n)).obj N₂) :
    katoR1PsiRes n f ≫ katoR1PsiRes n g = katoR1PsiRes n (f ≫ g) := by
  simp only [katoR1PsiRes, Category.assoc, Iso.inv_hom_id_app_assoc, Functor.map_comp]

theorem katoR1PsiRes_id (N : DiscreteGMod (katoGTOmega ≃ₐ[ℚ] katoGTOmega)) :
    katoR1PsiRes n (𝟙 ((galCoindTensor (katoGBQ n) (katoGBQ_continuous n)).obj N)) = 𝟙 _ := by
  ext f
  rfl

/-- `Res_ι` on integer multiples of morphisms. -/
theorem katoR1Res_map_zsmul {N N' : DiscreteGMod (katoGTOmega ≃ₐ[ℚ] katoGTOmega)} (c : ℤ)
    (g : N ⟶ N') : katoLCResDecomp.map (c • g) = c • katoLCResDecomp.map g := by
  ext x
  rfl

/-- `Res_ι` and the coefficient projection. -/
theorem katoR1PsiRes_projHom (N : DiscreteGMod (katoGTOmega ≃ₐ[ℚ] katoGTOmega)) :
    (katoKLProj n).app (katoLCResDecomp.obj N) ≫ (katoLCResTensorIso n).hom.app N =
      (katoLCResTensorIso (n + 1)).hom.app N ≫ katoLCResDecomp.map ((katoKOBProj n).app N) := by
  ext f
  funext y
  rfl

theorem katoR1PsiRes_projInv (N : DiscreteGMod (katoGTOmega ≃ₐ[ℚ] katoGTOmega)) :
    katoLCResDecomp.map ((katoKOBProj n).app N) ≫ (katoLCResTensorIso n).inv.app N =
      (katoLCResTensorIso (n + 1)).inv.app N ≫ (katoKLProj n).app (katoLCResDecomp.obj N) := by
  ext f
  funext y
  rfl

/-- **Coefficient projection.** -/
theorem katoR1PsiRes_proj {N₀ N₁ : DiscreteGMod (katoGTOmega ≃ₐ[ℚ] katoGTOmega)}
    (f' : (galCoindTensor (katoGBQ (n + 1)) (katoGBQ_continuous (n + 1))).obj N₀ ⟶
      (galCoindTensor (katoGBQ (n + 1)) (katoGBQ_continuous (n + 1))).obj N₁)
    (f : (galCoindTensor (katoGBQ n) (katoGBQ_continuous n)).obj N₀ ⟶
      (galCoindTensor (katoGBQ n) (katoGBQ_continuous n)).obj N₁)
    (h : (katoKOBProj n).app N₀ ≫ f = f' ≫ (katoKOBProj n).app N₁) :
    (katoKLProj n).app (katoLCResDecomp.obj N₀) ≫ katoR1PsiRes n f =
      katoR1PsiRes (n + 1) f' ≫ (katoKLProj n).app (katoLCResDecomp.obj N₁) := by
  rw [katoR1PsiRes, katoR1PsiRes, reassoc_of% (katoR1PsiRes_projHom n N₀),
    ← Functor.map_comp_assoc, h, Functor.map_comp_assoc, katoR1PsiRes_projInv]
  simp only [Category.assoc]

/-- **Coefficient maps.** -/
theorem katoR1PsiRes_coeff {N₀ N₁ N₀' N₁' : DiscreteGMod (katoGTOmega ≃ₐ[ℚ] katoGTOmega)}
    (a₀ : N₀' ⟶ N₀) (a₁ : N₁' ⟶ N₁)
    (f : (galCoindTensor (katoGBQ n) (katoGBQ_continuous n)).obj N₀ ⟶
      (galCoindTensor (katoGBQ n) (katoGBQ_continuous n)).obj N₁)
    (f' : (galCoindTensor (katoGBQ n) (katoGBQ_continuous n)).obj N₀' ⟶
      (galCoindTensor (katoGBQ n) (katoGBQ_continuous n)).obj N₁')
    (h : (galCoindTensor (katoGBQ n) (katoGBQ_continuous n)).map a₀ ≫ f =
      f' ≫ (galCoindTensor (katoGBQ n) (katoGBQ_continuous n)).map a₁) :
    (galCoindTensor (katoLCQ2 n) (katoLCQ2_continuous n)).map (katoLCResDecomp.map a₀) ≫
        katoR1PsiRes n f =
      katoR1PsiRes n f' ≫
        (galCoindTensor (katoLCQ2 n) (katoLCQ2_continuous n)).map (katoLCResDecomp.map a₁) := by
  have h0 := (katoLCResTensorIso n).hom.naturality a₀
  have h1 := (katoLCResTensorIso n).inv.naturality a₁
  dsimp only [Functor.comp_map] at h0 h1
  rw [katoR1PsiRes, katoR1PsiRes, reassoc_of% h0, ← Functor.map_comp_assoc, h,
    Functor.map_comp_assoc, h1]
  simp only [Category.assoc]

/-- **Translations**, up to an integer factor. -/
theorem katoR1PsiRes_translate {N₀ N₁ : DiscreteGMod (katoGTOmega ≃ₐ[ℚ] katoGTOmega)}
    (γ : katoTowG n) (c : ℤ)
    (f : (galCoindTensor (katoGBQ n) (katoGBQ_continuous n)).obj N₀ ⟶
      (galCoindTensor (katoGBQ n) (katoGBQ_continuous n)).obj N₁)
    (h : f ≫ (galCoindTensorTranslate (katoGBQ n) (katoGBQ_continuous n) γ).app N₁ =
      c • ((galCoindTensorTranslate (katoGBQ n) (katoGBQ_continuous n) γ).app N₀ ≫ f)) :
    katoR1PsiRes n f ≫
        (galCoindTensorTranslate (katoLCQ2 n) (katoLCQ2_continuous n) γ).app
          (katoLCResDecomp.obj N₁) =
      c • ((galCoindTensorTranslate (katoLCQ2 n) (katoLCQ2_continuous n) γ).app
          (katoLCResDecomp.obj N₀) ≫ katoR1PsiRes n f) := by
  have hT : ∀ N : DiscreteGMod (katoGTOmega ≃ₐ[ℚ] katoGTOmega),
      (katoLCResTensorIso n).inv.app N ≫
          (galCoindTensorTranslate (katoLCQ2 n) (katoLCQ2_continuous n) γ).app
            (katoLCResDecomp.obj N) =
        katoLCResDecomp.map ((galCoindTensorTranslate (katoGBQ n) (katoGBQ_continuous n) γ).app N) ≫
          (katoLCResTensorIso n).inv.app N := by
    intro N
    ext f
    rfl
  rw [katoR1PsiRes, Category.assoc, Category.assoc, hT, ← Functor.map_comp_assoc, h,
    katoR1Res_map_zsmul, Preadditive.zsmul_comp, Preadditive.comp_zsmul, Functor.map_comp,
    Category.assoc, ← reassoc_of% (katoLCResTensorIso_translate n γ N₀)]

variable (M : ℕ) [NeZero M] (q : ℕ)

/-- **The coefficient-form local restriction is natural in all coefficient maps**
`N₀ ⊗ ℤ[G_n] ⟶ N₁ ⊗ ℤ[G_n]` (not only those of the form `f ⊗ ℤ[G_n]`). -/
theorem katoR1LocT_psiRes {N₀ N₁ : DiscreteGMod (katoGTOmega ≃ₐ[ℚ] katoGTOmega)}
    (f : (galCoindTensor (katoGBQ n) (katoGBQ_continuous n)).obj N₀ ⟶
      (galCoindTensor (katoGBQ n) (katoGBQ_continuous n)).obj N₁) :
    katoR1LocT M q n N₀ ≫ (katoKLHq q).map (katoR1PsiRes n f) =
      (katoK16HqY ℚ M q).map ((katoKOSheaf M).map f) ≫ katoR1LocT M q n N₁ := by
  refine katoR1LocT_of_derived M q _ _ _ _ ?_
  have h1 := katoGPLocRes_naturality M f
  change _ ≫ katoGPLocRes M _ ≫ katoLCCoeffFun.map ((katoLCResTensorIso n).inv.app N₁) =
    (katoGPLocRes M _ ≫ katoLCCoeffFun.map ((katoLCResTensorIso n).inv.app N₀)) ≫
      katoLCCoeffFun.map (katoR1PsiRes n f)
  rw [reassoc_of% h1, Category.assoc, ← Functor.map_comp, katoR1PsiRes, Iso.inv_hom_id_app_assoc,
    Functor.map_comp]
  rfl

end Res

/-! ## The twisted coefficient maps -/

section Coeff

variable (ψb : FullGroup 1 →* ℤˣ) (ψ : (katoGTOmega ≃ₐ[ℚ] katoGTOmega) →* ℤˣ)
  (hψ : ∀ σ, ψ σ = ψb (deltaCChi 1 (katoGBQ 1 σ)))
  (T : Type) [AddCommGroup T] [Module ℤ_[2] T]
  (ρ₀ ρ₁ : (katoGTOmega ≃ₐ[ℚ] katoGTOmega) →* (T →ₗ[ℤ_[2]] T))
  (hρ : ∀ σ, ρ₁ σ = (((ψ σ : ℤˣ) : ℤ) : ℤ_[2]) • ρ₀ σ)
  (hc₀ : KatoContinuous T ρ₀) (hc₁ : KatoContinuous T ρ₁)

/-- `Φ_ψ` followed by the reverse twist is the identity. -/
theorem katoR1PsiPhi_comp_symm (n m : ℕ) (hn : 1 ≤ n ∨ m = 0) :
    katoPsiPhi ψb ψ hψ T ρ₀ ρ₁ hρ hc₀ hc₁ n m hn ≫
        katoPsiPhi ψb ψ hψ T ρ₁ ρ₀ (fun σ => katoPsi_hρ_symm ψ T ρ₀ ρ₁ hρ σ) hc₁ hc₀ n m hn =
      𝟙 _ := by
  ext f
  revert f
  intro (f : katoTowG n → katoNATLevel T ρ₀ m)
  funext x
  change katoPsiCG ψb n x • katoTwCast T m ρ₁ ρ₀ (katoPsiCG ψb n x • katoTwCast T m ρ₀ ρ₁ (f x)) =
    f x
  rw [map_zsmul, katoTwCast_cast, smul_smul, katoPsiCG_mul_self, one_smul]

/-- `ψ̄(χ(x⁻¹)) = ψ̄(χ(x))`. -/
theorem katoR1PsiCG_inv (n : ℕ) (x : katoTowG n) : katoPsiCG ψb n x⁻¹ = katoPsiCG ψb n x := by
  rw [katoPsiCG, katoPsiCG, map_inv, katoPsiC_inv]

/-- The reverse twist on `katoPsiTwH`: a left inverse. -/
theorem katoR1PsiTwH_symm (q : ℕ) (M : ℕ) [NeZero M] (x : katoNATH M T ρ₀ hc₀ q) :
    katoPsiTwH M q ψb ψ hψ T ρ₁ ρ₀ (fun σ => katoPsi_hρ_symm ψ T ρ₀ ρ₁ hρ σ) hc₁ hc₀
        (katoPsiTwH M q ψb ψ hψ T ρ₀ ρ₁ hρ hc₀ hc₁ x) = x := by
  apply katoTwE_injective M q T ρ₀ hc₀
  change katoTwE M q T ρ₀ hc₀ (katoTwEInv M q T ρ₀ hc₀ (katoPsiThetaD M q ψb ψ hψ T ρ₁ ρ₀
      (fun σ => katoPsi_hρ_symm ψ T ρ₀ ρ₁ hρ σ) hc₁ hc₀ (katoTwE M q T ρ₁ hc₁
        (katoTwEInv M q T ρ₁ hc₁ (katoPsiThetaD M q ψb ψ hψ T ρ₀ ρ₁ hρ hc₀ hc₁
          (katoTwE M q T ρ₀ hc₀ x)))))) = katoTwE M q T ρ₀ hc₀ x
  rw [katoTwE_inv, katoTwE_inv]
  apply Subtype.ext
  funext k
  change (katoPsiTheta M q ψb ψ hψ T ρ₁ ρ₀ (fun σ => katoPsi_hρ_symm ψ T ρ₀ ρ₁ hρ σ) hc₁ hc₀ k k
      (katoPsi_diag_hn k)).hom ((katoPsiTheta M q ψb ψ hψ T ρ₀ ρ₁ hρ hc₀ hc₁ k k
        (katoPsi_diag_hn k)).hom ((katoTwE M q T ρ₀ hc₀ x).1 k)) = (katoTwE M q T ρ₀ hc₀ x).1 k
  have e : katoPsiTheta M q ψb ψ hψ T ρ₀ ρ₁ hρ hc₀ hc₁ k k (katoPsi_diag_hn k) ≫
      katoPsiTheta M q ψb ψ hψ T ρ₁ ρ₀ (fun σ => katoPsi_hρ_symm ψ T ρ₀ ρ₁ hρ σ) hc₁ hc₀ k k
        (katoPsi_diag_hn k) = 𝟙 _ := by
    rw [katoPsiTheta, katoPsiTheta, ← Functor.map_comp, ← Functor.map_comp,
      katoR1PsiPhi_comp_symm, CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id]
  exact congrArg (fun g => g.hom ((katoTwE M q T ρ₀ hc₀ x).1 k)) e

/-- **`katoPsiTwH` is bijective** (its inverse is the reverse twist). -/
theorem katoR1PsiTwH_bijective (q : ℕ) (M : ℕ) [NeZero M] :
    Function.Bijective (katoPsiTwH M q ψb ψ hψ T ρ₀ ρ₁ hρ hc₀ hc₁) :=
  ⟨katoPsiTwH_injective M q ψb ψ hψ T ρ₀ ρ₁ hρ hc₀ hc₁, fun z =>
    ⟨katoPsiTwH M q ψb ψ hψ T ρ₁ ρ₀ (fun σ => katoPsi_hρ_symm ψ T ρ₀ ρ₁ hρ σ) hc₁ hc₀ z,
      katoR1PsiTwH_symm ψb ψ hψ T ρ₁ ρ₀ (fun σ => katoPsi_hρ_symm ψ T ρ₀ ρ₁ hρ σ) hc₁ hc₀ q M z⟩⟩

end Coeff

section Twist

variable (E : WeierstrassCurve ℚ) [E.IsElliptic]

/-- `T(χ)/2ᵐ ≅ A_m = katoKLA E χ hχ m`, the tower isomorphism of `katoR1TateEquiv`. -/
abbrev katoR1PsiTowerIso (χ : Gal(Qb/ℚ) →* ℤˣ) (hχ : IsOpen (χ.ker : Set Gal(Qb/ℚ)))
    (hc : KatoContinuous (ellTate E Qb) (katoRTTwistRep E χ)) (m : ℕ) :
    katoNATA (ellTate E Qb) (katoRTTwistRep E χ) hc m ≅ katoKLA E χ hχ m :=
  katoNATowerIso E χ hχ (ellTate E Qb) (katoRTTwistRep E χ) (katoRTLevelEquiv E χ hχ)
    (fun m σ t => katoRTLevelEquiv_equivariant E χ hχ m σ t) hc m

theorem katoR1PsiTowerIso_comm (χ : Gal(Qb/ℚ) →* ℤˣ) (hχ : IsOpen (χ.ker : Set Gal(Qb/ℚ)))
    (hc : KatoContinuous (ellTate E Qb) (katoRTTwistRep E χ)) (m : ℕ) :
    (katoR1PsiTowerIso E χ hχ hc (m + 1)).hom ≫ katoKLτA E χ hχ m =
      katoNATτ (ellTate E Qb) (katoRTTwistRep E χ) hc m ≫ (katoR1PsiTowerIso E χ hχ hc m).hom :=
  katoNATowerIso_comm E χ hχ (ellTate E Qb) (katoRTTwistRep E χ) (katoRTLevelEquiv E χ hχ)
    (fun m σ t => katoRTLevelEquiv_equivariant E χ hχ m σ t)
    (fun m t => katoRT_concτA_proj E χ hχ m t) hc m

theorem katoR1PsiTowerIso_comm_inv (χ : Gal(Qb/ℚ) →* ℤˣ) (hχ : IsOpen (χ.ker : Set Gal(Qb/ℚ)))
    (hc : KatoContinuous (ellTate E Qb) (katoRTTwistRep E χ)) (m : ℕ) :
    katoKLτA E χ hχ m ≫ (katoR1PsiTowerIso E χ hχ hc m).inv =
      (katoR1PsiTowerIso E χ hχ hc (m + 1)).inv ≫ katoNATτ (ellTate E Qb) (katoRTTwistRep E χ) hc m := by
  refine (Iso.eq_inv_comp _).mpr ?_
  exact (Category.assoc _ _ _).symm.trans
    ((congrArg (· ≫ (katoR1PsiTowerIso E χ hχ hc m).inv) (katoR1PsiTowerIso_comm E χ hχ hc m)).trans
      ((Category.assoc _ _ _).trans ((congrArg (katoNATτ (ellTate E Qb) (katoRTTwistRep E χ) hc m ≫ ·)
        (katoR1PsiTowerIso E χ hχ hc m).hom_inv_id).trans (Category.comp_id _))))

variable (ψb : FullGroup 1 →* ℤˣ) (ψ : (katoGTOmega ≃ₐ[ℚ] katoGTOmega) →* ℤˣ)
  (hψ : ∀ σ, ψ σ = ψb (deltaCChi 1 (katoGBQ 1 σ)))
  (χ₀ χ₁ : Gal(Qb/ℚ) →* ℤˣ) (hχ₀ : IsOpen (χ₀.ker : Set Gal(Qb/ℚ)))
  (hχ₁ : IsOpen (χ₁.ker : Set Gal(Qb/ℚ)))
  (hρ : ∀ σ, katoRTTwistRep E χ₁ σ = (((ψ σ : ℤˣ) : ℤ) : ℤ_[2]) • katoRTTwistRep E χ₀ σ)
  (hc₀ : KatoContinuous (ellTate E Qb) (katoRTTwistRep E χ₀))
  (hc₁ : KatoContinuous (ellTate E Qb) (katoRTTwistRep E χ₁))

/-- **`Φ_ψ` on the glue's coefficients**: `A_m(χ₀) ⊗ ℤ[G_n] ⟶ A_m(χ₁) ⊗ ℤ[G_n]`, the pointwise
twist `katoPsiPhi` transported along the tower isomorphisms. -/
def katoR1PsiCoeff (n m : ℕ) (hn : 1 ≤ n ∨ m = 0) :
    (galCoindTensor (katoGBQ n) (katoGBQ_continuous n)).obj (katoKLA E χ₀ hχ₀ m) ⟶
      (galCoindTensor (katoGBQ n) (katoGBQ_continuous n)).obj (katoKLA E χ₁ hχ₁ m) :=
  (galCoindTensor (katoGBQ n) (katoGBQ_continuous n)).map (katoR1PsiTowerIso E χ₀ hχ₀ hc₀ m).inv ≫
    katoPsiPhi ψb ψ hψ (ellTate E Qb) (katoRTTwistRep E χ₀) (katoRTTwistRep E χ₁) hρ hc₀ hc₁ n m
      hn ≫
    (galCoindTensor (katoGBQ n) (katoGBQ_continuous n)).map (katoR1PsiTowerIso E χ₁ hχ₁ hc₁ m).hom

theorem katoR1PsiCoeff_proj (n m : ℕ) (hn : 1 ≤ n ∨ m = 0) :
    (katoKOBProj n).app (katoKLA E χ₀ hχ₀ m) ≫ katoR1PsiCoeff E ψb ψ hψ χ₀ χ₁ hχ₀ hχ₁ hρ hc₀ hc₁ n m hn =
      katoR1PsiCoeff E ψb ψ hψ χ₀ χ₁ hχ₀ hχ₁ hρ hc₀ hc₁ (n + 1) m (Or.inl (by omega)) ≫
        (katoKOBProj n).app (katoKLA E χ₁ hχ₁ m) := by
  have h0 := (katoKOBProj n).naturality (katoR1PsiTowerIso E χ₀ hχ₀ hc₀ m).inv
  have h1 := (katoKOBProj n).naturality (katoR1PsiTowerIso E χ₁ hχ₁ hc₁ m).hom
  rw [katoR1PsiCoeff, katoR1PsiCoeff, ← reassoc_of% h0,
    reassoc_of% (katoPsiPhi_proj ψb ψ hψ (ellTate E Qb) (katoRTTwistRep E χ₀)
      (katoRTTwistRep E χ₁) hρ hc₀ hc₁ n m hn)]
  rw [← h1]
  simp only [Category.assoc]

theorem katoR1PsiCoeff_red (n m : ℕ) (hn : 1 ≤ n) :
    (galCoindTensor (katoGBQ n) (katoGBQ_continuous n)).map (katoKLτA E χ₀ hχ₀ m) ≫
        katoR1PsiCoeff E ψb ψ hψ χ₀ χ₁ hχ₀ hχ₁ hρ hc₀ hc₁ n m (Or.inl hn) =
      katoR1PsiCoeff E ψb ψ hψ χ₀ χ₁ hχ₀ hχ₁ hρ hc₀ hc₁ n (m + 1) (Or.inl hn) ≫
        (galCoindTensor (katoGBQ n) (katoGBQ_continuous n)).map (katoKLτA E χ₁ hχ₁ m) := by
  let G := galCoindTensor (katoGBQ n) (katoGBQ_continuous n)
  let e₀ := katoR1PsiTowerIso E χ₀ hχ₀ hc₀
  let e₁ := katoR1PsiTowerIso E χ₁ hχ₁ hc₁
  let Φ := katoPsiPhi ψb ψ hψ (ellTate E Qb) (katoRTTwistRep E χ₀) (katoRTTwistRep E χ₁) hρ hc₀ hc₁
  have hr := katoPsiPhi_red ψb ψ hψ (ellTate E Qb) (katoRTTwistRep E χ₀) (katoRTTwistRep E χ₁) hρ
    hc₀ hc₁ n m hn
  calc G.map (katoKLτA E χ₀ hχ₀ m) ≫ G.map (e₀ m).inv ≫ Φ n m (Or.inl hn) ≫ G.map (e₁ m).hom
      = G.map (katoKLτA E χ₀ hχ₀ m ≫ (e₀ m).inv) ≫ Φ n m (Or.inl hn) ≫ G.map (e₁ m).hom :=
        (Functor.map_comp_assoc _ _ _ _).symm
    _ = G.map ((e₀ (m + 1)).inv ≫ katoNATτ (ellTate E Qb) (katoRTTwistRep E χ₀) hc₀ m) ≫
          Φ n m (Or.inl hn) ≫ G.map (e₁ m).hom :=
        congrArg (fun g => G.map g ≫ Φ n m (Or.inl hn) ≫ G.map (e₁ m).hom)
          (katoR1PsiTowerIso_comm_inv E χ₀ hχ₀ hc₀ m)
    _ = G.map (e₀ (m + 1)).inv ≫ (G.map (katoNATτ (ellTate E Qb) (katoRTTwistRep E χ₀) hc₀ m) ≫
          Φ n m (Or.inl hn)) ≫ G.map (e₁ m).hom := by
        rw [Functor.map_comp, Category.assoc, Category.assoc]
    _ = G.map (e₀ (m + 1)).inv ≫ (Φ n (m + 1) (Or.inl hn) ≫
          G.map (katoNATτ (ellTate E Qb) (katoRTTwistRep E χ₁) hc₁ m)) ≫ G.map (e₁ m).hom :=
        congrArg (fun g => G.map (e₀ (m + 1)).inv ≫ g ≫ G.map (e₁ m).hom) hr
    _ = G.map (e₀ (m + 1)).inv ≫ Φ n (m + 1) (Or.inl hn) ≫
          G.map (katoNATτ (ellTate E Qb) (katoRTTwistRep E χ₁) hc₁ m ≫ (e₁ m).hom) := by
        rw [Functor.map_comp, Category.assoc]
    _ = G.map (e₀ (m + 1)).inv ≫ Φ n (m + 1) (Or.inl hn) ≫
          G.map ((e₁ (m + 1)).hom ≫ katoKLτA E χ₁ hχ₁ m) :=
        congrArg (fun g => G.map (e₀ (m + 1)).inv ≫ Φ n (m + 1) (Or.inl hn) ≫ G.map g)
          (katoR1PsiTowerIso_comm E χ₁ hχ₁ hc₁ m).symm
    _ = (G.map (e₀ (m + 1)).inv ≫ Φ n (m + 1) (Or.inl hn) ≫ G.map (e₁ (m + 1)).hom) ≫
          G.map (katoKLτA E χ₁ hχ₁ m) := by
        rw [Functor.map_comp]
        simp only [Category.assoc]

theorem katoR1PsiCoeff_translate (n m : ℕ) (hn : 1 ≤ n ∨ m = 0) (γ : katoTowG n) :
    katoR1PsiCoeff E ψb ψ hψ χ₀ χ₁ hχ₀ hχ₁ hρ hc₀ hc₁ n m hn ≫
        (galCoindTensorTranslate (katoGBQ n) (katoGBQ_continuous n) γ).app (katoKLA E χ₁ hχ₁ m) =
      katoPsiCG ψb n γ • ((galCoindTensorTranslate (katoGBQ n) (katoGBQ_continuous n) γ).app
        (katoKLA E χ₀ hχ₀ m) ≫ katoR1PsiCoeff E ψb ψ hψ χ₀ χ₁ hχ₀ hχ₁ hρ hc₀ hc₁ n m hn) := by
  have h0 := (galCoindTensorTranslate (katoGBQ n) (katoGBQ_continuous n) γ).naturality
    (katoR1PsiTowerIso E χ₀ hχ₀ hc₀ m).inv
  have h1 := (galCoindTensorTranslate (katoGBQ n) (katoGBQ_continuous n) γ).naturality
    (katoR1PsiTowerIso E χ₁ hχ₁ hc₁ m).hom
  rw [katoR1PsiCoeff, Category.assoc, Category.assoc]
  rw [h1, reassoc_of% (katoPsiPhi_translate ψb ψ hψ (ellTate E Qb) (katoRTTwistRep E χ₀)
      (katoRTTwistRep E χ₁) hρ hc₀ hc₁ n m hn γ), Preadditive.zsmul_comp, Preadditive.comp_zsmul]
  simp only [Category.assoc]
  rw [reassoc_of% h0]

theorem katoR1PsiCoeff_comp_symm (n m : ℕ) (hn : 1 ≤ n ∨ m = 0) :
    katoR1PsiCoeff E ψb ψ hψ χ₀ χ₁ hχ₀ hχ₁ hρ hc₀ hc₁ n m hn ≫
        katoR1PsiCoeff E ψb ψ hψ χ₁ χ₀ hχ₁ hχ₀
          (fun σ => katoPsi_hρ_symm ψ (ellTate E Qb) (katoRTTwistRep E χ₀) (katoRTTwistRep E χ₁)
            hρ σ) hc₁ hc₀ n m hn = 𝟙 _ := by
  rw [katoR1PsiCoeff, katoR1PsiCoeff]
  simp only [Category.assoc]
  rw [← Functor.map_comp_assoc, Iso.hom_inv_id, CategoryTheory.Functor.map_id, Category.id_comp,
    reassoc_of% (katoR1PsiPhi_comp_symm ψb ψ hψ (ellTate E Qb) (katoRTTwistRep E χ₀)
      (katoRTTwistRep E χ₁) hρ hc₀ hc₁ n m hn), ← Functor.map_comp, Iso.inv_hom_id,
    CategoryTheory.Functor.map_id]

/-! ## The local levels -/

variable (q : ℕ)

/-- **The twist on the local coefficient level** `(n, m)`:
`H^q(Spec ℚ₂, (Res_ι A_m(χ₀) ⊗ ℤ[G_n])~) ⟶ H^q(Spec ℚ₂, (Res_ι A_m(χ₁) ⊗ ℤ[G_n])~)`. -/
def katoR1PsiLocLevel (n m : ℕ) (hn : 1 ≤ n ∨ m = 0) :
    katoKLOursLevel q (katoKLB E χ₀ hχ₀) n m ⟶ katoKLOursLevel q (katoKLB E χ₁ hχ₁) n m :=
  (katoKLHq q).map (katoR1PsiRes n (katoR1PsiCoeff E ψb ψ hψ χ₀ χ₁ hχ₀ hχ₁ hρ hc₀ hc₁ n m hn))

theorem katoR1PsiLocLevel_tn (n m : ℕ) (hn : 1 ≤ n ∨ m = 0)
    (y : katoKLOursLevel q (katoKLB E χ₀ hχ₀) (n + 1) m) :
    (katoR1PsiLocLevel E ψb ψ hψ χ₀ χ₁ hχ₀ hχ₁ hρ hc₀ hc₁ q n m hn).hom
        (katoKLOursTn q (katoKLB E χ₀ hχ₀) n m y) =
      katoKLOursTn q (katoKLB E χ₁ hχ₁) n m
        ((katoR1PsiLocLevel E ψb ψ hψ χ₀ χ₁ hχ₀ hχ₁ hρ hc₀ hc₁ q (n + 1) m (Or.inl (by omega))).hom
          y) :=
  katoKL_lvl_comp (katoKLHq q) (katoR1PsiRes_proj n _ _
    (katoR1PsiCoeff_proj E ψb ψ hψ χ₀ χ₁ hχ₀ hχ₁ hρ hc₀ hc₁ n m hn)) y

theorem katoR1PsiLocLevel_tm (n m : ℕ) (hn : 1 ≤ n)
    (y : katoKLOursLevel q (katoKLB E χ₀ hχ₀) n (m + 1)) :
    (katoR1PsiLocLevel E ψb ψ hψ χ₀ χ₁ hχ₀ hχ₁ hρ hc₀ hc₁ q n m (Or.inl hn)).hom
        (katoKLOursTm q (katoKLB E χ₀ hχ₀) (katoKLu E χ₀ hχ₀) n m y) =
      katoKLOursTm q (katoKLB E χ₁ hχ₁) (katoKLu E χ₁ hχ₁) n m
        ((katoR1PsiLocLevel E ψb ψ hψ χ₀ χ₁ hχ₀ hχ₁ hρ hc₀ hc₁ q n (m + 1) (Or.inl hn)).hom y) :=
  katoKL_lvl_comp (katoKLHq q) (katoR1PsiRes_coeff n _ _ _ _
    (katoR1PsiCoeff_red E ψb ψ hψ χ₀ χ₁ hχ₀ hχ₁ hρ hc₀ hc₁ n m hn)) y

/-- **Translation**: `g₁(γ) ∘ Θ = c(γ) · Θ ∘ g₀(γ)` (both sides act by translation by `γ⁻¹`). -/
theorem katoR1PsiLocLevel_act (n m : ℕ) (hn : 1 ≤ n ∨ m = 0) (γ : FullGroup n)
    (y : katoKLOursLevel q (katoKLB E χ₀ hχ₀) n m) :
    katoKLOursG q (katoKLB E χ₁ hχ₁) n m γ
        ((katoR1PsiLocLevel E ψb ψ hψ χ₀ χ₁ hχ₀ hχ₁ hρ hc₀ hc₁ q n m hn).hom y) =
      katoPsiCG ψb n ((deltaCChi n).symm γ) •
        (katoR1PsiLocLevel E ψb ψ hψ χ₀ χ₁ hχ₀ hχ₁ hρ hc₀ hc₁ q n m hn).hom
          (katoKLOursG q (katoKLB E χ₀ hχ₀) n m γ y) := by
  rw [katoKLOursG, katoKLOursG, katoKOGroupHom_apply, katoKOGroupHom_apply, katoR1PsiLocLevel,
    ← AddCommGrpCat.comp_apply, ← AddCommGrpCat.comp_apply, ← Functor.map_comp, ← Functor.map_comp,
    katoR1PsiRes_translate n _ _ _
      (katoR1PsiCoeff_translate E ψb ψ hψ χ₀ χ₁ hχ₀ hχ₁ hρ hc₀ hc₁ n m hn _),
    Functor.map_zsmul, katoR1PsiCG_inv]
  rfl

/-- **The `ℤ/2^m[G_n]`-actions**: `Θ ∘ a = twist(a) ∘ Θ`. -/
theorem katoR1PsiLocLevel_levelAct (n m : ℕ) (hn : 1 ≤ n ∨ m = 0)
    (a : MonoidAlgebra (ZMod (2 ^ m)) (FullGroup n))
    (y : katoKLOursLevel q (katoKLB E χ₀ hχ₀) n m) :
    (katoR1PsiLocLevel E ψb ψ hψ χ₀ χ₁ hχ₀ hχ₁ hρ hc₀ hc₁ q n m hn).hom
        (katoKOLevelAct m (katoKLOurs_torsion q (katoKLB_tors E χ₀ hχ₀) n m)
          (katoKLOursG q (katoKLB E χ₀ hχ₀) n m) a y) =
      katoKOLevelAct m (katoKLOurs_torsion q (katoKLB_tors E χ₁ hχ₁) n m)
        (katoKLOursG q (katoKLB E χ₁ hχ₁) n m) (katoTwistBy (katoPsiNu ψb n m) a)
        ((katoR1PsiLocLevel E ψb ψ hψ χ₀ χ₁ hχ₀ hχ₁ hρ hc₀ hc₁ q n m hn).hom y) := by
  induction a using MonoidAlgebra.induction_linear with
  | zero =>
    rw [map_zero, map_zero]
    exact map_zero _
  | add a b ha hb =>
    rw [map_add, map_add, map_add]
    change (katoR1PsiLocLevel E ψb ψ hψ χ₀ χ₁ hχ₀ hχ₁ hρ hc₀ hc₁ q n m hn).hom (_ + _) = _ + _
    rw [map_add]
    exact congrArg₂ (· + ·) ha hb
  | single γ r =>
    rw [katoTwistBy_single, katoKOLevelAct_single, katoKOLevelAct_single, map_nsmul,
      katoR1PsiLocLevel_act]
    have hc : katoPsiCG ψb n ((deltaCChi n).symm γ) = (katoPsiC ψb n γ : ℤ) := by
      rw [katoPsiCG, MulEquiv.apply_symm_apply]
    rw [hc, ← natCast_zsmul, ← natCast_zsmul, smul_smul]
    refine katoPsi_zsmul_congr (katoKLOurs_torsion q (katoKLB_tors E χ₁ hχ₁) n m) ?_ _
    rw [Int.cast_mul, Int.cast_natCast, Int.cast_natCast, ZMod.natCast_zmod_val,
      ZMod.natCast_zmod_val, katoPsiNu_apply, mul_assoc, ← Int.cast_mul, katoPsi_units_mul_self,
      Int.cast_one, mul_one]

theorem katoR1PsiLocLevel_comp_symm (n m : ℕ) (hn : 1 ≤ n ∨ m = 0)
    (y : katoKLOursLevel q (katoKLB E χ₀ hχ₀) n m) :
    (katoR1PsiLocLevel E ψb ψ hψ χ₁ χ₀ hχ₁ hχ₀
        (fun σ => katoPsi_hρ_symm ψ (ellTate E Qb) (katoRTTwistRep E χ₀) (katoRTTwistRep E χ₁)
          hρ σ) hc₁ hc₀ q n m hn).hom
      ((katoR1PsiLocLevel E ψb ψ hψ χ₀ χ₁ hχ₀ hχ₁ hρ hc₀ hc₁ q n m hn).hom y) = y := by
  rw [katoR1PsiLocLevel, katoR1PsiLocLevel, ← AddCommGrpCat.comp_apply, ← Functor.map_comp,
    katoR1PsiRes_comp, katoR1PsiCoeff_comp_symm, katoR1PsiRes_id, CategoryTheory.Functor.map_id]
  rfl

/-! ## The local diagonal limits -/

/-- The diagonal limit of the local coefficient form for `χ`. -/
abbrev katoR1LocDiag (χ : Gal(Qb/ℚ) →* ℤˣ) (hχ : IsOpen (χ.ker : Set Gal(Qb/ℚ))) :=
  dblDiag (katoKODblFunctor (katoKLOurs_compat q (katoKLu E χ hχ) (katoKLB_tors E χ hχ))
    (katoKLD_ours_comm q (katoKLu E χ hχ)))

/-- **`𝐇^q_loc,Kato` in the diagonal coefficient form** (`katoKLHIso`, then the diagonal). -/
def katoR1LocE (χ : Gal(Qb/ℚ) →* ℤˣ) (hχ : IsOpen (χ.ker : Set Gal(Qb/ℚ))) :
    katoKLHlocKato E χ hχ q ≃ₗ[fullIwasawaRing] katoR1LocDiag E q χ hχ :=
  (katoKLHIso q (katoKLu E χ hχ) (katoKLB_tors E χ hχ)).toLinearEquiv.trans (katoKODDiagEquiv _ _)

omit [E.IsElliptic] in
theorem katoR1LocE_apply (χ : Gal(Qb/ℚ) →* ℤˣ) (hχ : IsOpen (χ.ker : Set Gal(Qb/ℚ)))
    (y : katoKLHlocKato E χ hχ q) (k : ℕ) :
    (katoR1LocE E q χ hχ y).1 k = (katoKLPsiIso q k (katoKLB E χ hχ k)).hom
      ((y : katoKLH q (katoKLB E χ hχ) (katoKLu E χ hχ)).1 k k) :=
  rfl

/-- **The induced map of local diagonal limits.** -/
def katoR1PsiLocD (y : katoR1LocDiag E q χ₀ hχ₀) : katoR1LocDiag E q χ₁ hχ₁ :=
  ⟨fun k => (katoR1PsiLocLevel E ψb ψ hψ χ₀ χ₁ hχ₀ hχ₁ hρ hc₀ hc₁ q k k (katoPsi_diag_hn k)).hom
      (y.1 k),
    (mem_seqLim _).mpr fun k => by
      have hy := (katoKODbl_diagStep _ _ k _).symm.trans ((mem_seqLim _).mp y.2 k)
      refine (katoKODbl_diagStep _ _ k _).trans ?_
      change katoKLOursTn q (katoKLB E χ₁ hχ₁) k k (katoKLOursTm q (katoKLB E χ₁ hχ₁)
          (katoKLu E χ₁ hχ₁) (k + 1) k ((katoR1PsiLocLevel E ψb ψ hψ χ₀ χ₁ hχ₀ hχ₁ hρ hc₀ hc₁ q
            (k + 1) (k + 1) (katoPsi_diag_hn (k + 1))).hom (y.1 (k + 1)))) =
        (katoR1PsiLocLevel E ψb ψ hψ χ₀ χ₁ hχ₀ hχ₁ hρ hc₀ hc₁ q k k (katoPsi_diag_hn k)).hom
          (y.1 k)
      exact ((congrArg (katoKLOursTn q (katoKLB E χ₁ hχ₁) k k)
        (katoR1PsiLocLevel_tm E ψb ψ hψ χ₀ χ₁ hχ₀ hχ₁ hρ hc₀ hc₁ q (k + 1) k (by omega)
          (y.1 (k + 1))).symm).trans
          (katoR1PsiLocLevel_tn E ψb ψ hψ χ₀ χ₁ hχ₀ hχ₁ hρ hc₀ hc₁ q k k (katoPsi_diag_hn k)
            _).symm).trans (congrArg _ hy)⟩

theorem katoR1PsiLocD_add (y y' : katoR1LocDiag E q χ₀ hχ₀) :
    katoR1PsiLocD E ψb ψ hψ χ₀ χ₁ hχ₀ hχ₁ hρ hc₀ hc₁ q (y + y') =
      katoR1PsiLocD E ψb ψ hψ χ₀ χ₁ hχ₀ hχ₁ hρ hc₀ hc₁ q y +
        katoR1PsiLocD E ψb ψ hψ χ₀ χ₁ hχ₀ hχ₁ hρ hc₀ hc₁ q y' :=
  Subtype.ext (funext fun _ => map_add _ _ _)

theorem katoR1PsiLocD_smul (l : fullIwasawaRing) (y : katoR1LocDiag E q χ₀ hχ₀) :
    katoR1PsiLocD E ψb ψ hψ χ₀ χ₁ hχ₀ hχ₁ hρ hc₀ hc₁ q (l • y) =
      katoPsiTau ψb l • katoR1PsiLocD E ψb ψ hψ χ₀ χ₁ hχ₀ hχ₁ hρ hc₀ hc₁ q y := by
  apply Subtype.ext
  funext k
  change (katoR1PsiLocLevel E ψb ψ hψ χ₀ χ₁ hχ₀ hχ₁ hρ hc₀ hc₁ q k k (katoPsi_diag_hn k)).hom
      (katoKOLevelAct k (katoKLOurs_torsion q (katoKLB_tors E χ₀ hχ₀) k k)
        (katoKLOursG q (katoKLB E χ₀ hχ₀) k k) (katoKOTheta k k l) (y.1 k)) =
    katoKOLevelAct k (katoKLOurs_torsion q (katoKLB_tors E χ₁ hχ₁) k k)
      (katoKLOursG q (katoKLB E χ₁ hχ₁) k k) (katoKOTheta k k (katoPsiTau ψb l))
      ((katoR1PsiLocLevel E ψb ψ hψ χ₀ χ₁ hχ₀ hχ₁ hρ hc₀ hc₁ q k k (katoPsi_diag_hn k)).hom (y.1 k))
  refine (katoR1PsiLocLevel_levelAct E ψb ψ hψ χ₀ χ₁ hχ₀ hχ₁ hρ hc₀ hc₁ q k k _ _ _).trans ?_
  exact congrArg (fun a => katoKOLevelAct k (katoKLOurs_torsion q (katoKLB_tors E χ₁ hχ₁) k k)
      (katoKLOursG q (katoKLB E χ₁ hχ₁) k k) a
        ((katoR1PsiLocLevel E ψb ψ hψ χ₀ χ₁ hχ₀ hχ₁ hρ hc₀ hc₁ q k k (katoPsi_diag_hn k)).hom
          (y.1 k)))
    (katoPsiTau_theta ψb k l).symm

theorem katoR1PsiLocD_symm (y : katoR1LocDiag E q χ₀ hχ₀) :
    katoR1PsiLocD E ψb ψ hψ χ₁ χ₀ hχ₁ hχ₀
        (fun σ => katoPsi_hρ_symm ψ (ellTate E Qb) (katoRTTwistRep E χ₀) (katoRTTwistRep E χ₁)
          hρ σ) hc₁ hc₀ q (katoR1PsiLocD E ψb ψ hψ χ₀ χ₁ hχ₀ hχ₁ hρ hc₀ hc₁ q y) = y :=
  Subtype.ext (funext fun k =>
    katoR1PsiLocLevel_comp_symm E ψb ψ hψ χ₀ χ₁ hχ₀ hχ₁ hρ hc₀ hc₁ q k k _ (y.1 k))

/-! ## The local twist -/

/-- **The ψ-twist on Kato's local object** `𝐇²_loc,Kato(χ₀) → 𝐇²_loc,Kato(χ₁)`: the pointwise
twist `Φ_ψ` through `Res_ι` on the local coefficient levels, read through `katoKLHIso` and the
diagonal; `katoPsiTau`-semilinear. -/
def katoR1PsiLoc :
    katoKLHlocKato E χ₀ hχ₀ 2 →ₛₗ[(katoPsiTau ψb : fullIwasawaRing →+* fullIwasawaRing)]
      katoKLHlocKato E χ₁ hχ₁ 2 where
  toFun y := (katoR1LocE E 2 χ₁ hχ₁).symm
    (katoR1PsiLocD E ψb ψ hψ χ₀ χ₁ hχ₀ hχ₁ hρ hc₀ hc₁ 2 (katoR1LocE E 2 χ₀ hχ₀ y))
  map_add' y y' := by
    rw [LinearEquiv.map_add, katoR1PsiLocD_add, LinearEquiv.map_add]
  map_smul' l y := by
    rw [LinearEquiv.map_smul, katoR1PsiLocD_smul, LinearEquiv.map_smul]
    rfl

theorem katoR1LocE_psiLoc (y : katoKLHlocKato E χ₀ hχ₀ 2) :
    katoR1LocE E 2 χ₁ hχ₁ (katoR1PsiLoc E ψb ψ hψ χ₀ χ₁ hχ₀ hχ₁ hρ hc₀ hc₁ y) =
      katoR1PsiLocD E ψb ψ hψ χ₀ χ₁ hχ₀ hχ₁ hρ hc₀ hc₁ 2 (katoR1LocE E 2 χ₀ hχ₀ y) :=
  LinearEquiv.apply_symm_apply _ _

theorem katoR1PsiLoc_symm (y : katoKLHlocKato E χ₀ hχ₀ 2) :
    katoR1PsiLoc E ψb ψ hψ χ₁ χ₀ hχ₁ hχ₀
        (fun σ => katoPsi_hρ_symm ψ (ellTate E Qb) (katoRTTwistRep E χ₀) (katoRTTwistRep E χ₁)
          hρ σ) hc₁ hc₀ (katoR1PsiLoc E ψb ψ hψ χ₀ χ₁ hχ₀ hχ₁ hρ hc₀ hc₁ y) = y := by
  apply (katoR1LocE E 2 χ₀ hχ₀).injective
  rw [katoR1LocE_psiLoc, katoR1LocE_psiLoc, katoR1PsiLocD_symm]

theorem katoR1PsiLoc_injective :
    Function.Injective (katoR1PsiLoc E ψb ψ hψ χ₀ χ₁ hχ₀ hχ₁ hρ hc₀ hc₁) := fun y y' h => by
  rw [← katoR1PsiLoc_symm E ψb ψ hψ χ₀ χ₁ hχ₀ hχ₁ hρ hc₀ hc₁ y,
    ← katoR1PsiLoc_symm E ψb ψ hψ χ₀ χ₁ hχ₀ hχ₁ hρ hc₀ hc₁ y', h]

/-- **`katoR1PsiLoc` is bijective** (its inverse is the reverse twist). -/
theorem katoR1PsiLoc_bijective :
    Function.Bijective (katoR1PsiLoc E ψb ψ hψ χ₀ χ₁ hχ₀ hχ₁ hρ hc₀ hc₁) :=
  ⟨katoR1PsiLoc_injective E ψb ψ hψ χ₀ χ₁ hχ₀ hχ₁ hρ hc₀ hc₁, fun z =>
    ⟨katoR1PsiLoc E ψb ψ hψ χ₁ χ₀ hχ₁ hχ₀
        (fun σ => katoPsi_hρ_symm ψ (ellTate E Qb) (katoRTTwistRep E χ₀) (katoRTTwistRep E χ₁)
          hρ σ) hc₁ hc₀ z,
      katoR1PsiLoc_symm E ψb ψ hψ χ₁ χ₀ hχ₁ hχ₀
        (fun σ => katoPsi_hρ_symm ψ (ellTate E Qb) (katoRTTwistRep E χ₀) (katoRTTwistRep E χ₁)
          hρ σ) hc₁ hc₀ z⟩⟩

/-! ## Compatibility with Kato's localisation map -/

variable (M : ℕ) [NeZero M]

/-- `katoR1LocTate` on the diagonal: the coefficient-form local restriction of the diagonal
coefficient form `katoTwE`, after the tower isomorphism. -/
theorem katoR1LocE_locTate (χ : Gal(Qb/ℚ) →* ℤˣ) (hχ : IsOpen (χ.ker : Set Gal(Qb/ℚ)))
    (hc : KatoContinuous (ellTate E Qb) (katoRTTwistRep E χ))
    (w : katoNATH M (ellTate E Qb) (katoRTTwistRep E χ) hc 2) (k : ℕ) :
    (katoR1LocE E 2 χ hχ (katoR1LocTate M E χ hχ hc w)).1 k =
      katoR1LocT M 2 k (katoKLA E χ hχ k) (((katoK16HqY ℚ M 2).map ((katoKOSheaf M).map
        ((galCoindTensor (katoGBQ k) (katoGBQ_continuous k)).map
          (katoR1PsiTowerIso E χ hχ hc k).hom))).hom
        ((katoTwE M 2 (ellTate E Qb) (katoRTTwistRep E χ) hc w).1 k)) := by
  have h := congrArg (fun g => g.hom ((w : katoKOH M 2
    (katoNATA (ellTate E Qb) (katoRTTwistRep E χ) hc)
    (katoNATτ (ellTate E Qb) (katoRTTwistRep E χ) hc)).1 k k))
    (katoKOPsiIso_naturality M 2 k (katoR1PsiTowerIso E χ hχ hc k).hom)
  simp only [AddCommGrpCat.hom_comp, AddMonoidHom.coe_comp, Function.comp_apply] at h
  change (katoKLPsiIso 2 k (katoKLB E χ hχ k)).hom ((katoKLPsiIso 2 k (katoKLB E χ hχ k)).inv
      (katoR1LocT M 2 k (katoKLA E χ hχ k) ((katoKOPsiIso M 2 k (katoKLA E χ hχ k)).hom
        ((katoKOKatoMap M 2 k ((katoKOSheaf M).map (katoR1PsiTowerIso E χ hχ hc k).hom)).hom
          ((w : katoKOH M 2 (katoNATA (ellTate E Qb) (katoRTTwistRep E χ) hc)
            (katoNATτ (ellTate E Qb) (katoRTTwistRep E χ) hc)).1 k k))))) = _
  rw [← AddCommGrpCat.comp_apply, Iso.inv_hom_id, AddCommGrpCat.id_apply, h]
  rfl

omit [E.IsElliptic] in
theorem katoR1TwE_psiTwH (x : katoNATH M (ellTate E Qb) (katoRTTwistRep E χ₀) hc₀ 2) (k : ℕ) :
    (katoTwE M 2 (ellTate E Qb) (katoRTTwistRep E χ₁) hc₁
        (katoPsiTwH M 2 ψb ψ hψ (ellTate E Qb) (katoRTTwistRep E χ₀) (katoRTTwistRep E χ₁) hρ hc₀
          hc₁ x)).1 k =
      (katoPsiTheta M 2 ψb ψ hψ (ellTate E Qb) (katoRTTwistRep E χ₀) (katoRTTwistRep E χ₁) hρ hc₀
          hc₁ k k (katoPsi_diag_hn k)).hom
        ((katoTwE M 2 (ellTate E Qb) (katoRTTwistRep E χ₀) hc₀ x).1 k) := by
  change (katoTwE M 2 (ellTate E Qb) (katoRTTwistRep E χ₁) hc₁
      (katoTwEInv M 2 (ellTate E Qb) (katoRTTwistRep E χ₁) hc₁
        (katoPsiThetaD M 2 ψb ψ hψ (ellTate E Qb) (katoRTTwistRep E χ₀) (katoRTTwistRep E χ₁) hρ
          hc₀ hc₁ (katoTwE M 2 (ellTate E Qb) (katoRTTwistRep E χ₀) hc₀ x)))).1 k = _
  rw [katoTwE_inv]
  rfl

/-- **Kato's localisation intertwines the two ψ-twists**:
`katoR1LocTate hc₁ (katoPsiTwH x) = katoR1PsiLoc (katoR1LocTate hc₀ x)`. -/
theorem katoR1LocTate_psiTw (x : katoNATH M (ellTate E Qb) (katoRTTwistRep E χ₀) hc₀ 2) :
    katoR1LocTate M E χ₁ hχ₁ hc₁
        (katoPsiTwH M 2 ψb ψ hψ (ellTate E Qb) (katoRTTwistRep E χ₀) (katoRTTwistRep E χ₁) hρ hc₀
          hc₁ x) =
      katoR1PsiLoc E ψb ψ hψ χ₀ χ₁ hχ₀ hχ₁ hρ hc₀ hc₁ (katoR1LocTate M E χ₀ hχ₀ hc₀ x) := by
  apply (katoR1LocE E 2 χ₁ hχ₁).injective
  rw [katoR1LocE_psiLoc]
  apply Subtype.ext
  funext k
  have hL := katoR1LocE_locTate E M χ₁ hχ₁ hc₁ (katoPsiTwH M 2 ψb ψ hψ (ellTate E Qb)
    (katoRTTwistRep E χ₀) (katoRTTwistRep E χ₁) hρ hc₀ hc₁ x) k
  have hR := katoR1LocE_locTate E M χ₀ hχ₀ hc₀ x k
  have hT := katoR1TwE_psiTwH E ψb ψ hψ χ₀ χ₁ hρ hc₀ hc₁ M x k
  have hN := congrArg (fun g => g.hom (((katoK16HqY ℚ M 2).map ((katoKOSheaf M).map
      ((galCoindTensor (katoGBQ k) (katoGBQ_continuous k)).map
        (katoR1PsiTowerIso E χ₀ hχ₀ hc₀ k).hom))).hom
      ((katoTwE M 2 (ellTate E Qb) (katoRTTwistRep E χ₀) hc₀ x).1 k)))
    (katoR1LocT_psiRes k M 2 (katoR1PsiCoeff E ψb ψ hψ χ₀ χ₁ hχ₀ hχ₁ hρ hc₀ hc₁ k k
      (katoPsi_diag_hn k)))
  have hC : katoPsiPhi ψb ψ hψ (ellTate E Qb) (katoRTTwistRep E χ₀) (katoRTTwistRep E χ₁) hρ hc₀
        hc₁ k k (katoPsi_diag_hn k) ≫ (galCoindTensor (katoGBQ k) (katoGBQ_continuous k)).map
          (katoR1PsiTowerIso E χ₁ hχ₁ hc₁ k).hom =
      (galCoindTensor (katoGBQ k) (katoGBQ_continuous k)).map
          (katoR1PsiTowerIso E χ₀ hχ₀ hc₀ k).hom ≫
        katoR1PsiCoeff E ψb ψ hψ χ₀ χ₁ hχ₀ hχ₁ hρ hc₀ hc₁ k k (katoPsi_diag_hn k) := by
    rw [katoR1PsiCoeff]
    rw [← Functor.map_comp_assoc, Iso.hom_inv_id, CategoryTheory.Functor.map_id,
      Category.id_comp]
  have hH := katoKL_lvl_comp (katoKOSheaf M ⋙ katoK16HqY ℚ M 2) hC
    ((katoTwE M 2 (ellTate E Qb) (katoRTTwistRep E χ₀) hc₀ x).1 k)
  refine hL.trans (Eq.trans ?_ (congrArg (katoR1PsiLocLevel E ψb ψ hψ χ₀ χ₁ hχ₀ hχ₁ hρ hc₀ hc₁ 2
    k k (katoPsi_diag_hn k)).hom hR).symm)
  rw [hT]
  refine Eq.trans ?_ hN.symm
  exact congrArg (katoR1LocT M 2 k (katoKLA E χ₁ hχ₁ k)).hom hH

/-- **The kernel of Kato's localisation for `χ₁` is the ψ-twist of the one for `χ₀`**, as sets. -/
theorem katoR1LocTate_ker_psiTw :
    (LinearMap.ker (katoR1LocTate M E χ₁ hχ₁ hc₁) :
        Set (katoNATH M (ellTate E Qb) (katoRTTwistRep E χ₁) hc₁ 2)) =
      katoPsiTwH M 2 ψb ψ hψ (ellTate E Qb) (katoRTTwistRep E χ₀) (katoRTTwistRep E χ₁) hρ hc₀
          hc₁ '' (LinearMap.ker (katoR1LocTate M E χ₀ hχ₀ hc₀)) := by
  ext v
  constructor
  · intro hv
    obtain ⟨y, rfl⟩ := (katoR1PsiTwH_bijective ψb ψ hψ (ellTate E Qb) (katoRTTwistRep E χ₀)
      (katoRTTwistRep E χ₁) hρ hc₀ hc₁ 2 M).2 v
    refine ⟨y, ?_, rfl⟩
    have hv' : katoR1LocTate M E χ₁ hχ₁ hc₁ (katoPsiTwH M 2 ψb ψ hψ (ellTate E Qb)
        (katoRTTwistRep E χ₀) (katoRTTwistRep E χ₁) hρ hc₀ hc₁ y) = 0 := hv
    rw [katoR1LocTate_psiTw E ψb ψ hψ χ₀ χ₁ hχ₀ hχ₁ hρ hc₀ hc₁ M] at hv'
    refine katoR1PsiLoc_injective E ψb ψ hψ χ₀ χ₁ hχ₀ hχ₁ hρ hc₀ hc₁ ?_
    rw [hv', map_zero]
  · rintro ⟨y, hy, rfl⟩
    have hy' : katoR1LocTate M E χ₀ hχ₀ hc₀ y = 0 := hy
    change katoR1LocTate M E χ₁ hχ₁ hc₁ (katoPsiTwH M 2 ψb ψ hψ (ellTate E Qb)
      (katoRTTwistRep E χ₀) (katoRTTwistRep E χ₁) hρ hc₀ hc₁ y) = 0
    rw [katoR1LocTate_psiTw E ψb ψ hψ χ₀ χ₁ hχ₀ hχ₁ hρ hc₀ hc₁ M, hy', map_zero]

end Twist

end ZInQ.Manuscript.RC.KatoSupport
