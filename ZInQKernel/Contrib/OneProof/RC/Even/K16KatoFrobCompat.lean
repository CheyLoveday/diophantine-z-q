import ZInQKernel.Contrib.OneProof.RC.Even.K16KatoFieldAction
import ZInQKernel.Contrib.OneProof.RC.Even.K16KatoFieldConj
import ZInQKernel.Contrib.OneProof.RC.Even.K16KatoNorm812Shap

/-! # The Frobenius compatibility of the comparison map (C4)

* `katoCoindTransInv`, `katoCoindTrans_inv` : the evaluation `F ↦ (g ↦ F(g)(1))`, a left inverse of the
  transitivity map of coinduction; `katoLCGaloisShapiro_trans_inv` : Shapiro's isomorphism for `L ⊆ L₂` through
  `L ⊆ L₁ ⊆ L₂` (PROVED).
* `katoCRTMap` : the coefficient map `(A ⊗ ℤ[G_n]) ⟶ (T/2^k) ⊗ ℤ[(ℤ/m)ˣ]` (`A = (T ⊗ ℤ₂[(ℤ/D)ˣ])/2^k`,
  `m = 2^{n+2} D`) through which the comparison map `katoWorldToKato` factors (`katoCycCoef_worldToKato`, PROVED).
-/

open CategoryTheory
open ZInQ.Contrib.EtaleFieldGalois ZInQ.Contrib.KatoGaloisCoinduction

noncomputable section

namespace ZInQ.Manuscript.RC.KatoSupport

attribute [local instance] katoLCRes_preservesFiniteLimits katoLCRes_preservesFiniteColimits
  katoLCCoind_preservesFiniteLimits katoLCCoind_preservesFiniteColimits katoLCRes_additive
  katoLCCoind_additive

section TransInv

variable {G G₁ G₂ : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [Group G₁] [TopologicalSpace G₁] [IsTopologicalGroup G₁] [Group G₂] [TopologicalSpace G₂]
  (φ₁ : G₁ →* G) (φ₂₁ : G₂ →* G₁)
  [φ₁.range.FiniteIndex] [φ₂₁.range.FiniteIndex] [(φ₁.comp φ₂₁).range.FiniteIndex]
  (h₁ : IsOpenMap φ₁) (h₂₁ : IsOpenMap φ₂₁) (h₂ : IsOpenMap (φ₁.comp φ₂₁))

/-- `F ↦ (g ↦ F(g)(1))`, from `Coind_{G₁}^{G} Coind_{G₂}^{G₁} N` to `Coind_{G₂}^{G} N`. -/
def katoCoindTransInvFun (N : Action AddCommGrpCat G₂) :
    galCoindSubgroup φ₁ (galCoindObj φ₂₁ N) →+ galCoindSubgroup (φ₁.comp φ₂₁) N where
  toFun F := ⟨fun g => (F.1 g).1 1, fun h g => by
    change (F.1 (φ₁ (φ₂₁ h) * g)).1 1 = (N.ρ h).asHom.hom ((F.1 g).1 1)
    rw [F.2 (φ₂₁ h) g]
    change (F.1 g).1 (1 * φ₂₁ h) = _
    rw [one_mul, ← mul_one (φ₂₁ h)]
    exact (F.1 g).2 h 1⟩
  map_zero' := rfl
  map_add' _ _ := rfl

/-- **The evaluation map** `Coind_{G₁}^{G} ∘ Coind_{G₂}^{G₁} ⟶ Coind_{G₂}^{G}`, `F ↦ (g ↦ F(g)(1))`. -/
def katoCoindTransInv :
    galCoind φ₂₁ h₂₁ ⋙ galCoind φ₁ h₁ ⟶ galCoind (φ₁.comp φ₂₁) h₂ where
  app N := ObjectProperty.homMk
    { hom := AddCommGrpCat.ofHom (katoCoindTransInvFun φ₁ φ₂₁ N.obj)
      comm := fun σ => by
        ext F
        apply Subtype.ext
        funext g
        rfl }
  naturality N N' α := by
    ext F
    apply Subtype.ext
    funext g
    rfl

/-- The evaluation map is a left inverse of the transitivity map. -/
theorem katoCoindTrans_inv (N : DiscreteGMod G₂) :
    (katoCoindTrans φ₁ φ₂₁ h₁ h₂₁ h₂).app N ≫ (katoCoindTransInv φ₁ φ₂₁ h₁ h₂₁ h₂).app N = 𝟙 _ := by
  apply ObjectProperty.hom_ext
  apply Action.Hom.ext
  ext f
  apply Subtype.ext
  funext g
  change f.1 (φ₁ 1 * g) = f.1 g
  rw [map_one, one_mul]

end TransInv

section Fields

variable (L L₁ L₂ Ω : Type) [Field L] [Field L₁] [Field L₂] [Field Ω]
  [Algebra L L₁] [Algebra L₁ L₂] [Algebra L L₂] [Algebra L Ω] [Algebra L₁ Ω] [Algebra L₂ Ω]
  [IsScalarTower L L₁ Ω] [IsScalarTower L₁ L₂ Ω] [IsScalarTower L L₂ Ω] [IsSepClosed Ω]
  [Algebra.IsSeparable L Ω] [Algebra.IsSeparable L₁ Ω] [Algebra.IsSeparable L₂ Ω]
  [FiniteDimensional L L₁] [FiniteDimensional L₁ L₂] [FiniteDimensional L L₂]
  [Algebra.IsSeparable L L₁] [Algebra.IsSeparable L₁ L₂] [Algebra.IsSeparable L L₂]
  [(katoLCPhi L L₁ Ω).range.FiniteIndex] [(katoLCPhi L₁ L₂ Ω).range.FiniteIndex]
  [(katoLCPhi L L₂ Ω).range.FiniteIndex]

/-- The evaluation map `CoInd_{L₁}^{L} CoInd_{L₂}^{L₁} ⟶ CoInd_{L₂}^{L}` for `L ⊆ L₁ ⊆ L₂ ⊆ Ω`. -/
abbrev katoLCCoindTransInv :
    katoLCCoind L₁ L₂ Ω ⋙ katoLCCoind L L₁ Ω ⟶ katoLCCoind L L₂ Ω :=
  haveI : ((katoLCPhi L L₁ Ω).comp (katoLCPhi L₁ L₂ Ω)).range.FiniteIndex :=
    inferInstanceAs (katoLCPhi L L₂ Ω).range.FiniteIndex
  katoCoindTransInv (katoLCPhi L L₁ Ω) (katoLCPhi L₁ L₂ Ω) (katoLCPhi_isOpenMap L L₁ Ω)
    (katoLCPhi_isOpenMap L₁ L₂ Ω) (katoLCPhi_isOpenMap L L₂ Ω)

/-- **Shapiro's isomorphism for `L ⊆ L₂` through `L ⊆ L₁ ⊆ L₂`.** -/
theorem katoLCGaloisShapiro_trans_inv (N : DiscreteGMod (Ω ≃ₐ[L₂] Ω)) (n : ℕ)
    (x : Abelian.Ext (trivialZ (Ω ≃ₐ[L₂] Ω)) N n) :
    katoLCGaloisShapiro L L₂ Ω N n x =
      (katoLCGaloisShapiro L L₁ Ω ((katoLCCoind L₁ L₂ Ω).obj N) n (katoLCGaloisShapiro L₁ L₂ Ω N n x)).comp
        (Abelian.Ext.mk₀ ((katoLCCoindTransInv L L₁ L₂ Ω).app N)) (add_zero n) := by
  have : ((katoLCPhi L L₁ Ω).comp (katoLCPhi L₁ L₂ Ω)).range.FiniteIndex :=
    inferInstanceAs (katoLCPhi L L₂ Ω).range.FiniteIndex
  rw [katoLCGaloisShapiro_trans, Abelian.Ext.comp_assoc_of_third_deg_zero, Abelian.Ext.mk₀_comp_mk₀]
  erw [katoCoindTrans_inv]
  exact (Abelian.Ext.comp_mk₀_id _).symm

end Fields

/-- Composing with an isomorphism and its inverse in degree `0`. -/
theorem katoExt_comp_hom_inv {C : Type*} [Category C] [Abelian C] [HasExt C] {X Y Z : C} {n : ℕ}
    (a : Abelian.Ext X Y n) (e : Y ≅ Z) :
    (a.comp (Abelian.Ext.mk₀ e.hom) (add_zero n)).comp (Abelian.Ext.mk₀ e.inv) (add_zero n) = a := by
  rw [Abelian.Ext.comp_assoc_of_third_deg_zero, Abelian.Ext.mk₀_comp_mk₀, Iso.hom_inv_id,
    Abelian.Ext.comp_mk₀_id]

section CoefApply

variable (L L' Ω : Type) [Field L] [Field L'] [Field Ω] [Algebra L L'] [Algebra L' Ω]
  [Algebra L Ω] [IsScalarTower L L' Ω] [IsSepClosed Ω] [Algebra.IsSeparable L Ω]
  [FiniteDimensional L L'] [Algebra.IsSeparable L L'] [Algebra.IsSeparable L' Ω]
  [(katoLCPhi L L' Ω).range.FiniteIndex]
  {Γ : Type} [Group Γ] [TopologicalSpace Γ] [DiscreteTopology Γ] [Finite Γ]
  (q : (Ω ≃ₐ[L] Ω) →* Γ) (hq : Continuous q) (hqs : Function.Surjective q)
  (hker : q.ker = (katoLCPhi L L' Ω).range)

/-- The coefficient isomorphism is Shapiro's isomorphism followed by the untwisting. -/
theorem katoLCGaloisCoefficient_apply (M : DiscreteGMod (Ω ≃ₐ[L] Ω)) (n : ℕ)
    (x : Abelian.Ext (trivialZ (Ω ≃ₐ[L'] Ω)) ((katoLCRes L L' Ω).obj M) n) :
    katoLCGaloisCoefficient L L' Ω q hq hqs hker M n x =
      (katoLCGaloisShapiro L L' Ω ((katoLCRes L L' Ω).obj M) n x).comp
        (Abelian.Ext.mk₀ ((galCoindResIso (katoLCPhi L L' Ω) q hqs hker hq
          (katoLCPhi_continuous L L' Ω) (katoLCPhi_isOpenMap L L' Ω)).app M).hom) (add_zero n) :=
  katoLCExtIsoRight_apply _ _ _


/-- Shapiro's isomorphism is the coefficient isomorphism followed by the inverse untwisting. -/
theorem katoLCGaloisShapiro_eq_coef (M : DiscreteGMod (Ω ≃ₐ[L] Ω)) (n : ℕ)
    (x : Abelian.Ext (trivialZ (Ω ≃ₐ[L'] Ω)) ((katoLCRes L L' Ω).obj M) n) :
    katoLCGaloisShapiro L L' Ω ((katoLCRes L L' Ω).obj M) n x =
      (katoLCGaloisCoefficient L L' Ω q hq hqs hker M n x).comp
        (Abelian.Ext.mk₀ ((galCoindResIso (katoLCPhi L L' Ω) q hqs hker hq
          (katoLCPhi_continuous L L' Ω) (katoLCPhi_isOpenMap L L' Ω)).app M).inv) (add_zero n) := by
  rw [katoLCGaloisCoefficient_apply]
  exact (katoExt_comp_hom_inv _ _).symm

end CoefApply

/-- Composing an extension class with two morphisms in degree `0`. -/
theorem katoExt1_comp_comp {C : Type*} [Category C] [Abelian C] [HasExt C] {X Y Z W : C}
    (a : Abelian.Ext X Y 1) (b : Y ⟶ Z) (c : Z ⟶ W) :
    (a.comp (Abelian.Ext.mk₀ b) (add_zero 1)).comp (Abelian.Ext.mk₀ c) (add_zero 1) =
      a.comp (Abelian.Ext.mk₀ (b ≫ c)) (add_zero 1) := by
  rw [Abelian.Ext.comp_assoc_of_third_deg_zero, Abelian.Ext.mk₀_comp_mk₀]

/-- Composing an extension class with five morphisms in degree `0`. -/
theorem katoExt1_comp5 {C : Type*} [Category C] [Abelian C] [HasExt C] {X Y₀ Y₁ Y₂ Y₃ Y₄ Y₅ : C}
    (a : Abelian.Ext X Y₀ 1) (b : Y₀ ⟶ Y₁) (c : Y₁ ⟶ Y₂) (d : Y₂ ⟶ Y₃) (e : Y₃ ⟶ Y₄) (f : Y₄ ⟶ Y₅) :
    ((((a.comp (Abelian.Ext.mk₀ b) (add_zero 1)).comp (Abelian.Ext.mk₀ c) (add_zero 1)).comp
      (Abelian.Ext.mk₀ d) (add_zero 1)).comp (Abelian.Ext.mk₀ e) (add_zero 1)).comp (Abelian.Ext.mk₀ f) (add_zero 1) =
      a.comp (Abelian.Ext.mk₀ (b ≫ c ≫ d ≫ e ≫ f)) (add_zero 1) := by
  rw [katoExt1_comp_comp, katoExt1_comp_comp, katoExt1_comp_comp, katoExt1_comp_comp]

section CoefTrans

variable (L L₁ L₂ Ω : Type) [Field L] [Field L₁] [Field L₂] [Field Ω]
  [Algebra L L₁] [Algebra L₁ L₂] [Algebra L L₂] [Algebra L Ω] [Algebra L₁ Ω] [Algebra L₂ Ω]
  [IsScalarTower L L₁ Ω] [IsScalarTower L₁ L₂ Ω] [IsScalarTower L L₂ Ω] [IsSepClosed Ω]
  [Algebra.IsSeparable L Ω] [Algebra.IsSeparable L₁ Ω] [Algebra.IsSeparable L₂ Ω]
  [FiniteDimensional L L₁] [FiniteDimensional L₁ L₂] [FiniteDimensional L L₂]
  [Algebra.IsSeparable L L₁] [Algebra.IsSeparable L₁ L₂] [Algebra.IsSeparable L L₂]
  [(katoLCPhi L L₁ Ω).range.FiniteIndex] [(katoLCPhi L₁ L₂ Ω).range.FiniteIndex]
  [(katoLCPhi L L₂ Ω).range.FiniteIndex]
  {Γ₁ Γ' Γ₂ : Type} [Group Γ₁] [TopologicalSpace Γ₁] [DiscreteTopology Γ₁] [Finite Γ₁]
  [Group Γ'] [TopologicalSpace Γ'] [DiscreteTopology Γ'] [Finite Γ']
  [Group Γ₂] [TopologicalSpace Γ₂] [DiscreteTopology Γ₂] [Finite Γ₂]
  (q₁ : (Ω ≃ₐ[L] Ω) →* Γ₁) (hq₁ : Continuous q₁) (hq₁s : Function.Surjective q₁)
  (hk₁ : q₁.ker = (katoLCPhi L L₁ Ω).range)
  (q' : (Ω ≃ₐ[L₁] Ω) →* Γ') (hq' : Continuous q') (hq's : Function.Surjective q')
  (hk' : q'.ker = (katoLCPhi L₁ L₂ Ω).range)
  (q₂ : (Ω ≃ₐ[L] Ω) →* Γ₂) (hq₂ : Continuous q₂) (hq₂s : Function.Surjective q₂)
  (hk₂ : q₂.ker = (katoLCPhi L L₂ Ω).range)

/-- **Transitivity of the coefficient form**: for `L ⊆ L₁ ⊆ L₂`, a class on `Gal(Ω/L₂)` obtained from `w` on
`Gal(Ω/L₁)` by a coefficient map `β₀` and the inverse coefficient isomorphism for `L₁ ⊆ L₂` has, under the coefficient
isomorphism for `L ⊆ L₂`, the image of the coefficient form of `w` for `L ⊆ L₁` under an explicit module map. -/
theorem katoLCCoef_trans (A V : DiscreteGMod (Ω ≃ₐ[L] Ω))
    (w : Abelian.Ext (trivialZ (Ω ≃ₐ[L₁] Ω)) ((katoLCRes L L₁ Ω).obj A) 1)
    (β₀ : (katoLCRes L L₁ Ω).obj A ⟶ (galCoindTensor q' hq').obj ((katoLCRes L L₁ Ω).obj V))
    (R : (katoLCRes L₁ L₂ Ω).obj ((katoLCRes L L₁ Ω).obj V) ≅ (katoLCRes L L₂ Ω).obj V) :
    katoLCGaloisCoefficient L L₂ Ω q₂ hq₂ hq₂s hk₂ V 1
        (((katoLCGaloisCoefficient L₁ L₂ Ω q' hq' hq's hk' ((katoLCRes L L₁ Ω).obj V) 1).symm
          (w.comp (Abelian.Ext.mk₀ β₀) (add_zero 1))).comp (Abelian.Ext.mk₀ R.hom) (add_zero 1)) =
      (katoLCGaloisCoefficient L L₁ Ω q₁ hq₁ hq₁s hk₁ A 1 w).comp
        (Abelian.Ext.mk₀ (((galCoindResIso (katoLCPhi L L₁ Ω) q₁ hq₁s hk₁ hq₁ (katoLCPhi_continuous L L₁ Ω)
            (katoLCPhi_isOpenMap L L₁ Ω)).app A).inv ≫
          (katoLCCoind L L₁ Ω).map (β₀ ≫ ((galCoindResIso (katoLCPhi L₁ L₂ Ω) q' hq's hk' hq'
            (katoLCPhi_continuous L₁ L₂ Ω) (katoLCPhi_isOpenMap L₁ L₂ Ω)).app ((katoLCRes L L₁ Ω).obj V)).inv) ≫
          (katoLCCoindTransInv L L₁ L₂ Ω).app ((katoLCRes L₁ L₂ Ω).obj ((katoLCRes L L₁ Ω).obj V)) ≫
          (katoLCCoind L L₂ Ω).map R.hom ≫
          ((galCoindResIso (katoLCPhi L L₂ Ω) q₂ hq₂s hk₂ hq₂ (katoLCPhi_continuous L L₂ Ω)
            (katoLCPhi_isOpenMap L L₂ Ω)).app V).hom)) (add_zero 1) := by
  have hx := AddEquiv.apply_symm_apply
    (katoLCGaloisCoefficient L₁ L₂ Ω q' hq' hq's hk' ((katoLCRes L L₁ Ω).obj V) 1)
    (w.comp (Abelian.Ext.mk₀ β₀) (add_zero 1))
  rw [katoLCGaloisCoefficient_apply, katoLCGaloisShapiro_comp_mk₀, katoLCGaloisShapiro_trans_inv L L₁ L₂ Ω,
    katoLCGaloisShapiro_eq_coef L₁ L₂ Ω q' hq' hq's hk', hx, katoExt1_comp_comp w β₀]
  erw [katoLCGaloisShapiro_comp_mk₀ L L₁ Ω (β₀ ≫ _) 1 w]
  rw [katoLCGaloisShapiro_eq_coef L L₁ Ω q₁ hq₁ hq₁s hk₁ A 1 w]
  exact katoExt1_comp5 _ _ _ _ _ _

end CoefTrans

section Specific

attribute [local instance] katoKnFiniteIndex katoCycF_finiteIndex

variable (T : Type) [AddCommGroup T] [Module ℤ_[2] T] (ρ : Gal(katoGTOmega/ℚ) →* T →ₗ[ℤ_[2]] T)
  (hc : KatoContinuous T ρ) (M : ℕ) [NeZero M] (D : ℕ) [NeZero D] (hodd : Odd D) (n k : ℕ)

/-- The coefficient form of Shapiro's lemma for `ℚ ⊆ K_n` (`q = katoGBQ n`). -/
abbrev katoKnCoef (A : DiscreteGMod (katoGTOmega ≃ₐ[ℚ] katoGTOmega)) :
    Abelian.Ext (trivialZ (katoGTOmega ≃ₐ[Kn n] katoGTOmega)) ((katoLCRes ℚ (Kn n) katoGTOmega).obj A) 1 ≃+
      Abelian.Ext (trivialZ (katoGTOmega ≃ₐ[ℚ] katoGTOmega))
        ((galCoindTensor (katoGBQ n) (katoGBQ_continuous n)).obj A) 1 :=
  katoLCGaloisCoefficient ℚ (Kn n) katoGTOmega (katoGBQ n) (katoGBQ_continuous n) (katoGBQ_surjective n)
    (katoGBQ_ker n) A 1

/-- **The coefficient map** `(A ⊗ ℤ[G_n]) ⟶ (T/2^k) ⊗ ℤ[(ℤ/m)ˣ]` for `A = (T ⊗ ℤ₂[(ℤ/D)ˣ])/2^k` and
`m = 2^{n+2} D`: untwisting along `katoGBQ n`, the identification `katoCoindIsoQ` followed by the untwisting along
`κ_D` on `Gal(Ω/K_n)`, evaluation at `1` (`katoLCCoindTransInv`), and the twisting along `κ_m`. -/
def katoCRTMap :
    (galCoindTensor (katoGBQ n) (katoGBQ_continuous n)).obj
        (katoNATA (katoShapT T D) (katoShapRho T ρ D) (katoShapCont D hc) k) ⟶
      (galCoindTensor (katoCycD (2 ^ (n + 2) * D)) (katoCycD_continuous _)).obj (katoNATA T ρ hc k) :=
  letI := katoKnMAlg D n
  haveI := katoKnCyc_isScalarTower n (2 ^ (n + 2) * D) (dvd_mul_right _ _) (katoMm_ne_zero D n)
  haveI := katoKnCyc_isScalarTowerQ n (2 ^ (n + 2) * D) (dvd_mul_right _ _) (katoMm_ne_zero D n)
  haveI : Normal (Kn n) (katoCycF (2 ^ (n + 2) * D)) :=
    Normal.tower_top_of_normal ℚ (Kn n) (katoCycF (2 ^ (n + 2) * D))
  haveI : FiniteDimensional (Kn n) (katoCycF (2 ^ (n + 2) * D)) :=
    Module.Finite.of_restrictScalars_finite ℚ (Kn n) (katoCycF (2 ^ (n + 2) * D))
  haveI : Algebra.IsSeparable (Kn n) (katoCycF (2 ^ (n + 2) * D)) :=
    Algebra.IsAlgebraic.isSeparable_of_perfectField
  haveI := katoLCFiniteIndex (Kn n) (katoCycF (2 ^ (n + 2) * D)) katoGTOmega
  ((galCoindResIso (katoLCPhi ℚ (Kn n) katoGTOmega) (katoGBQ n) (katoGBQ_surjective n) (katoGBQ_ker n)
      (katoGBQ_continuous n) (katoLCPhi_continuous ℚ (Kn n) katoGTOmega)
      (katoLCPhi_isOpenMap ℚ (Kn n) katoGTOmega)).app
        (katoNATA (katoShapT T D) (katoShapRho T ρ D) (katoShapCont D hc) k)).inv ≫
    (katoLCCoind ℚ (Kn n) katoGTOmega).map
      (((katoLCRes ℚ (Kn n) katoGTOmega).map (katoCoindIsoQ T D k ρ hc).hom ≫
        (katoResCoindIso D n (katoNATA T ρ hc k)).hom) ≫
        ((galCoindResIso (katoLCPhi (Kn n) (katoCycF (2 ^ (n + 2) * D)) katoGTOmega) (katoPsiQ n D)
          (katoPsiQ_surjective n D hodd) (katoPsiQ_ker n D hodd) (katoPsiQ_continuous n D)
          (katoLCPhi_continuous (Kn n) (katoCycF (2 ^ (n + 2) * D)) katoGTOmega)
          (katoLCPhi_isOpenMap (Kn n) (katoCycF (2 ^ (n + 2) * D)) katoGTOmega)).app
            ((katoLCRes ℚ (Kn n) katoGTOmega).obj (katoNATA T ρ hc k))).inv) ≫
    (katoLCCoindTransInv ℚ (Kn n) (katoCycF (2 ^ (n + 2) * D)) katoGTOmega).app
      ((katoLCRes (Kn n) (katoCycF (2 ^ (n + 2) * D)) katoGTOmega).obj
        ((katoLCRes ℚ (Kn n) katoGTOmega).obj (katoNATA T ρ hc k))) ≫
    (katoLCCoind ℚ (katoCycF (2 ^ (n + 2) * D)) katoGTOmega).map (katoResResIso T ρ hc D n k).hom ≫
    ((galCoindResIso (katoLCPhi ℚ (katoCycF (2 ^ (n + 2) * D)) katoGTOmega) (katoCycD (2 ^ (n + 2) * D))
      (katoCycD_surjective _) (katoCycD_ker _) (katoCycD_continuous _)
      (katoLCPhi_continuous ℚ (katoCycF (2 ^ (n + 2) * D)) katoGTOmega)
      (katoLCPhi_isOpenMap ℚ (katoCycF (2 ^ (n + 2) * D)) katoGTOmega)).app (katoNATA T ρ hc k)).hom

/-- **The comparison map factors through `katoCRTMap`**: under the coefficient isomorphisms for `ℚ ⊆ ℚ(μ_m)` and
`ℚ ⊆ K_n`, `katoWorldToKato` is the restriction to the generic point followed by `katoCRTMap`. -/
theorem katoCycCoef_worldToKato
    (z : katoKOKatoObj M 1 n ((katoKOSheaf M).obj
      (katoNATA (katoShapT T D) (katoShapRho T ρ D) (katoShapCont D hc) k))) :
    katoCycCoef T ρ hc (2 ^ (n + 2) * D) k (katoWorldToKato T ρ hc M D hodd n k z) =
      (katoKnCoef n _ (katoWorldRes M n _ z)).comp
        (Abelian.Ext.mk₀ (katoCRTMap T ρ hc D hodd n k)) (add_zero 1) := by
  let := katoKnMAlg D n
  have := katoKnCyc_isScalarTower n (2 ^ (n + 2) * D) (dvd_mul_right _ _) (katoMm_ne_zero D n)
  have := katoKnCyc_isScalarTowerQ n (2 ^ (n + 2) * D) (dvd_mul_right _ _) (katoMm_ne_zero D n)
  have : Normal (Kn n) (katoCycF (2 ^ (n + 2) * D)) :=
    Normal.tower_top_of_normal ℚ (Kn n) (katoCycF (2 ^ (n + 2) * D))
  have : FiniteDimensional (Kn n) (katoCycF (2 ^ (n + 2) * D)) :=
    Module.Finite.of_restrictScalars_finite ℚ (Kn n) (katoCycF (2 ^ (n + 2) * D))
  have : Algebra.IsSeparable (Kn n) (katoCycF (2 ^ (n + 2) * D)) :=
    Algebra.IsAlgebraic.isSeparable_of_perfectField
  have := katoLCFiniteIndex (Kn n) (katoCycF (2 ^ (n + 2) * D)) katoGTOmega
  exact katoLCCoef_trans ℚ (Kn n) (katoCycF (2 ^ (n + 2) * D)) katoGTOmega (katoGBQ n) (katoGBQ_continuous n)
    (katoGBQ_surjective n) (katoGBQ_ker n) (katoPsiQ n D) (katoPsiQ_continuous n D) (katoPsiQ_surjective n D hodd)
    (katoPsiQ_ker n D hodd) (katoCycD (2 ^ (n + 2) * D)) (katoCycD_continuous _) (katoCycD_surjective _)
    (katoCycD_ker _) _ _ (katoWorldRes M n _ z)
    ((katoLCRes ℚ (Kn n) katoGTOmega).map (katoCoindIsoQ T D k ρ hc).hom ≫
      (katoResCoindIso D n (katoNATA T ρ hc k)).hom)
    (katoResResIso T ρ hc D n k)

omit [NeZero D] in
/-- The coinduced identification sends multiplication by `[u]` to translation by `u⁻¹`, on elements. -/
theorem katoCoindFwdQ_shapMul (u : (ZMod D)ˣ) (v : katoLv (katoShapT T D) k) (y : (ZMod D)ˣ) :
    katoCoindFwdQ T D k (katoLvMap k (katoShapMul T D u) v) y = katoCoindFwdQ T D k v (u⁻¹ * y) := by
  obtain ⟨w, rfl⟩ := Submodule.mkQ_surjective _ v
  induction w using TensorProduct.inductionOn with
  | tmul t z =>
    have e : katoLvMap k (katoShapMul T D u) ((katoNATPow (katoShapT T D) k).mkQ (t ⊗ₜ z)) =
        (katoNATPow (katoShapT T D) k).mkQ (katoShapMul T D u (t ⊗ₜ z)) := rfl
    rw [e, katoShapMul, TensorProduct.map_tmul, LinearMap.id_apply, katoCoindFwdQ_mk, katoCoindFwdQ_mk,
      katoShapGRMul_apply, MonoidAlgebra.of_apply, MonoidAlgebra.coeff_single_mul_apply, one_mul]
  | add a b ha hb =>
    simp only [map_add, Pi.add_apply, ha, hb]

include hodd in
/-- `κ_m` determines `κ_{2^{n+2}}` and `κ_D` (`m = 2^{n+2} D`, `D` odd). -/
theorem katoCycD_parts_of_eq {σ σ' : katoGTOmega ≃ₐ[ℚ] katoGTOmega}
    (h : katoCycD (2 ^ (n + 2) * D) σ = katoCycD (2 ^ (n + 2) * D) σ') :
    katoCycD (2 ^ (n + 2)) σ = katoCycD (2 ^ (n + 2)) σ' ∧ katoCycD D σ = katoCycD D σ' := by
  rw [katoCycD_crtN (2 ^ (n + 2) * D) D n rfl hodd σ, katoCycD_crtN (2 ^ (n + 2) * D) D n rfl hodd σ'] at h
  exact Prod.mk.inj ((katoCrtEN _ D n rfl hodd).injective h)

omit [NeZero D] in
/-- The cyclotomic character of the restriction to `K_n` is `κ_{2^{n+2}}`. -/
theorem katoDeltaChi_GBQ (σ : katoGTOmega ≃ₐ[ℚ] katoGTOmega) :
    ZInQ.Contrib.KatoDeltaComponent.deltaCChi n (katoGBQ n σ) = katoCycD (2 ^ (n + 2)) σ := by
  have hζ : IsPrimitiveRoot (IsCyclotomicExtension.zeta (2 ^ (n + 2)) ℚ (Kn n)) (2 ^ (n + 2)) :=
    IsCyclotomicExtension.zeta_spec (2 ^ (n + 2)) ℚ (Kn n)
  have h1 : (katoGBQ n σ) (IsCyclotomicExtension.zeta (2 ^ (n + 2)) ℚ (Kn n)) =
      IsCyclotomicExtension.zeta (2 ^ (n + 2)) ℚ (Kn n) ^
        (ZInQ.Contrib.KatoDeltaComponent.deltaCChi n (katoGBQ n σ) : ZMod (2 ^ (n + 2))).val :=
    ZInQ.Contrib.KatoDeltaComponent.deltaCChi_spec n (katoGBQ n σ)
  have hpow : (algebraMap (Kn n) katoGTOmega (IsCyclotomicExtension.zeta (2 ^ (n + 2)) ℚ (Kn n))) ^
      (2 ^ (n + 2)) = 1 := by
    rw [← map_pow, hζ.pow_eq_one, map_one]
  have h2 : algebraMap (Kn n) katoGTOmega ((katoGBQ n σ) (IsCyclotomicExtension.zeta (2 ^ (n + 2)) ℚ (Kn n))) =
      (algebraMap (Kn n) katoGTOmega (IsCyclotomicExtension.zeta (2 ^ (n + 2)) ℚ (Kn n))) ^
        (katoCycD (2 ^ (n + 2)) σ : ZMod (2 ^ (n + 2))).val := by
    rw [show katoGBQ n σ = σ.restrictNormal (Kn n) from rfl, AlgEquiv.restrictNormal_commutes,
      katoCycD_spec _ σ hpow]
  rw [h1, map_pow] at h2
  have h4 : IsCyclotomicExtension.zeta (2 ^ (n + 2)) ℚ (Kn n) ^
      (ZInQ.Contrib.KatoDeltaComponent.deltaCChi n (katoGBQ n σ) : ZMod (2 ^ (n + 2))).val =
      IsCyclotomicExtension.zeta (2 ^ (n + 2)) ℚ (Kn n) ^ (katoCycD (2 ^ (n + 2)) σ : ZMod (2 ^ (n + 2))).val :=
    (algebraMap (Kn n) katoGTOmega).injective (by rw [map_pow, map_pow]; exact h2)
  exact Units.ext (ZMod.val_injective _ (hζ.pow_inj (ZMod.val_lt _) (ZMod.val_lt _) h4))

include hodd in
/-- `κ_m` determines the restriction to `K_n`. -/
theorem katoGBQ_eq_of_cycD {σ σ' : katoGTOmega ≃ₐ[ℚ] katoGTOmega}
    (h : katoCycD (2 ^ (n + 2) * D) σ = katoCycD (2 ^ (n + 2) * D) σ') : katoGBQ n σ = katoGBQ n σ' :=
  (ZInQ.Contrib.KatoDeltaComponent.deltaCChi n).injective (by
    rw [katoDeltaChi_GBQ, katoDeltaChi_GBQ]
    exact (katoCycD_parts_of_eq D hodd n h).1)

/-- **`katoCRTMap` on functions**: `f ↦ (x ↦ f(q(s x))(κ_D(s x)))` for the section `s` of `κ_m`, read through
`katoCoindFwdQ`. -/
theorem katoCRTMap_apply (f : katoTowG n → katoLv (katoShapT T D) k) (x : (ZMod (2 ^ (n + 2) * D))ˣ) :
    (katoCRTMap T ρ hc D hodd n k).hom.hom.hom f x =
      katoCoindFwdQ T D k (f (katoGBQ n (Function.surjInv (katoCycD_surjective (2 ^ (n + 2) * D)) x)))
        (katoCycD D (Function.surjInv (katoCycD_surjective (2 ^ (n + 2) * D)) x)) := by
  change ((katoNATA T ρ hc k).obj.ρ (Function.surjInv (katoCycD_surjective (2 ^ (n + 2) * D)) x)⁻¹).asHom.hom
      ((((katoLCRes ℚ (Kn n) katoGTOmega).obj (katoNATA T ρ hc k)).obj.ρ 1).asHom.hom
        (katoCoindFwdQ T D k
          (((katoNATA (katoShapT T D) (katoShapRho T ρ D) (katoShapCont D hc) k).obj.ρ
            (Function.surjInv (katoCycD_surjective (2 ^ (n + 2) * D)) x)).asHom.hom
            (f (katoGBQ n (Function.surjInv (katoCycD_surjective (2 ^ (n + 2) * D)) x))))
          (katoPsiQ n D 1))) = _
  erw [rho_one_apply, map_one]
  change ((katoNATA T ρ hc k).obj.ρ (Function.surjInv (katoCycD_surjective (2 ^ (n + 2) * D)) x)⁻¹).asHom.hom
      (katoCoindFwdQ T D k (katoLvMap k (katoShapRho T ρ D (Function.surjInv (katoCycD_surjective (2 ^ (n + 2) * D)) x))
        (f (katoGBQ n (Function.surjInv (katoCycD_surjective (2 ^ (n + 2) * D)) x)))) 1) = _
  erw [katoCoindFwdQ_equivariant, one_mul]
  change ((katoNATA T ρ hc k).obj.ρ (Function.surjInv (katoCycD_surjective (2 ^ (n + 2) * D)) x)⁻¹).asHom.hom
      (((katoNATA T ρ hc k).obj.ρ (Function.surjInv (katoCycD_surjective (2 ^ (n + 2) * D)) x)).asHom.hom
        (katoCoindFwdQ T D k (f (katoGBQ n (Function.surjInv (katoCycD_surjective (2 ^ (n + 2) * D)) x)))
          (katoCycD D (Function.surjInv (katoCycD_surjective (2 ^ (n + 2) * D)) x)))) = _
  erw [← rho_mul_apply, inv_mul_cancel, rho_one_apply]

/-- **The translation identity for `katoCRTMap`**: the outer translation by `g|_{K_n}` after the coefficient
multiplication by `[κ_D(g)]⁻¹` corresponds to the translation by `κ_m(g)`. -/
theorem katoCRTMap_translate (g : katoGTOmega ≃ₐ[ℚ] katoGTOmega) :
    (galCoindTensor (katoGBQ n) (katoGBQ_continuous n)).map
        (katoNATAHom (katoShapCont D hc) (katoShapCont D hc) (katoShapMul_equivariant T ρ D (katoCycD D g)⁻¹) k) ≫
      (galCoindTensorTranslate (katoGBQ n) (katoGBQ_continuous n) (katoGBQ n g)).app
        (katoNATA (katoShapT T D) (katoShapRho T ρ D) (katoShapCont D hc) k) ≫ katoCRTMap T ρ hc D hodd n k =
      katoCRTMap T ρ hc D hodd n k ≫
        (galCoindTensorTranslate (katoCycD (2 ^ (n + 2) * D)) (katoCycD_continuous _)
          (katoCycD (2 ^ (n + 2) * D) g)).app (katoNATA T ρ hc k) := by
  apply ObjectProperty.hom_ext
  apply Action.Hom.ext
  ext f
  funext x
  have hs : katoCycD (2 ^ (n + 2) * D) (Function.surjInv (katoCycD_surjective (2 ^ (n + 2) * D))
      (katoCycD (2 ^ (n + 2) * D) g * x)) =
      katoCycD (2 ^ (n + 2) * D) (g * Function.surjInv (katoCycD_surjective (2 ^ (n + 2) * D)) x) := by
    rw [Function.surjInv_eq (katoCycD_surjective (2 ^ (n + 2) * D)), map_mul,
      Function.surjInv_eq (katoCycD_surjective (2 ^ (n + 2) * D))]
  have hq := katoGBQ_eq_of_cycD D hodd n hs
  have hD := (katoCycD_parts_of_eq D hodd n hs).2
  let F : katoTowG n → katoLv (katoShapT T D) k := f
  change (katoCRTMap T ρ hc D hodd n k).hom.hom.hom
      (fun y => katoLvMap k (katoShapMul T D (katoCycD D g)⁻¹) (F (katoGBQ n g * y))) x =
    (katoCRTMap T ρ hc D hodd n k).hom.hom.hom F (katoCycD (2 ^ (n + 2) * D) g * x)
  refine (katoCRTMap_apply T ρ hc D hodd n k _ x).trans ?_
  refine Eq.trans ?_ (katoCRTMap_apply T ρ hc D hodd n k F _).symm
  change katoCoindFwdQ T D k (katoLvMap k (katoShapMul T D (katoCycD D g)⁻¹)
      (F (katoGBQ n g * katoGBQ n (Function.surjInv (katoCycD_surjective (2 ^ (n + 2) * D)) x))))
      (katoCycD D (Function.surjInv (katoCycD_surjective (2 ^ (n + 2) * D)) x)) = _
  rw [katoCoindFwdQ_shapMul, inv_inv, hq, hD, map_mul, map_mul]

end Specific

end ZInQ.Manuscript.RC.KatoSupport
