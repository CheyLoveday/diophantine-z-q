import ZInQKernel.Contrib.OneProof.EtaleShapiroSheafH
import ZInQKernel.Contrib.OneProof.KatoEtaleLocalCoefficient
import ZInQKernel.Contrib.OneProof.KatoEtaleGaloisBridgeCompat

/-! # Étale Shapiro versus Galois Shapiro for `ℚ ⊆ K_n`

For `ε : Spec K_n ⟶ Spec ℚ`, `E_K` the equivalence between abelian étale sheaves on `Spec K` and
discrete `Gal(Ω/K)`-modules, and `M` a discrete `Gal(Ω/ℚ)`-module, `katoLCShapiro_galois`: the étale
Shapiro isomorphism `katoLCShapiroH` (followed by `etaleCohomologyEquiv` over `ℚ` and the counit of
`E_ℚ`) corresponds to the Galois Shapiro isomorphism `katoLCGaloisCoefficient` (preceded by
`etaleCohomologyEquiv` over `K_n` and `Res M ≅ E_{K_n}(ε^{-1} E_ℚ^{-1} M)`).

* `katoSG_cohEquiv_apply`: `etaleCohomologyEquiv K Ω F n z = mk₀ c⁻¹ ∘ E_K(z)` with
  `c : E_K(ℤ) ≅ ℤ` the constant isomorphism.
* `katoSG_galoisShapiro_eq`: Galois Shapiro is `mk₀ (unit ≫ CoInd(Res ℤ ≅ ℤ)) ∘ CoInd(-)`.
* `katoSG_shapiroH_apply`: on `Sheaf.H`, `katoLCShapiroH` is `y ↦ mk₀ u ∘ ε_*(y) ∘ mk₀ (induced iso)`
  (from `etaleR1Shapiro_sheafH`).
* Degree zero at the tower: `katoSG_coind_counit` (the concrete coinduction isomorphism against the
  right-adjoint isomorphism, from `katoGBCCoindIso_eq`), `katoSG_right` (the coefficient side) and
  `katoSG_left` (the unit side, checked on the generator `1` through germs).
-/

noncomputable section

universe u

open CategoryTheory Category Limits Abelian Opposite AlgebraicGeometry
open ZInQ.Contrib.EtaleFieldGalois ZInQ.Contrib.KatoGaloisCoinduction ZInQ.Contrib.EtaleGaloisComparison

namespace ZInQ.Manuscript.RC.KatoSupport

attribute [local instance] etaleInverseImageDerivedCategory etaleInverseImageDerivedAb etaleHqDerivedAbSucc

attribute [local instance] katoLCRes_preservesFiniteLimits katoLCRes_preservesFiniteColimits
  katoLCCoind_preservesFiniteLimits katoLCCoind_preservesFiniteColimits katoLCRes_additive
  katoLCCoind_additive

section FieldPackage

variable (K Ω : Type u) [Field K] [Field Ω] [Algebra K Ω] [IsSepClosed Ω] [Algebra.IsSeparable K Ω]

/-- The degree-zero part of `etaleCohomologyEquiv`: the unit followed by the constant isomorphism
is the inverse of the constant isomorphism. -/
theorem katoSG_constIso_deg0 :
    (etaleSheafEquiv K Ω).symm.toAdjunction.unit.app (trivialZ (Ω ≃ₐ[K] Ω)) ≫
      (etaleSheafEquiv K Ω).symm.inverse.map ((etaleSheafEquiv K Ω).unitIso.app
          ((constantSheaf (Spec (CommRingCat.of K)).smallEtaleTopology AddCommGrpCat).obj
            (AddCommGrpCat.of (ULift.{u, 0} ℤ))) ≪≫
        (etaleSheafEquiv K Ω).inverse.mapIso (etaleSheafEquivConstantIso K Ω)).inv =
      (etaleSheafEquivConstantIso K Ω).inv := by
  change (etaleSheafEquiv K Ω).counitInv.app _ ≫ (etaleSheafEquiv K Ω).functor.map
      ((etaleSheafEquiv K Ω).inverse.map (etaleSheafEquivConstantIso K Ω).inv ≫
        (etaleSheafEquiv K Ω).unitInv.app _) = _
  rw [Functor.map_comp, ← Category.assoc]
  erw [← (etaleSheafEquiv K Ω).counitInv.naturality (etaleSheafEquivConstantIso K Ω).inv]
  rw [Category.assoc, Functor.id_map]
  erw [(etaleSheafEquiv K Ω).counitInv_functor_comp]
  exact Category.comp_id _

/-- `etaleCohomologyEquiv` is `mk₀ c⁻¹ ∘ E_K(-)`. -/
theorem katoSG_cohEquiv_apply (F : Sheaf (Spec (CommRingCat.of K)).smallEtaleTopology AddCommGrpCat.{u})
    (n : ℕ) (z : F.H n) :
    etaleCohomologyEquiv K Ω F n z =
      (Abelian.Ext.mk₀ (etaleSheafEquivConstantIso K Ω).inv).comp
        (z.mapExactFunctor (etaleSheafEquiv K Ω).symm.inverse) (zero_add n) := by
  change (etaleSheafEquiv K Ω).symm.toAdjunction.extEquiv ((Abelian.Ext.mk₀ ((etaleSheafEquiv K Ω).unitIso.app
      ((constantSheaf (Spec (CommRingCat.of K)).smallEtaleTopology AddCommGrpCat).obj
        (AddCommGrpCat.of (ULift.{u, 0} ℤ))) ≪≫
      (etaleSheafEquiv K Ω).inverse.mapIso (etaleSheafEquivConstantIso K Ω)).inv).comp z (zero_add n)) = _
  rw [Adjunction.extEquiv_apply, Abelian.Ext.mapExactFunctor_comp, Abelian.Ext.mapExactFunctor_mk₀,
    ← Abelian.Ext.comp_assoc _ _ _ (zero_add 0) (zero_add n) (by omega), Abelian.Ext.mk₀_comp_mk₀,
    katoSG_constIso_deg0]

end FieldPackage

section Shapiro

variable (L L' Ω : Type u) [Field L] [Field L'] [Field Ω] [Algebra L L'] [Algebra L' Ω]
  [Algebra L Ω] [IsScalarTower L L' Ω] [IsSepClosed Ω] [Algebra.IsSeparable L Ω]
  [FiniteDimensional L L'] [Algebra.IsSeparable L L'] [Algebra.IsSeparable L' Ω]
  [(katoLCPhi L L' Ω).range.FiniteIndex]

/-- Galois Shapiro is `mk₀ (unit ≫ CoInd(Res ℤ ≅ ℤ)) ∘ CoInd(-)`. -/
theorem katoSG_galoisShapiro_eq (N : DiscreteGMod (Ω ≃ₐ[L'] Ω)) (n : ℕ)
    (x : Abelian.Ext (trivialZ (Ω ≃ₐ[L'] Ω)) N n) :
    katoLCGaloisShapiro L L' Ω N n x =
      (Abelian.Ext.mk₀ ((katoLCAdj L L' Ω).unit.app (trivialZ (Ω ≃ₐ[L] Ω)) ≫
          (katoLCCoind L L' Ω).map (katoLCResTrivialIso L L' Ω).hom)).comp
        (x.mapExactFunctor (katoLCCoind L L' Ω)) (zero_add n) := by
  change (katoLCAdj L L' Ω).extEquiv ((Abelian.Ext.mk₀ (katoLCResTrivialIso L L' Ω).hom).comp x
    (zero_add n)) = _
  rw [Adjunction.extEquiv_apply, Abelian.Ext.mapExactFunctor_comp, Abelian.Ext.mapExactFunctor_mk₀,
    ← Abelian.Ext.comp_assoc _ _ _ (zero_add 0) (zero_add n) (by omega), Abelian.Ext.mk₀_comp_mk₀]

/-- `ε_*` is exact (local instance). -/
local instance katoSG_directImage_preservesFiniteColimits :
    PreservesFiniteColimits (etaleDirectImage (katoLCEps L L') AddCommGrpCat.{u}) :=
  etaleR1DirectImage_preservesFiniteColimits _ (katoLCDirectImage_preservesEpi L L')

variable {Γ : Type u} [Group Γ] [TopologicalSpace Γ] [DiscreteTopology Γ] [Finite Γ]
  (q : (Ω ≃ₐ[L] Ω) →* Γ) (hq : Continuous q) (hqs : Function.Surjective q)
  (hker : q.ker = (katoLCPhi L L' Ω).range)

/-- **The étale Shapiro isomorphism on `Sheaf.H`**: `y ↦ mk₀ u ∘ ε_*(y) ∘ mk₀ (induced iso)`. -/
theorem katoSG_shapiroH_apply (M : DiscreteGMod (Ω ≃ₐ[L] Ω)) (n : ℕ)
    (x : (DerivedCategory.homologyFunctor AddCommGrpCat.{u} (n : ℤ)).obj (DerivedCategory.Plus.ι.obj
      ((etaleGamma (Spec (CommRingCat.of L'))).rightDerivedFunctorPlus.obj (DerivedCategory.Plus.Q.obj
        (etaleSheafInDegreeZero _ ((etaleOrdinaryRestriction (katoLCEps L L') AddCommGrpCat.{u}).obj
          ((etaleSheafEquiv L Ω).inverse.obj M))))))) :
    etaleHqEquivSheafH _ n _ ((katoLCShapiroH L L' Ω q hq hqs hker M n).hom x) =
      ((Abelian.Ext.mk₀ (etaleShapiroUnit (katoLCEps L L'))).comp
        ((etaleHqEquivSheafH _ n _ x).mapExactFunctor (etaleDirectImage (katoLCEps L L') AddCommGrpCat.{u}))
        (zero_add n)).comp (Abelian.Ext.mk₀ (katoLCInducedIsoApp L L' Ω q hq hqs hker M).hom) (add_zero n) := by
  have h1 := etaleR1Shapiro_sheafH (katoLCEps L L') (katoLCDirectImage_preservesEpi L L')
    ((etaleOrdinaryRestriction (katoLCEps L L') AddCommGrpCat.{u}).obj ((etaleSheafEquiv L Ω).inverse.obj M)) n
    (etaleHqEquivSheafH _ n _ x)
  rw [AddEquiv.symm_apply_apply] at h1
  have h2 := etaleHqEquivSheafH_natural (Spec (CommRingCat.of L)) n
    (katoLCInducedIsoApp L L' Ω q hq hqs hker M).hom
    (((DerivedCategory.homologyFunctor AddCommGrpCat.{u} n).map (DerivedCategory.Plus.ι.map
      (etaleR1Shapiro (katoLCEps L L') (katoLCDirectImage_preservesEpi L L')
        ((etaleOrdinaryRestriction (katoLCEps L L') AddCommGrpCat.{u}).obj
          ((etaleSheafEquiv L Ω).inverse.obj M))).hom)).hom x)
  rw [h1, Sheaf.H.map_apply] at h2
  refine Eq.trans ?_ h2
  refine congrArg (etaleHqEquivSheafH _ n _) ?_
  change ((DerivedCategory.homologyFunctor AddCommGrpCat.{u} n).map (DerivedCategory.Plus.ι.map
      ((etaleR1Shapiro (katoLCEps L L') (katoLCDirectImage_preservesEpi L L')
        ((etaleOrdinaryRestriction (katoLCEps L L') AddCommGrpCat.{u}).obj
          ((etaleSheafEquiv L Ω).inverse.obj M))).hom ≫
        (etaleGamma (Spec (CommRingCat.of L))).rightDerivedFunctorPlus.map (DerivedCategory.Plus.Q.map
          (etaleSheafInDegreeZeroMap _ (katoLCInducedIsoApp L L' Ω q hq hqs hker M).hom))))).hom x = _
  rw [Functor.map_comp, Functor.map_comp]
  rfl

end Shapiro

section ExtAlgebra

variable {𝒞 𝒟 : Type*} [Category 𝒞] [Category 𝒟] [Abelian 𝒞] [Abelian 𝒟] [HasExt 𝒞] [HasExt 𝒟]

/-- Normal form of `mk₀ α ∘ G(mk₀ β ∘ W ∘ mk₀ γ) ∘ mk₀ δ`. -/
theorem katoSG_ext_nf (G : 𝒞 ⥤ 𝒟) [G.Additive] [PreservesFiniteLimits G] [PreservesFiniteColimits G]
    {A A' B B' : 𝒞} {T Z : 𝒟} {n : ℕ} (α : T ⟶ G.obj A) (β : A ⟶ A') (W : Abelian.Ext A' B n)
    (γ : B ⟶ B') (δ : G.obj B' ⟶ Z) :
    ((Abelian.Ext.mk₀ α).comp ((((Abelian.Ext.mk₀ β).comp W (zero_add n)).comp (Abelian.Ext.mk₀ γ)
        (add_zero n)).mapExactFunctor G) (zero_add n)).comp (Abelian.Ext.mk₀ δ) (add_zero n) =
      (Abelian.Ext.mk₀ (α ≫ G.map β)).comp ((W.mapExactFunctor G).comp (Abelian.Ext.mk₀ (G.map γ ≫ δ))
        (add_zero n)) (zero_add n) := by
  rw [Abelian.Ext.mapExactFunctor_comp, Abelian.Ext.mapExactFunctor_comp, Abelian.Ext.mapExactFunctor_mk₀,
    Abelian.Ext.mapExactFunctor_mk₀, ← Abelian.Ext.mk₀_comp_mk₀ α (G.map β),
    ← Abelian.Ext.mk₀_comp_mk₀ (G.map γ) δ]
  simp only [Abelian.Ext.comp_assoc_of_second_deg_zero, Abelian.Ext.comp_assoc_of_third_deg_zero]

/-- Transport of `mk₀ a ∘ F(y) ∘ mk₀ b` along a natural isomorphism of exact functors. -/
theorem katoSG_ext_natIso {F₁ F₂ : 𝒞 ⥤ 𝒟} [F₁.Additive] [F₂.Additive] [PreservesFiniteLimits F₁]
    [PreservesFiniteColimits F₁] [PreservesFiniteLimits F₂] [PreservesFiniteColimits F₂] (θ : F₁ ≅ F₂)
    {A B : 𝒞} {T Z : 𝒟} {n : ℕ} (y : Abelian.Ext A B n) {a₁ : T ⟶ F₁.obj A} {a₂ : T ⟶ F₂.obj A}
    {b₁ : F₁.obj B ⟶ Z} {b₂ : F₂.obj B ⟶ Z} (ha : a₁ ≫ θ.hom.app A = a₂) (hb : b₁ = θ.hom.app B ≫ b₂) :
    (Abelian.Ext.mk₀ a₁).comp ((y.mapExactFunctor F₁).comp (Abelian.Ext.mk₀ b₁) (add_zero n)) (zero_add n) =
      (Abelian.Ext.mk₀ a₂).comp ((y.mapExactFunctor F₂).comp (Abelian.Ext.mk₀ b₂) (add_zero n))
        (zero_add n) := by
  subst ha hb
  rw [← Abelian.Ext.mk₀_comp_mk₀ (θ.hom.app B) b₂, ← Abelian.Ext.mk₀_comp_mk₀ a₁ (θ.hom.app A),
    ← Abelian.Ext.comp_assoc_of_third_deg_zero (y.mapExactFunctor F₁) (Abelian.Ext.mk₀ (θ.hom.app B)),
    Abelian.Ext.mapExactFunctor_comp_mk₀_natTransApp y θ.hom]
  simp only [Abelian.Ext.comp_assoc_of_second_deg_zero, Abelian.Ext.comp_assoc_of_third_deg_zero]

end ExtAlgebra

/-- Morphisms out of `ℤ` agree once they agree on `1`. -/
theorem katoSG_hom_ext_ulift {A : AddCommGrpCat.{u}} {f g : AddCommGrpCat.of (ULift.{u, 0} ℤ) ⟶ A}
    (h : f.hom ⟨1⟩ = g.hom ⟨1⟩) : f = g := by
  ext ⟨m⟩
  have e : (⟨m⟩ : ULift.{u, 0} ℤ) = m • (⟨1⟩ : ULift.{u, 0} ℤ) := ULift.ext (by simp)
  rw [e, map_zsmul, map_zsmul, h]

section Tower

variable (k : ℕ) [(katoLCPhi ℚ (Kn k) katoGTOmega).range.FiniteIndex]

attribute [local instance] katoSG_directImage_preservesFiniteColimits

/-- The concrete coinduction isomorphism against the right-adjoint isomorphism. -/
theorem katoSG_coind_counit (N : DiscreteGMod (katoGTOmega ≃ₐ[Kn k] katoGTOmega)) :
    (etaleSheafEquiv ℚ katoGTOmega).functor.map ((katoLCCoindIso ℚ (Kn k) katoGTOmega).hom.app N) ≫
        (etaleSheafEquiv ℚ katoGTOmega).counitIso.hom.app ((katoLCCoind ℚ (Kn k) katoGTOmega).obj N) =
      (katoLCRightAdjIso ℚ (Kn k) katoGTOmega).hom.app ((etaleSheafEquiv (Kn k) katoGTOmega).inverse.obj N) ≫
        (katoLCCoind ℚ (Kn k) katoGTOmega).map ((etaleSheafEquiv (Kn k) katoGTOmega).counitIso.hom.app N) := by
  have hC : (katoLCCoindIso ℚ (Kn k) katoGTOmega).hom.app N =
      ((etaleSheafEquiv ℚ katoGTOmega).toAdjunction.homEquiv _ _)
        ((katoLCRightAdjIso ℚ (Kn k) katoGTOmega).hom.app ((etaleSheafEquiv (Kn k) katoGTOmega).inverse.obj N) ≫
          (katoLCCoind ℚ (Kn k) katoGTOmega).map ((etaleSheafEquiv (Kn k) katoGTOmega).counitIso.hom.app N)) := by
    rw [Adjunction.homEquiv_unit, Functor.map_comp]
    exact (congrArg (fun i => i.hom.app N) (katoGBCCoindIso_eq k)).trans (katoGBCoindIso_hom_app k N)
  rw [hC]
  exact ((etaleSheafEquiv ℚ katoGTOmega).toAdjunction.homEquiv_counit _ _ _).symm.trans
    (Equiv.symm_apply_apply _ _)

/-- **Degree zero, coefficient side.** -/
theorem katoSG_right (M : DiscreteGMod (katoGTOmega ≃ₐ[ℚ] katoGTOmega)) :
    (etaleSheafEquiv ℚ katoGTOmega).symm.inverse.map (katoLCInducedIsoApp ℚ (Kn k) katoGTOmega (katoGBQ k)
        (katoGBQ_continuous k) (katoGBQ_surjective k) (katoGBQ_ker k) M).hom ≫
      (etaleSheafEquiv ℚ katoGTOmega).counitIso.hom.app ((galCoindTensor (katoGBQ k) (katoGBQ_continuous k)).obj M) =
    (katoLCRightAdjIso ℚ (Kn k) katoGTOmega).hom.app
        ((etaleOrdinaryRestriction (katoLCEps ℚ (Kn k)) AddCommGrpCat).obj
          ((etaleSheafEquiv ℚ katoGTOmega).inverse.obj M)) ≫
      (katoLCCoind ℚ (Kn k) katoGTOmega).map ((katoLCResIso ℚ (Kn k) katoGTOmega).app M).inv ≫
      ((galCoindResIso (katoLCPhi ℚ (Kn k) katoGTOmega) (katoGBQ k) (katoGBQ_surjective k) (katoGBQ_ker k)
        (katoGBQ_continuous k) (katoLCPhi_continuous ℚ (Kn k) katoGTOmega)
        (katoLCPhi_isOpenMap ℚ (Kn k) katoGTOmega)).app M).hom := by
  have hInd : (katoLCInducedIsoApp ℚ (Kn k) katoGTOmega (katoGBQ k) (katoGBQ_continuous k)
      (katoGBQ_surjective k) (katoGBQ_ker k) M).hom =
      (etaleDirectImage (katoLCEps ℚ (Kn k)) AddCommGrpCat).map ((katoLCPullbackIso ℚ (Kn k) katoGTOmega).hom.app M) ≫
        (katoLCCoindIso ℚ (Kn k) katoGTOmega).hom.app ((katoLCRes ℚ (Kn k) katoGTOmega).obj M) ≫
        (etaleSheafEquiv ℚ katoGTOmega).inverse.map ((galCoindResIso (katoLCPhi ℚ (Kn k) katoGTOmega) (katoGBQ k)
          (katoGBQ_surjective k) (katoGBQ_ker k) (katoGBQ_continuous k) (katoLCPhi_continuous ℚ (Kn k) katoGTOmega)
          (katoLCPhi_isOpenMap ℚ (Kn k) katoGTOmega)).hom.app M) := by
    rfl
  have hRes : ((katoLCResIso ℚ (Kn k) katoGTOmega).app M).inv =
      (etaleSheafEquiv (Kn k) katoGTOmega).functor.map ((katoLCPullbackIso ℚ (Kn k) katoGTOmega).hom.app M) ≫
        (etaleSheafEquiv (Kn k) katoGTOmega).counitIso.hom.app ((katoLCRes ℚ (Kn k) katoGTOmega).obj M) := by
    simp [katoLCResIso]
  have hcn := (etaleSheafEquiv ℚ katoGTOmega).counitIso.hom.naturality ((galCoindResIso (katoLCPhi ℚ (Kn k)
    katoGTOmega) (katoGBQ k) (katoGBQ_surjective k) (katoGBQ_ker k) (katoGBQ_continuous k)
    (katoLCPhi_continuous ℚ (Kn k) katoGTOmega) (katoLCPhi_isOpenMap ℚ (Kn k) katoGTOmega)).hom.app M)
  simp only [Functor.comp_map, Functor.id_map] at hcn
  have hnat := (katoLCRightAdjIso ℚ (Kn k) katoGTOmega).hom.naturality
    ((katoLCPullbackIso ℚ (Kn k) katoGTOmega).hom.app M)
  simp only [Functor.comp_map] at hnat
  have hcc := katoSG_coind_counit k ((katoLCRes ℚ (Kn k) katoGTOmega).obj M)
  rw [hInd, hRes]
  change (etaleSheafEquiv ℚ katoGTOmega).functor.map _ ≫ _ = _
  rw [Functor.map_comp, Functor.map_comp, Category.assoc, Category.assoc]
  erw [hcn]
  erw [reassoc_of% hcc]
  erw [reassoc_of% hnat]
  rfl

/-- **Degree zero, unit side**, checked on the generator `1` through germs. -/
theorem katoSG_left :
    ((etaleSheafEquivConstantIso ℚ katoGTOmega).inv ≫
        (etaleSheafEquiv ℚ katoGTOmega).symm.inverse.map (etaleShapiroUnit (katoLCEps ℚ (Kn k)))) ≫
        (katoLCRightAdjIso ℚ (Kn k) katoGTOmega).hom.app (etaleConstZ (Spec (CommRingCat.of (Kn k)))) =
      ((katoLCAdj ℚ (Kn k) katoGTOmega).unit.app (trivialZ (katoGTOmega ≃ₐ[ℚ] katoGTOmega)) ≫
        (katoLCCoind ℚ (Kn k) katoGTOmega).map (katoLCResTrivialIso ℚ (Kn k) katoGTOmega).hom) ≫
        (katoLCCoind ℚ (Kn k) katoGTOmega).map (etaleSheafEquivConstantIso (Kn k) katoGTOmega).inv := by
  have hΘ : (katoLCRightAdjIso ℚ (Kn k) katoGTOmega).hom.app (etaleConstZ (Spec (CommRingCat.of (Kn k)))) =
      katoGBCTheta k (etaleConstZ (Spec (CommRingCat.of (Kn k)))) := katoGBCRightAdjIso_hom_app k _
  rw [hΘ]
  apply ObjectProperty.hom_ext
  apply Action.Hom.ext
  apply katoSG_hom_ext_ulift
  apply Subtype.ext
  funext g
  obtain ⟨k0⟩ := IsCofiltered.nonempty (C := (point ℚ katoGTOmega).fiber.Elements)
  let p : (point ℚ katoGTOmega).fiber.obj (⊤_ (Spec (CommRingCat.of ℚ)).Etale) :=
    (point ℚ katoGTOmega).fiber.map (terminal.from k0.obj) k0.val
  have hc : (etaleSheafEquivConstantIso ℚ katoGTOmega).inv.hom.hom.hom ⟨1⟩ =
      ((point ℚ katoGTOmega).toPresheafFiber _ p (etaleConstZ (Spec (CommRingCat.of ℚ))).obj).hom
        (etaleConstZHomGamma _ _ (𝟙 _)) :=
    ConcreteCategory.congr_hom (PointAction.presheafFiberSheafifyConstIso_inv (point ℚ katoGTOmega)
      (AddCommGrpCat.of (ULift.{0, 0} ℤ)) _ p) ⟨1⟩
  have hu : ((etaleShapiroUnit (katoLCEps ℚ (Kn k))).hom.app (op (⊤_ (Spec (CommRingCat.of ℚ)).Etale))).hom
        (etaleConstZHomGamma _ _ (𝟙 _)) =
      ((etaleDirectImageGammaIso (katoLCEps ℚ (Kn k))).inv.app (etaleConstZ _)).hom
        (etaleConstZHomGamma _ _ (𝟙 _)) := by
    have h := etaleConstZHomGamma_comp (Spec (CommRingCat.of ℚ)) (𝟙 (etaleConstZ _))
      (etaleShapiroUnit (katoLCEps ℚ (Kn k)))
    rw [Category.id_comp] at h
    exact h.symm.trans (etaleConstZHomGamma_shapiroUnit _)
  obtain ⟨φ, hφ⟩ : ∃ φ : op (⊤_ (Spec (CommRingCat.of (Kn k))).Etale) ⟶
      op ((etaleBaseChange (katoLCEps ℚ (Kn k))).obj (⊤_ (Spec (CommRingCat.of ℚ)).Etale)),
      ∀ s, ((etaleDirectImageGammaIso (katoLCEps ℚ (Kn k))).inv.app
        (etaleConstZ (Spec (CommRingCat.of (Kn k))))).hom s =
          ((etaleConstZ (Spec (CommRingCat.of (Kn k)))).obj.map φ).hom s := ⟨_, fun _ => rfl⟩
  have hΓ : ((etaleDirectImageGammaIso (katoLCEps ℚ (Kn k))).inv.app
        (etaleConstZ (Spec (CommRingCat.of (Kn k))))).hom (etaleConstZHomGamma _ _ (𝟙 _)) =
      ((toSheafify (Spec (CommRingCat.of (Kn k))).smallEtaleTopology
        ((Functor.const _).obj (AddCommGrpCat.of (ULift.{0, 0} ℤ)))).app
          (op ((etaleBaseChange (katoLCEps ℚ (Kn k))).obj (⊤_ (Spec (CommRingCat.of ℚ)).Etale)))).hom ⟨1⟩ := by
    rw [hφ]
    exact (ConcreteCategory.congr_hom ((toSheafify (Spec (CommRingCat.of (Kn k))).smallEtaleTopology
      ((Functor.const _).obj (AddCommGrpCat.of (ULift.{0, 0} ℤ)))).naturality φ) ⟨1⟩).symm
  show ((katoGBCTheta k _).hom.hom.hom (((etaleSheafEquiv ℚ katoGTOmega).functor.map
      (etaleShapiroUnit (katoLCEps ℚ (Kn k)))).hom.hom.hom
        ((etaleSheafEquivConstantIso ℚ katoGTOmega).inv.hom.hom.hom ⟨1⟩))).1 g =
    (etaleSheafEquivConstantIso (Kn k) katoGTOmega).inv.hom.hom.hom ⟨1⟩
  rw [hc]
  erw [katoGBC_stalk_map_germ]
  erw [hu]
  erw [katoGBCTheta_germ k _ _ p]
  erw [hΓ]
  exact (ConcreteCategory.congr_hom (PointAction.presheafFiberSheafifyConstIso_inv (point (Kn k) katoGTOmega)
    (AddCommGrpCat.of (ULift.{0, 0} ℤ)) ((etaleBaseChange (katoLCEps ℚ (Kn k))).obj (⊤_ (Spec (CommRingCat.of ℚ)).Etale))
    (katoGBCLift (⊤_ (Spec (CommRingCat.of ℚ)).Etale) ((galAction ℚ katoGTOmega).smul g p))) ⟨1⟩).symm

variable {k} in
/-- The Galois side in normal form. -/
theorem katoSG_galois_side (n : ℕ) (M : DiscreteGMod (katoGTOmega ≃ₐ[ℚ] katoGTOmega))
    (y : ((etaleOrdinaryRestriction (katoLCEps ℚ (Kn k)) AddCommGrpCat.{0}).obj
      ((etaleSheafEquiv ℚ katoGTOmega).inverse.obj M)).H n) :
    katoLCGaloisCoefficient ℚ (Kn k) katoGTOmega (katoGBQ k) (katoGBQ_continuous k)
        (katoGBQ_surjective k) (katoGBQ_ker k) M n
        ((etaleCohomologyEquiv (Kn k) katoGTOmega _ n y).comp
          (Abelian.Ext.mk₀ ((katoLCResIso ℚ (Kn k) katoGTOmega).app M).inv) (add_zero n)) =
      (Abelian.Ext.mk₀ (((katoLCAdj ℚ (Kn k) katoGTOmega).unit.app (trivialZ (katoGTOmega ≃ₐ[ℚ] katoGTOmega)) ≫
          (katoLCCoind ℚ (Kn k) katoGTOmega).map (katoLCResTrivialIso ℚ (Kn k) katoGTOmega).hom) ≫
          (katoLCCoind ℚ (Kn k) katoGTOmega).map (etaleSheafEquivConstantIso (Kn k) katoGTOmega).inv)).comp
        ((y.mapExactFunctor
          ((etaleSheafEquiv (Kn k) katoGTOmega).symm.inverse ⋙ katoLCCoind ℚ (Kn k) katoGTOmega)).comp
          (Abelian.Ext.mk₀ ((katoLCCoind ℚ (Kn k) katoGTOmega).map ((katoLCResIso ℚ (Kn k) katoGTOmega).app M).inv ≫
            (((galCoindResIso (katoLCPhi ℚ (Kn k) katoGTOmega) (katoGBQ k) (katoGBQ_surjective k)
              (katoGBQ_ker k) (katoGBQ_continuous k) (katoLCPhi_continuous ℚ (Kn k) katoGTOmega)
              (katoLCPhi_isOpenMap ℚ (Kn k) katoGTOmega)).app M).hom :
                (katoLCCoind ℚ (Kn k) katoGTOmega).obj ((katoLCRes ℚ (Kn k) katoGTOmega).obj M) ⟶ _)))
          (add_zero n)) (zero_add n) := by
  rw [katoSG_cohEquiv_apply, Abelian.Ext.comp_mapExactFunctor]
  show (katoLCGaloisShapiro ℚ (Kn k) katoGTOmega ((katoLCRes ℚ (Kn k) katoGTOmega).obj M) n _).comp
    (Abelian.Ext.mk₀ (((galCoindResIso (katoLCPhi ℚ (Kn k) katoGTOmega) (katoGBQ k) (katoGBQ_surjective k)
      (katoGBQ_ker k) (katoGBQ_continuous k) (katoLCPhi_continuous ℚ (Kn k) katoGTOmega)
      (katoLCPhi_isOpenMap ℚ (Kn k) katoGTOmega)).app M).hom :
        (katoLCCoind ℚ (Kn k) katoGTOmega).obj ((katoLCRes ℚ (Kn k) katoGTOmega).obj M) ⟶ _)) (add_zero n) = _
  rw [katoSG_galoisShapiro_eq]
  exact katoSG_ext_nf (katoLCCoind ℚ (Kn k) katoGTOmega) _ _ _ _ _

variable {k} in
/-- The étale side in normal form. -/
theorem katoSG_etale_side (n : ℕ) (M : DiscreteGMod (katoGTOmega ≃ₐ[ℚ] katoGTOmega))
    (x : (DerivedCategory.homologyFunctor AddCommGrpCat.{0} (n : ℤ)).obj (DerivedCategory.Plus.ι.obj
      ((etaleGamma (Spec (CommRingCat.of (Kn k)))).rightDerivedFunctorPlus.obj (DerivedCategory.Plus.Q.obj
        (etaleSheafInDegreeZero _ ((etaleOrdinaryRestriction (katoLCEps ℚ (Kn k)) AddCommGrpCat.{0}).obj
          ((etaleSheafEquiv ℚ katoGTOmega).inverse.obj M))))))) :
    (etaleCohomologyEquiv ℚ katoGTOmega _ n (etaleHqEquivSheafH _ n _
          ((katoLCShapiroH ℚ (Kn k) katoGTOmega (katoGBQ k) (katoGBQ_continuous k) (katoGBQ_surjective k)
            (katoGBQ_ker k) M n).hom x))).comp
        (Abelian.Ext.mk₀ ((etaleSheafEquiv ℚ katoGTOmega).counitIso.hom.app
          ((galCoindTensor (katoGBQ k) (katoGBQ_continuous k)).obj M))) (add_zero n) =
      (Abelian.Ext.mk₀ ((etaleSheafEquivConstantIso ℚ katoGTOmega).inv ≫
          (etaleSheafEquiv ℚ katoGTOmega).symm.inverse.map (etaleShapiroUnit (katoLCEps ℚ (Kn k))))).comp
        (((etaleHqEquivSheafH _ n _ x).mapExactFunctor
          (etaleDirectImage (katoLCEps ℚ (Kn k)) AddCommGrpCat.{0} ⋙ (etaleSheafEquiv ℚ katoGTOmega).symm.inverse)).comp
          (Abelian.Ext.mk₀ ((etaleSheafEquiv ℚ katoGTOmega).symm.inverse.map
            (katoLCInducedIsoApp ℚ (Kn k) katoGTOmega (katoGBQ k) (katoGBQ_continuous k) (katoGBQ_surjective k)
              (katoGBQ_ker k) M).hom ≫
            ((etaleSheafEquiv ℚ katoGTOmega).counitIso.hom.app ((galCoindTensor (katoGBQ k)
              (katoGBQ_continuous k)).obj M) : (etaleSheafEquiv ℚ katoGTOmega).symm.inverse.obj
                ((etaleSheafEquiv ℚ katoGTOmega).inverse.obj ((galCoindTensor (katoGBQ k)
                  (katoGBQ_continuous k)).obj M)) ⟶ _))) (add_zero n)) (zero_add n) := by
  rw [katoSG_shapiroH_apply, katoSG_cohEquiv_apply, Abelian.Ext.comp_mapExactFunctor]
  exact katoSG_ext_nf (etaleSheafEquiv ℚ katoGTOmega).symm.inverse _ _ _ _ _

/-- **Étale Shapiro versus Galois Shapiro for `ℚ ⊆ K_k`, in every degree.** -/
theorem katoLCShapiro_galois_deg (n : ℕ) (M : DiscreteGMod (katoGTOmega ≃ₐ[ℚ] katoGTOmega))
    (x : (DerivedCategory.homologyFunctor AddCommGrpCat.{0} (n : ℤ)).obj (DerivedCategory.Plus.ι.obj
      ((etaleGamma (Spec (CommRingCat.of (Kn k)))).rightDerivedFunctorPlus.obj (DerivedCategory.Plus.Q.obj
        (etaleSheafInDegreeZero _ ((etaleOrdinaryRestriction (katoLCEps ℚ (Kn k)) AddCommGrpCat.{0}).obj
          ((etaleSheafEquiv ℚ katoGTOmega).inverse.obj M))))))) :
    katoLCGaloisCoefficient ℚ (Kn k) katoGTOmega (katoGBQ k) (katoGBQ_continuous k) (katoGBQ_surjective k)
        (katoGBQ_ker k) M n
        ((etaleCohomologyEquiv (Kn k) katoGTOmega _ n (etaleHqEquivSheafH _ n _ x)).comp
          (Abelian.Ext.mk₀ ((katoLCResIso ℚ (Kn k) katoGTOmega).app M).inv) (add_zero n)) =
      (etaleCohomologyEquiv ℚ katoGTOmega _ n (etaleHqEquivSheafH _ n _
          ((katoLCShapiroH ℚ (Kn k) katoGTOmega (katoGBQ k) (katoGBQ_continuous k) (katoGBQ_surjective k)
            (katoGBQ_ker k) M n).hom x))).comp
        (Abelian.Ext.mk₀ ((etaleSheafEquiv ℚ katoGTOmega).counitIso.hom.app
          ((galCoindTensor (katoGBQ k) (katoGBQ_continuous k)).obj M))) (add_zero n) := by
  rw [katoSG_galois_side, katoSG_etale_side]
  exact (katoSG_ext_natIso
    (F₁ := etaleDirectImage (katoLCEps ℚ (Kn k)) AddCommGrpCat.{0} ⋙ (etaleSheafEquiv ℚ katoGTOmega).symm.inverse)
    (F₂ := (etaleSheafEquiv (Kn k) katoGTOmega).symm.inverse ⋙ katoLCCoind ℚ (Kn k) katoGTOmega)
    (katoLCRightAdjIso ℚ (Kn k) katoGTOmega) (etaleHqEquivSheafH _ n _ x) (katoSG_left k) (katoSG_right k M)).symm

/-- **C4 step (d), `katoLCShapiro_galois`** (degree `1`, `ℚ ⊆ K_k ⊆ katoGTOmega`, `q = katoGBQ k`). -/
theorem katoLCShapiro_galois (M : DiscreteGMod (katoGTOmega ≃ₐ[ℚ] katoGTOmega))
    (x : (DerivedCategory.homologyFunctor AddCommGrpCat.{0} 1).obj (DerivedCategory.Plus.ι.obj
      ((etaleGamma (Spec (CommRingCat.of (Kn k)))).rightDerivedFunctorPlus.obj (DerivedCategory.Plus.Q.obj
        (etaleSheafInDegreeZero _ ((etaleOrdinaryRestriction (katoGTEps k) AddCommGrpCat.{0}).obj
          ((etaleSheafEquiv ℚ katoGTOmega).inverse.obj M))))))) :
    katoLCGaloisCoefficient ℚ (Kn k) katoGTOmega (katoGBQ k) (katoGBQ_continuous k) (katoGBQ_surjective k)
        (katoGBQ_ker k) M 1
        ((etaleCohomologyEquiv (Kn k) katoGTOmega _ 1 (etaleHqEquivSheafH _ 1 _ x)).comp
          (Abelian.Ext.mk₀ ((katoLCResIso ℚ (Kn k) katoGTOmega).app M).inv) (add_zero 1)) =
      (etaleCohomologyEquiv ℚ katoGTOmega _ 1 (etaleHqEquivSheafH _ 1 _
          ((katoLCShapiroH ℚ (Kn k) katoGTOmega (katoGBQ k) (katoGBQ_continuous k) (katoGBQ_surjective k)
            (katoGBQ_ker k) M 1).hom x))).comp
        (Abelian.Ext.mk₀ ((etaleSheafEquiv ℚ katoGTOmega).counitIso.hom.app
          ((galCoindTensor (katoGBQ k) (katoGBQ_continuous k)).obj M))) (add_zero 1) :=
  katoLCShapiro_galois_deg k 1 M x

end Tower

section Export

attribute [local instance] katoGBFiniteIndex

/-- **The C4 (d) export, in the form consumed downstream**: for every level `n`, every discrete
`Gal(ℚ̄/ℚ)`-module `A` and every class `x` in degree `1` of the restricted sheaf over `K_n`. -/
theorem katoLCShapiroGaloisKn_proof : ∀ (n : ℕ) (A : DiscreteGMod (katoGTOmega ≃ₐ[ℚ] katoGTOmega))
    (x : (DerivedCategory.homologyFunctor AddCommGrpCat.{0} 1).obj (DerivedCategory.Plus.ι.obj
      ((etaleGamma (Spec (CommRingCat.of (Kn n)))).rightDerivedFunctorPlus.obj
        (DerivedCategory.Plus.Q.obj (etaleSheafInDegreeZero _
          ((etaleOrdinaryRestriction (katoGTEps n) AddCommGrpCat).obj
            ((etaleSheafEquiv ℚ katoGTOmega).inverse.obj A))))))),
    katoLCGaloisCoefficient ℚ (Kn n) katoGTOmega (katoGBQ n) (katoGBQ_continuous n) (katoGBQ_surjective n)
        (katoGBQ_ker n) A 1
        ((etaleCohomologyEquiv (Kn n) katoGTOmega
          ((etaleOrdinaryRestriction (katoGTEps n) AddCommGrpCat).obj ((etaleSheafEquiv ℚ katoGTOmega).inverse.obj A))
          1 (etaleHqEquivSheafH (Spec (CommRingCat.of (Kn n))) 1
            ((etaleOrdinaryRestriction (katoGTEps n) AddCommGrpCat).obj
              ((etaleSheafEquiv ℚ katoGTOmega).inverse.obj A)) x)).comp
          (Abelian.Ext.mk₀ ((katoLCResIso ℚ (Kn n) katoGTOmega).app A).inv) (add_zero 1)) =
      (etaleCohomologyEquiv ℚ katoGTOmega _ 1 (etaleHqEquivSheafH (Spec (CommRingCat.of ℚ)) 1 _
        ((katoLCShapiroH ℚ (Kn n) katoGTOmega (katoGBQ n) (katoGBQ_continuous n) (katoGBQ_surjective n)
          (katoGBQ_ker n) A 1).hom x))).comp
        (Abelian.Ext.mk₀ ((etaleSheafEquiv ℚ katoGTOmega).counitIso.hom.app
          ((galCoindTensor (katoGBQ n) (katoGBQ_continuous n)).obj A))) (add_zero 1) :=
  fun n A x => katoLCShapiro_galois n A x

end Export

end ZInQ.Manuscript.RC.KatoSupport
