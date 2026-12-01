import ZInQKernel.Contrib.OneProof.K16IwasawaGlueCone
import ZInQKernel.Contrib.OneProof.IwasawaLimitK16Induced

/-! # Naturality of the trait splitting of the K16 cofiber cohomology

For the chosen cofibers (`etaleK16GlueCone`, functorial by `k16ConeFunctor`), the restriction
maps `RΓ(Y, B_F) ⟶ RΓ(T, B_{T, t_U^* F})` (`etaleLocalSquareHom₃`) are natural in the coefficient
sheaf `F`.

* `pretriangulated_hom₃_unique`: two maps out of the third object of a distinguished triangle
  that agree after the second arrow coincide, when `obj₁⟦1⟧ ≤ -1` and the target is `≥ 1`.
* `etaleBaseChangeHom₂_naturality`, `etaleTraitIso₂_hom_naturality`: naturality of the
  base-change components.
* `etaleLocalBaseChangeTriangleHom_hom₃_naturality`: the third component of the base-change
  morphism of triangles (a chosen completion) is natural for the chosen cofibers.
* `etaleLocalSquareHom₃_naturality`: the restriction maps are natural.
* `etaleK16TraitTerm`, `etaleK16SplitNat`: the trait terms `F ↦ H^q(RΓ(T, B_{T, t_U^* F}))` as
  functors and the restriction maps as a natural transformation.
-/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
open ZInQ.Manuscript.RC.IwasawaLimit

noncomputable section

namespace ZInQ.Manuscript.RC.KatoSupport

universe u

attribute [local instance] etaleInverseImageDerivedCategory etaleInverseImageDerivedAb

section Unique

variable {C : Type*} [Category C] [Preadditive C] [HasZeroObject C] [HasShift C ℤ]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]

/-- Two maps out of the third object of a distinguished triangle that agree after the second
arrow coincide, provided every map `obj₁⟦1⟧ ⟶ Z` vanishes. -/
theorem pretriangulated_hom₃_unique (T : Triangle C) (hT : T ∈ distTriang C) {Z : C}
    (x y : T.obj₃ ⟶ Z) (h : T.mor₂ ≫ x = T.mor₂ ≫ y)
    (h0 : ∀ φ : T.obj₁⟦(1 : ℤ)⟧ ⟶ Z, φ = 0) : x = y := by
  have hz : T.mor₂ ≫ (x - y) = 0 := by rw [Preadditive.comp_sub, h, sub_self]
  obtain ⟨φ, hφ⟩ := Triangle.yoneda_exact₃ T hT (x - y) hz
  rw [← sub_eq_zero, hφ, h0 φ, comp_zero]

end Unique

section Nat

variable {TU U T Y : Scheme.{u}} (j : U ⟶ Y) [IsOpenImmersion j] (t : T ⟶ Y)
  (jT : TU ⟶ T) [IsOpenImmersion jT] (tU : TU ⟶ U) (hsq : jT ≫ t = tU ≫ j)

omit [IsOpenImmersion j] [IsOpenImmersion jT] in
/-- Naturality of the second base-change component in the complex. -/
theorem etaleBaseChangeHom₂_naturality {K L : CochainComplex.Plus (EtaleAb U)} (κ : K ⟶ L) :
    (etaleInverseImage t).rightDerivedFunctorPlus.map
        ((etaleDirectImage j AddCommGrpCat.{u}).rightDerivedFunctorPlus.map
          (DerivedCategory.Plus.Q.map κ)) ≫ etaleBaseChangeHom₂ j t jT tU hsq L =
      etaleBaseChangeHom₂ j t jT tU hsq K ≫
        (etaleDirectImage jT AddCommGrpCat.{u}).rightDerivedFunctorPlus.map
          (DerivedCategory.Plus.Q.map ((etaleInverseImage tU).mapCochainComplexPlus.map κ)) := by
  have hb := (etaleDerivedBaseChange j t jT tU hsq).naturality (DerivedCategory.Plus.Q.map κ)
  dsimp only [Functor.comp_map] at hb
  have hu := (etaleInverseImage tU).rightDerivedFunctorPlusUnit.naturality κ
  dsimp only [Functor.comp_map, Functor.comp_obj] at hu
  have hu' : (etaleInverseImage tU).rightDerivedFunctorPlus.map (DerivedCategory.Plus.Q.map κ) ≫
      inv ((etaleInverseImage tU).rightDerivedFunctorPlusUnit.app L) =
      inv ((etaleInverseImage tU).rightDerivedFunctorPlusUnit.app K) ≫
        DerivedCategory.Plus.Q.map ((etaleInverseImage tU).mapCochainComplexPlus.map κ) := by
    rw [IsIso.eq_inv_comp, ← Category.assoc, ← hu, Category.assoc, IsIso.hom_inv_id,
      Category.comp_id]
  dsimp only [etaleBaseChangeHom₂]
  rw [← Category.assoc, hb, Category.assoc, Category.assoc, ← Functor.map_comp, ← Functor.map_comp,
    hu']

omit [IsOpenImmersion jT] in
/-- Naturality of the second trait comparison in the sheaf. -/
theorem etaleTraitIso₂_hom_naturality {F G : EtaleAb U} (α : F ⟶ G) :
    (etaleDirectImage jT AddCommGrpCat.{u}).rightDerivedFunctorPlus.map
        (DerivedCategory.Plus.Q.map ((etaleInverseImage tU).mapCochainComplexPlus.map
          (etaleSheafInDegreeZeroMap U α))) ≫ (etaleTraitIso₂ jT tU G).hom =
      (etaleTraitIso₂ jT tU F).hom ≫
        (etaleDirectImage jT AddCommGrpCat.{u}).rightDerivedFunctorPlus.map
          (DerivedCategory.Plus.Q.map (etaleSheafInDegreeZeroMap TU
            ((etaleInverseImage tU).map α))) := by
  dsimp only [etaleTraitIso₂, Functor.mapIso_hom]
  rw [← Functor.map_comp, ← Functor.map_comp, ← Functor.map_comp, ← Functor.map_comp,
    etaleInverseImageDegreeZeroIso_hom_naturality]

omit [IsOpenImmersion j] in
/-- `t^*` of `j_* F[0]` (as a complex) is `≤ 0`, so its shift is `≤ -1`. -/
theorem etalePulledDirectImage_shift_isLE (F : EtaleAb U) :
    DerivedCategory.Plus.TStructure.t.IsLE
      (((etaleInverseImage t).rightDerivedFunctorPlus.obj (DerivedCategory.Plus.Q.obj
        ((etaleDirectImage j AddCommGrpCat.{u}).mapCochainComplexPlus.obj
          (etaleSheafInDegreeZero U F))))⟦(1 : ℤ)⟧) (-1) := by
  let K' := (etaleInverseImage t).mapCochainComplexPlus.obj
    ((etaleDirectImage j AddCommGrpCat.{u}).mapCochainComplexPlus.obj (etaleSheafInDegreeZero U F))
  have hK : K'.obj.IsStrictlyLE 0 := by
    rw [CochainComplex.isStrictlyLE_iff]
    intro i hi
    exact (etaleInverseImage t).map_isZero ((etaleDirectImage j AddCommGrpCat.{u}).map_isZero
      (((CochainComplex.singleFunctor (EtaleAb U) 0).obj F).isZero_of_isStrictlyLE 0 i hi))
  have h1 : DerivedCategory.TStructure.t.IsLE
      ((CochainComplex.Plus.ι (EtaleAb T) ⋙ DerivedCategory.Q).obj K') 0 :=
    (DerivedCategory.isLE_Q_obj_iff K'.obj 0).mpr inferInstance
  have h2 : DerivedCategory.TStructure.t.IsLE
      (DerivedCategory.Plus.ι.obj (DerivedCategory.Plus.Q.obj K')) 0 :=
    DerivedCategory.TStructure.t.isLE_of_iso
      ((DerivedCategory.Plus.QCompιIso (EtaleAb T)).app K').symm 0
  have h3 : DerivedCategory.Plus.TStructure.t.IsLE
      (((etaleInverseImage t).mapCochainComplexPlus ⋙ DerivedCategory.Plus.Q).obj
        ((etaleDirectImage j AddCommGrpCat.{u}).mapCochainComplexPlus.obj
          (etaleSheafInDegreeZero U F))) 0 :=
    (DerivedCategory.Plus.isLE_ι_obj_iff _ 0).mp h2
  have h4 : DerivedCategory.Plus.TStructure.t.IsLE
      ((etaleInverseImage t).rightDerivedFunctorPlus.obj (DerivedCategory.Plus.Q.obj
        ((etaleDirectImage j AddCommGrpCat.{u}).mapCochainComplexPlus.obj
          (etaleSheafInDegreeZero U F)))) 0 :=
    DerivedCategory.Plus.TStructure.t.isLE_of_iso
      (asIso ((etaleInverseImage t).rightDerivedFunctorPlusUnit.app _)) 0
  exact DerivedCategory.Plus.TStructure.t.isLE_shift _ 0 1 (-1) (by norm_num)

/-- The base-change morphism of triangles for the chosen cofibers. -/
abbrev etaleK16BCHom (F : EtaleAb U) :=
  etaleLocalBaseChangeTriangleHom j t jT tU hsq F (etaleK16GlueConeG j F)
    (etaleK16GlueConeH j F) (etaleK16GlueCone_distinguished j F)
    (etaleK16GlueConeG jT ((etaleInverseImage tU).obj F))
    (etaleK16GlueConeH jT ((etaleInverseImage tU).obj F))
    (etaleK16GlueCone_distinguished jT ((etaleInverseImage tU).obj F))

omit [IsOpenImmersion j] [IsOpenImmersion jT] in
/-- **Naturality of the base-change comparison of cofibers** for the chosen cofibers. -/
theorem etaleLocalBaseChangeTriangleHom_hom₃_naturality {F G : EtaleAb U} (α : F ⟶ G) :
    (etaleInverseImage t).rightDerivedFunctorPlus.map (etaleK16GlueConeMap j α) ≫
        (etaleK16BCHom j t jT tU hsq G).hom₃ =
      (etaleK16BCHom j t jT tU hsq F).hom₃ ≫
        etaleK16GlueConeMap jT ((etaleInverseImage tU).map α) := by
  refine pretriangulated_hom₃_unique _
    ((etaleInverseImage t).rightDerivedFunctorPlus.map_distinguished _
      (etaleUnitTriangle_distinguished j F _ _ (etaleK16GlueCone_distinguished j F))) _ _ ?_ ?_
  · have hcG : (etaleInverseImage t).rightDerivedFunctorPlus.map (etaleK16GlueConeG j G) ≫
        (etaleK16BCHom j t jT tU hsq G).hom₃ =
        etaleBaseChangeHom₂ j t jT tU hsq (etaleSheafInDegreeZero U G) ≫
          (etaleTraitIso₂ jT tU G).hom ≫ etaleK16GlueConeG jT ((etaleInverseImage tU).obj G) :=
      (etaleK16BCHom j t jT tU hsq G).comm₂
    have hcF : (etaleInverseImage t).rightDerivedFunctorPlus.map (etaleK16GlueConeG j F) ≫
        (etaleK16BCHom j t jT tU hsq F).hom₃ =
        etaleBaseChangeHom₂ j t jT tU hsq (etaleSheafInDegreeZero U F) ≫
          (etaleTraitIso₂ jT tU F).hom ≫ etaleK16GlueConeG jT ((etaleInverseImage tU).obj F) :=
      (etaleK16BCHom j t jT tU hsq F).comm₂
    have hsF := k16GlueConeMap_spec j α
    have hsT := k16GlueConeMap_spec jT ((etaleInverseImage tU).map α)
    have hb := etaleBaseChangeHom₂_naturality j t jT tU hsq (etaleSheafInDegreeZeroMap U α)
    have ht := etaleTraitIso₂_hom_naturality jT tU α
    change (etaleInverseImage t).rightDerivedFunctorPlus.map (etaleK16GlueConeG j F) ≫
        (etaleInverseImage t).rightDerivedFunctorPlus.map (etaleK16GlueConeMap j α) ≫
          (etaleK16BCHom j t jT tU hsq G).hom₃ =
      (etaleInverseImage t).rightDerivedFunctorPlus.map (etaleK16GlueConeG j F) ≫
        (etaleK16BCHom j t jT tU hsq F).hom₃ ≫
          etaleK16GlueConeMap jT ((etaleInverseImage tU).map α)
    have hb' : (etaleInverseImage t).rightDerivedFunctorPlus.map
          ((etaleDerivedDirectImage j).map (DerivedCategory.Plus.Q.map
            (etaleSheafInDegreeZeroMap U α))) ≫
          etaleBaseChangeHom₂ j t jT tU hsq (etaleSheafInDegreeZero U G) =
        etaleBaseChangeHom₂ j t jT tU hsq (etaleSheafInDegreeZero U F) ≫
          (etaleDirectImage jT AddCommGrpCat.{u}).rightDerivedFunctorPlus.map
            (DerivedCategory.Plus.Q.map ((etaleInverseImage tU).mapCochainComplexPlus.map
              (etaleSheafInDegreeZeroMap U α))) := hb
    have hsT' : etaleK16GlueConeG jT ((etaleInverseImage tU).obj F) ≫
          etaleK16GlueConeMap jT ((etaleInverseImage tU).map α) =
        (etaleDirectImage jT AddCommGrpCat.{u}).rightDerivedFunctorPlus.map
          (DerivedCategory.Plus.Q.map (etaleSheafInDegreeZeroMap TU ((etaleInverseImage tU).map α))) ≫
          etaleK16GlueConeG jT ((etaleInverseImage tU).obj G) := hsT
    have E1 : (etaleInverseImage t).rightDerivedFunctorPlus.map (etaleK16GlueConeG j F) ≫
        (etaleInverseImage t).rightDerivedFunctorPlus.map (etaleK16GlueConeMap j α) ≫
          (etaleK16BCHom j t jT tU hsq G).hom₃ =
        (etaleInverseImage t).rightDerivedFunctorPlus.map
            ((etaleDerivedDirectImage j).map (DerivedCategory.Plus.Q.map
              (etaleSheafInDegreeZeroMap U α))) ≫
          ((etaleInverseImage t).rightDerivedFunctorPlus.map (etaleK16GlueConeG j G) ≫
            (etaleK16BCHom j t jT tU hsq G).hom₃) := by
      rw [← Category.assoc, ← Functor.map_comp, hsF, Functor.map_comp, Category.assoc]
    have hb2 : ∀ {Z} (h : (etaleDirectImage jT AddCommGrpCat.{u}).rightDerivedFunctorPlus.obj
          (DerivedCategory.Plus.Q.obj ((etaleInverseImage tU).mapCochainComplexPlus.obj
            (etaleSheafInDegreeZero U G))) ⟶ Z),
        (etaleInverseImage t).rightDerivedFunctorPlus.map
          ((etaleDerivedDirectImage j).map (DerivedCategory.Plus.Q.map
            (etaleSheafInDegreeZeroMap U α))) ≫
          etaleBaseChangeHom₂ j t jT tU hsq (etaleSheafInDegreeZero U G) ≫ h =
        etaleBaseChangeHom₂ j t jT tU hsq (etaleSheafInDegreeZero U F) ≫
          (etaleDirectImage jT AddCommGrpCat.{u}).rightDerivedFunctorPlus.map
            (DerivedCategory.Plus.Q.map ((etaleInverseImage tU).mapCochainComplexPlus.map
              (etaleSheafInDegreeZeroMap U α))) ≫ h := by
      intro Z h
      exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ h) hb').trans (Category.assoc _ _ _))
    have ht2 : ∀ {Z} (h : (etaleDirectImage jT AddCommGrpCat.{u}).rightDerivedFunctorPlus.obj
          (DerivedCategory.Plus.Q.obj (etaleSheafInDegreeZero TU ((etaleInverseImage tU).obj G))) ⟶ Z),
        (etaleDirectImage jT AddCommGrpCat.{u}).rightDerivedFunctorPlus.map
          (DerivedCategory.Plus.Q.map ((etaleInverseImage tU).mapCochainComplexPlus.map
            (etaleSheafInDegreeZeroMap U α))) ≫ (etaleTraitIso₂ jT tU G).hom ≫ h =
        (etaleTraitIso₂ jT tU F).hom ≫
          (etaleDirectImage jT AddCommGrpCat.{u}).rightDerivedFunctorPlus.map
            (DerivedCategory.Plus.Q.map (etaleSheafInDegreeZeroMap TU
              ((etaleInverseImage tU).map α))) ≫ h := by
      intro Z h
      exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ h) ht).trans (Category.assoc _ _ _))
    have hcF2 : ∀ {Z} (h : etaleK16GlueCone jT ((etaleInverseImage tU).obj F) ⟶ Z),
        (etaleInverseImage t).rightDerivedFunctorPlus.map (etaleK16GlueConeG j F) ≫
          (etaleK16BCHom j t jT tU hsq F).hom₃ ≫ h =
        etaleBaseChangeHom₂ j t jT tU hsq (etaleSheafInDegreeZero U F) ≫
          (etaleTraitIso₂ jT tU F).hom ≫ etaleK16GlueConeG jT ((etaleInverseImage tU).obj F) ≫ h := by
      intro Z h
      exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ h) hcF).trans
        ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (Category.assoc _ _ _))))
    exact E1.trans ((whisker_eq _ hcG).trans ((hb2 _).trans ((whisker_eq _ (ht2 _)).trans
      ((whisker_eq _ (whisker_eq _ hsT'.symm)).trans (hcF2 _).symm))))
  · intro φ
    exact DerivedCategory.Plus.TStructure.t.zero_of_isLE_of_isGE φ (-1) 1 (by norm_num)
      (etalePulledDirectImage_shift_isLE j t F)
      (plus_isGE_one_of_homology_isZero _ (etaleLocalizationCofiber_homology jT
        ((etaleInverseImage tU).obj G) _ _
        (etaleK16GlueCone_distinguished jT ((etaleInverseImage tU).obj G))).1)

/-- The restriction map `RΓ(Y, B_F) ⟶ RΓ(T, B_{T, t_U^* F})` for the chosen cofibers. -/
abbrev etaleK16LS₃ (F : EtaleAb U) :=
  etaleLocalSquareHom₃ j t jT tU hsq F (etaleK16GlueConeG j F)
    (etaleK16GlueConeH j F) (etaleK16GlueCone_distinguished j F)
    (etaleK16GlueConeG jT ((etaleInverseImage tU).obj F))
    (etaleK16GlueConeH jT ((etaleInverseImage tU).obj F))
    (etaleK16GlueCone_distinguished jT ((etaleInverseImage tU).obj F))

omit [IsOpenImmersion j] [IsOpenImmersion jT] in
/-- **The restriction maps to the trait are natural** for the chosen cofibers. -/
theorem etaleLocalSquareHom₃_naturality {F G : EtaleAb U} (α : F ⟶ G) :
    (etaleGamma Y).rightDerivedFunctorPlus.map (etaleK16GlueConeMap j α) ≫
        etaleK16LS₃ j t jT tU hsq G =
      etaleK16LS₃ j t jT tU hsq F ≫ (etaleGamma T).rightDerivedFunctorPlus.map
        (etaleK16GlueConeMap jT ((etaleInverseImage tU).map α)) := by
  dsimp only [etaleK16LS₃, etaleLocalSquareHom₃]
  rw [reassoc_of% (etaleDerivedPullbackSections_naturality t (etaleK16GlueConeMap j α)),
    Category.assoc, ← Functor.map_comp, ← Functor.map_comp]
  congr 2
  exact etaleLocalBaseChangeTriangleHom_hom₃_naturality j t jT tU hsq α

/-- The trait term `F ↦ H^q(RΓ(T, B_{T, t_U^* F}))` as a functor. -/
abbrev etaleK16TraitTerm (q : ℤ) : EtaleAb U ⥤ AddCommGrpCat.{u} :=
  etaleInverseImage tU ⋙ k16ConeFunctor jT ⋙ (etaleGamma T).rightDerivedFunctorPlus ⋙
    DerivedCategory.Plus.ι ⋙ DerivedCategory.homologyFunctor AddCommGrpCat.{u} q

/-- The restriction maps on `H^q`, as a natural transformation `k16TermC j q ⟶ trait term`. -/
def etaleK16SplitNat (q : ℤ) : k16TermC j q ⟶ etaleK16TraitTerm jT tU (T := T) q where
  app F := (DerivedCategory.homologyFunctor AddCommGrpCat.{u} q).map
    (DerivedCategory.Plus.ι.map (etaleK16LS₃ j t jT tU hsq F))
  naturality {F G} α := by
    dsimp only [k16TermC, etaleK16TraitTerm, Functor.comp_map, Functor.comp_obj, k16ConeFunctor]
    rw [← Functor.map_comp, ← Functor.map_comp, ← Functor.map_comp, ← Functor.map_comp,
      etaleLocalSquareHom₃_naturality]

end Nat

end ZInQ.Manuscript.RC.KatoSupport
