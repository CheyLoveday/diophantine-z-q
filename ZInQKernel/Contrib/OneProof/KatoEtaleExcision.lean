module

public import ZInQKernel.Contrib.OneProof.KatoEtaleRestrictionIso
public import ZInQKernel.Contrib.OneProof.KatoEtaleOddPlacesDerived

/-! Excision over a finite family of closed points: restriction of derived
sections from `Y` to a family of schemes `T v ⟶ Y`, each with a section over the
closed subscheme `Z v`, is an isomorphism on complexes that split as a sum of
direct images from the `Z w`. -/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Functor CategoryTheory.Limits ZeroObject

namespace ZInQ.Manuscript.RC.KatoSupport

universe u

attribute [local instance] etaleInverseImageDerivedCategory etaleInverseImageDerivedAb

section Zero

/-- An étale sheaf all of whose stalks vanish is zero. -/
theorem etale_isZero_of_stalks {T : Scheme.{u}} (G : EtaleAb T)
    (h : ∀ y : T, IsZero ((etaleStalk T y).obj G)) : IsZero G := by
  have : IsIso (0 : G ⟶ 0) := by
    rw [((Scheme.isConservativeFamilyOfPoints_pointSmallEtale' T).jointlyReflectIsomorphisms
      AddCommGrpCat.{u}).isIso_iff]
    rintro ⟨Φ, ⟨y⟩⟩
    change IsIso ((etaleStalk T y).map (0 : G ⟶ 0))
    exact (h y).isIso ((etaleStalk T y).map_isZero (isZero_zero _)) _
  exact (isZero_zero _).of_iso (asIso (0 : G ⟶ 0))

/-- A complex all of whose cohomology stalks vanish is zero. -/
theorem etaleDerived_isZero_of_stalks {T : Scheme.{u}} (X : DerivedCategory.Plus (EtaleAb T))
    (h : ∀ (q : ℤ) (y : T), IsZero ((etaleStalk T y).obj
      ((DerivedCategory.homologyFunctor (EtaleAb T) q).obj (DerivedCategory.Plus.ι.obj X)))) :
    IsZero X := by
  have h0 : IsIso (DerivedCategory.Plus.ι.map (0 : X ⟶ 0)) := by
    rw [DerivedCategory.isIso_iff]
    intro q
    exact (etale_isZero_of_stalks _ (h q)).isIso
      (Functor.map_isZero _ (Functor.map_isZero _ (isZero_zero _))) _
  have : IsIso (0 : X ⟶ 0) := isIso_of_fully_faithful DerivedCategory.Plus.ι _
  exact (isZero_zero _).of_iso (asIso (0 : X ⟶ 0))

/-- Cohomology stalks of `t^* Ri_* G` vanish at points of `T` mapping outside the
closed image of `i`. -/
theorem etalePulledDirectImage_stalk_zero {Z T Y : Scheme.{u}} (i : Z ⟶ Y)
    (hc : IsClosed (Set.range i)) [PreservesFiniteLimits (etaleDirectImage i AddCommGrpCat.{u})]
    [PreservesFiniteColimits (etaleDirectImage i AddCommGrpCat.{u})] (t : T ⟶ Y)
    (G : DerivedCategory.Plus (EtaleAb Z)) (q : ℤ) (y : T) (hy : t y ∉ Set.range i) :
    IsZero ((etaleStalk T y).obj ((DerivedCategory.homologyFunctor (EtaleAb T) q).obj
      (DerivedCategory.Plus.ι.obj ((etaleInverseImage t).rightDerivedFunctorPlus.obj
        ((etaleDirectImage i AddCommGrpCat.{u}).rightDerivedFunctorPlus.obj G))))) := by
  let H := (DerivedCategory.homologyFunctor (EtaleAb Z) q).obj (DerivedCategory.Plus.ι.obj G)
  have hz : IsZero ((Scheme.pointSmallEtale (etaleResiduePoint T y ≫ t)).sheafFiber.obj
      ((etaleDirectImage i AddCommGrpCat.{u}).obj H)) :=
    pointSmallEtale_directImage_isZero_of_not_mem i hc _
      (fun s => by simpa [etaleResiduePoint_apply] using hy) H
  refine hz.of_iso ?_
  exact (etaleStalk T y).mapIso ((DerivedCategory.homologyFunctor (EtaleAb T) q).mapIso
      (iotaRightDerivedIsoOfExact (etaleInverseImage t) _) ≪≫
      (mapDerivedCategoryHomologyIso (etaleInverseImage t) q).app _ ≪≫
      (etaleInverseImage t).mapIso ((DerivedCategory.homologyFunctor (EtaleAb Y) q).mapIso
        (iotaRightDerivedIsoOfExact (etaleDirectImage i AddCommGrpCat.{u}) G) ≪≫
        (mapDerivedCategoryHomologyIso (etaleDirectImage i AddCommGrpCat.{u}) q).app _)) ≪≫
    (etaleInverseImageStalkIso t (etaleResiduePoint T y)).app _

end Zero

section Biproduct

variable {C : Type*} [Category C] [Preadditive C] {ι : Type*} [Fintype ι] [DecidableEq ι]
  [HasFiniteBiproducts C]

/-- A morphism of finite biproducts with zero off-diagonal entries and iso
diagonal entries is an isomorphism. -/
theorem isIso_biproduct_of_diagonal {X Y : ι → C} (f : ⨁ X ⟶ ⨁ Y)
    (hoff : ∀ v w, w ≠ v → biproduct.ι X w ≫ f ≫ biproduct.π Y v = 0)
    (hdiag : ∀ v, IsIso (biproduct.ι X v ≫ f ≫ biproduct.π Y v)) : IsIso f := by
  have e : f = biproduct.map (fun v => biproduct.ι X v ≫ f ≫ biproduct.π Y v) := by
    apply biproduct.hom_ext'
    intro w
    apply biproduct.hom_ext
    intro v
    rw [biproduct.ι_map, Category.assoc, Category.assoc, Category.assoc]
    by_cases h : w = v
    · subst h
      simp
    · rw [hoff v w h, biproduct.ι_π_ne _ h]
      simp
  rw [e]
  exact (biproduct.mapIso (fun v => asIso (biproduct.ι X v ≫ f ≫ biproduct.π Y v))).isIso_hom

/-- The inclusion of the only possibly nonzero summand of a finite biproduct is an
isomorphism. -/
theorem isIso_biproduct_ι_of_isZero {X : ι → C} (v : ι) (hz : ∀ w, w ≠ v → IsZero (X w)) :
    IsIso (biproduct.ι X v) := by
  refine ⟨⟨biproduct.π X v, by simp, ?_⟩⟩
  apply biproduct.hom_ext'
  intro w
  by_cases h : w = v
  · subst h
    simp
  · exact (hz w h).eq_of_src _ _

end Biproduct

section Sum

variable {ι : Type u} [Fintype ι] [DecidableEq ι] {Y : Scheme.{u}} {Z : ι → Scheme.{u}}
  (i : ∀ w, Z w ⟶ Y) (hc : ∀ w, IsClosed (Set.range (i w)))
  [∀ w, PreservesFiniteLimits (etaleDirectImage (i w) AddCommGrpCat.{u})]
  [∀ w, PreservesFiniteColimits (etaleDirectImage (i w) AddCommGrpCat.{u})]
  {T : ι → Scheme.{u}} (t : ∀ v, T v ⟶ Y) (i'' : ∀ v, Z v ⟶ T v)
  (hsq : ∀ v, i'' v ≫ t v = 𝟙 (Z v) ≫ i v)
  (hdisjT : ∀ v w, w ≠ v → ∀ y : T v, t v y ∉ Set.range (i w))
  (G : ∀ w, DerivedCategory.Plus (EtaleAb (Z w)))

/-- The summands `Ri_{w*} G_w`. -/
abbrev etaleExcisionSummand (w : ι) : DerivedCategory.Plus (EtaleAb Y) :=
  (etaleDirectImage (i w) AddCommGrpCat.{u}).rightDerivedFunctorPlus.obj (G w)

omit [Fintype ι] [DecidableEq ι] in
include hc hdisjT in
/-- Off the diagonal, `RΓ(T_v, t_v^* Ri_{w*} G_w)` vanishes. -/
theorem etaleExcision_offDiagonal_isZero (v w : ι) (hwv : w ≠ v) :
    IsZero ((etaleGamma (T v)).rightDerivedFunctorPlus.obj
      ((etaleInverseImage (t v)).rightDerivedFunctorPlus.obj (etaleExcisionSummand i G w))) :=
  Functor.map_isZero _ (etaleDerived_isZero_of_stalks _ (fun q y =>
    etalePulledDirectImage_stalk_zero (i w) (hc w) (t v) (G w) q y (hdisjT v w hwv y)))

include hc hdisjT in
/-- Excision on a finite sum of direct images from the closed points. -/
theorem etaleExcision_sum_isIso
    [∀ v, IsIso ((etaleDerivedBaseChange (i v) (t v) (i'' v) (𝟙 (Z v)) (hsq v)).app (G v))] :
    IsIso (biproduct.lift (fun v => (etaleDerivedPullbackSections (t v)).app
      (⨁ fun w => etaleExcisionSummand i G w))) := by
  let W := fun w => etaleExcisionSummand i G w
  have : PreservesBiproduct W (etaleGamma Y).rightDerivedFunctorPlus :=
    preservesBiproduct_of_additive _ _
  let e := (etaleGamma Y).rightDerivedFunctorPlus.mapBiproduct W
  suffices h : IsIso (e.inv ≫ biproduct.lift (fun v => (etaleDerivedPullbackSections (t v)).app
      (⨁ W))) from IsIso.of_isIso_comp_left e.inv _
  have hent : ∀ v w, biproduct.ι _ w ≫ (e.inv ≫ biproduct.lift (fun v =>
      (etaleDerivedPullbackSections (t v)).app (⨁ W))) ≫ biproduct.π _ v =
      (etaleDerivedPullbackSections (t v)).app (W w) ≫
        (etaleGamma (T v)).rightDerivedFunctorPlus.map
          ((etaleInverseImage (t v)).rightDerivedFunctorPlus.map (biproduct.ι W w)) := by
    intro v w
    simp only [e, Functor.mapBiproduct_inv, Category.assoc, biproduct.lift_π, biproduct.ι_desc_assoc]
    exact etaleDerivedPullbackSections_naturality (t v) (biproduct.ι W w)
  apply isIso_biproduct_of_diagonal
  · intro v w hwv
    rw [hent, (etaleExcision_offDiagonal_isZero i hc t hdisjT G v w hwv).eq_zero_of_tgt
      ((etaleDerivedPullbackSections (t v)).app (W w)), zero_comp]
  · intro v
    rw [hent]
    have : IsIso ((etaleDerivedPullbackSections (t v)).app (W v)) :=
      etaleDerivedPullbackSections_directImage_isIso (i v) (t v) (i'' v) (hsq v) (G v)
    let F := (etaleInverseImage (t v)).rightDerivedFunctorPlus ⋙
      (etaleGamma (T v)).rightDerivedFunctorPlus
    have : PreservesBiproduct W F := preservesBiproduct_of_additive _ _
    have hι : F.map (biproduct.ι W v) =
        biproduct.ι (fun w => F.obj (W w)) v ≫ (F.mapBiproduct W).inv := by
      rw [Functor.mapBiproduct_inv, biproduct.ι_desc]
    have : IsIso (biproduct.ι (fun w => F.obj (W w)) v) :=
      isIso_biproduct_ι_of_isZero v (fun w hw => etaleExcision_offDiagonal_isZero i hc t hdisjT G v w hw)
    have : IsIso (F.map (biproduct.ι W v)) := by
      rw [hι]
      infer_instance
    have : IsIso ((etaleGamma (T v)).rightDerivedFunctorPlus.map
        ((etaleInverseImage (t v)).rightDerivedFunctorPlus.map (biproduct.ι W v))) := this
    infer_instance

include hc hdisjT in
/-- Excision for any complex isomorphic to a finite sum of direct images from the
closed points. -/
theorem etaleExcision_isIso
    [∀ v, IsIso ((etaleDerivedBaseChange (i v) (t v) (i'' v) (𝟙 (Z v)) (hsq v)).app (G v))]
    {B : DerivedCategory.Plus (EtaleAb Y)} (σ : B ≅ ⨁ fun w => etaleExcisionSummand i G w) :
    IsIso (biproduct.lift (fun v => (etaleDerivedPullbackSections (t v)).app B)) := by
  have hnat : biproduct.lift (fun v => (etaleDerivedPullbackSections (t v)).app B) ≫
      biproduct.map (fun v => (etaleGamma (T v)).rightDerivedFunctorPlus.map
        ((etaleInverseImage (t v)).rightDerivedFunctorPlus.map σ.hom)) =
      (etaleGamma Y).rightDerivedFunctorPlus.map σ.hom ≫
        biproduct.lift (fun v => (etaleDerivedPullbackSections (t v)).app
          (⨁ fun w => etaleExcisionSummand i G w)) := by
    apply biproduct.hom_ext
    intro v
    simp only [Category.assoc, biproduct.map_π, biproduct.lift_π_assoc]
    erw [biproduct.lift_π]
    exact (etaleDerivedPullbackSections_naturality (t v) σ.hom).symm
  have hmap : IsIso (biproduct.map (fun v => (etaleGamma (T v)).rightDerivedFunctorPlus.map
      ((etaleInverseImage (t v)).rightDerivedFunctorPlus.map σ.hom))) :=
    (biproduct.mapIso (fun v => (etaleGamma (T v)).rightDerivedFunctorPlus.mapIso
      ((etaleInverseImage (t v)).rightDerivedFunctorPlus.mapIso σ))).isIso_hom
  have hsum := etaleExcision_sum_isIso i hc t i'' hsq hdisjT G
  have h2 : IsIso (biproduct.lift (fun v => (etaleDerivedPullbackSections (t v)).app B) ≫
      biproduct.map (fun v => (etaleGamma (T v)).rightDerivedFunctorPlus.map
        ((etaleInverseImage (t v)).rightDerivedFunctorPlus.map σ.hom))) := by
    rw [hnat]
    infer_instance
  exact @IsIso.of_isIso_comp_right _ _ _ _ _ _ _ hmap h2

end Sum

end ZInQ.Manuscript.RC.KatoSupport
