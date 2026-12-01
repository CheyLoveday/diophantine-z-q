module

public import ZInQKernel.Contrib.OneProof.KatoEtaleClosedBaseChangeFormal
public import ZInQKernel.Contrib.OneProof.KatoEtaleClosedImmersionLift
public import ZInQKernel.Contrib.OneProof.KatoEtaleDerivedSupport

/-! Étale closed base change (Stacks 04FX on stalks)

For a cartesian square `i' ≫ t = tZ ≫ i` of schemes with `i : Z ⟶ Y` a closed
immersion (so `i' : Z' ⟶ T` is the base change of `i` along `t : T ⟶ Y`):

* `etaleBaseChangeMap_isIso_of_isClosedImmersion`: the sheaf-level base-change map
  `t^* i_* ⟶ i'_* tZ^*` is an isomorphism of functors on abelian étale sheaves;
* `etaleClosedImmersion_preservesEpimorphisms`: `i_*` is exact for every closed
  immersion `i`;
* `etaleDerivedBaseChange_isIso_of_isClosedImmersion`: the derived base change
  `t^* Ri_* ⟶ Ri'_* tZ^*` on bounded-below derived categories is an isomorphism;
* the instances at the odd places, `oddPlaceImmersion K M v`, for any cartesian square.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Functor CategoryTheory.Limits

namespace ZInQ.Manuscript.RC.KatoSupport

universe u

local instance etaleClosedBaseChangeDerivedCategory (X : Scheme.{u}) :
    HasDerivedCategory.{u + 1} (EtaleAb X) :=
  HasDerivedCategory.standard _

/-- Direct image along a closed immersion preserves epimorphisms (hence is exact). -/
instance etaleClosedImmersion_preservesEpimorphisms {Z Y : Scheme.{u}} (i : Z ⟶ Y)
    [IsClosedImmersion i] : (etaleDirectImage i AddCommGrpCat.{u}).PreservesEpimorphisms := by
  have hci : IsClosed (Set.range i) := i.isClosedEmbedding.isClosed_range
  let O : Y.Opens := ⟨(Set.range i)ᶜ, hci.isOpen_compl⟩
  have hO : Set.range O.ι = (Set.range i)ᶜ := Scheme.Opens.range_ι O
  refine etaleDirectImage_preservesEpimorphisms_of_closedSupport O.ι i ?_ ?_
  · rw [hO, Set.compl_union_self]
  · intro H
    apply etaleDirectImage_zero_on_disjoint
    rw [hO]
    exact disjoint_compl_left

variable {Z' Z T Y : Scheme.{u}} (i : Z ⟶ Y) (t : T ⟶ Y) (i' : Z' ⟶ T) (tZ : Z' ⟶ Z)
  (hsq : i' ≫ t = tZ ≫ i)

/-- **Closed base change.** For a cartesian square `i' ≫ t = tZ ≫ i` with `i` a
closed immersion, the base-change map `t^* i_* ⟶ i'_* tZ^*` is an isomorphism. -/
theorem etaleBaseChangeMap_isIso_of_isClosedImmersion [IsClosedImmersion i]
    (hpb : IsPullback i' tZ t i) : IsIso (etaleBaseChangeMap i t i' tZ hsq) := by
  have : IsClosedImmersion i' :=
    MorphismProperty.IsStableUnderBaseChange.of_isPullback (P := @IsClosedImmersion) hpb.flip
      inferInstance
  exact etaleBaseChangeMap_isIso_of_counit i t i' tZ hsq hpb
    (etaleClosedImmersion_counit_isIso i) (etaleClosedImmersion_counit_isIso i')

/-- Componentwise form of closed base change. -/
instance etaleBaseChangeMap_app_isIso_of_isClosedImmersion [IsClosedImmersion i]
    [Fact (IsPullback i' tZ t i)] (G : EtaleAb Z) :
    IsIso ((etaleBaseChangeMap i t i' tZ hsq).app G) := by
  have := etaleBaseChangeMap_isIso_of_isClosedImmersion i t i' tZ hsq (Fact.out)
  infer_instance

theorem natTrans_mapCochainComplexPlus_isIso {A B : Type*} [Category A] [Category B]
    [Preadditive A] [Preadditive B] {F G : A ⥤ B} [F.Additive] [G.Additive] (α : F ⟶ G)
    [IsIso α] : IsIso (NatTrans.mapCochainComplexPlus α) :=
  ⟨⟨NatTrans.mapCochainComplexPlus (inv α), by
    rw [← NatTrans.mapCochainComplexPlus_comp, IsIso.hom_inv_id,
      NatTrans.mapCochainComplexPlus_id], by
    rw [← NatTrans.mapCochainComplexPlus_comp, IsIso.inv_hom_id,
      NatTrans.mapCochainComplexPlus_id]⟩⟩

/-- **Derived closed base change.** For a cartesian square `i' ≫ t = tZ ≫ i` with `i`
a closed immersion, the derived base change `t^* Ri_* ⟶ Ri'_* tZ^*` on bounded-below
derived categories is an isomorphism: `i_*`, `i'_*`, `t^*`, `tZ^*` are exact and the
sheaf-level base change is an isomorphism. -/
theorem etaleDerivedBaseChange_isIso_of_isClosedImmersion [IsClosedImmersion i]
    (hpb : IsPullback i' tZ t i) : IsIso (etaleDerivedBaseChange i t i' tZ hsq) := by
  have : IsClosedImmersion i' :=
    MorphismProperty.IsStableUnderBaseChange.of_isPullback (P := @IsClosedImmersion) hpb.flip
      inferInstance
  have hBC := etaleBaseChangeMap_isIso_of_isClosedImmersion i t i' tZ hsq hpb
  have hQ : ∀ K : CochainComplex.Plus (EtaleAb Z),
      IsIso ((etaleDerivedBaseChange i t i' tZ hsq).app (DerivedCategory.Plus.Q.obj K)) := by
    intro K
    have h1 : IsIso ((etaleDirectImage i AddCommGrpCat.{u} ⋙
        etaleInverseImage t).rightDerivedFunctorPlusUnit.app K) :=
      rightDerivedFunctorPlusUnit_isIso_of_exact _ K
    have h2 : IsIso ((etaleDerivedBaseChangeUnit i t i' tZ hsq).app K) := by
      have := natTrans_mapCochainComplexPlus_isIso (etaleBaseChangeMap i t i' tZ hsq)
      have := rightDerivedFunctorPlusUnit_isIso_of_exact (etaleDirectImage i' AddCommGrpCat.{u})
        ((etaleInverseImage tZ).mapCochainComplexPlus.obj K)
      dsimp only [etaleDerivedBaseChangeUnit, NatTrans.comp_app, whiskerRight_app,
        whiskerLeft_app, Functor.associator_hom_app, Functor.associator_inv_app]
      infer_instance
    rw [← etaleDerivedBaseChange_fac i t i' tZ hsq K] at h2
    have h3 : IsIso ((derivedCompositionIso (etaleDirectImage i AddCommGrpCat.{u})
        (etaleInverseImage t) (etaleDirectImage_injective i)).hom.app
          (DerivedCategory.Plus.Q.obj K) ≫
        (etaleDerivedBaseChange i t i' tZ hsq).app (DerivedCategory.Plus.Q.obj K)) :=
      IsIso.of_isIso_comp_left ((etaleDirectImage i AddCommGrpCat.{u} ⋙
        etaleInverseImage t).rightDerivedFunctorPlusUnit.app K) _
    exact IsIso.of_isIso_comp_left ((derivedCompositionIso (etaleDirectImage i AddCommGrpCat.{u})
        (etaleInverseImage t) (etaleDirectImage_injective i)).hom.app
          (DerivedCategory.Plus.Q.obj K)) _
  have : (DerivedCategory.Plus.Q (C := EtaleAb Z)).EssSurj :=
    Localization.essSurj _ (CochainComplex.Plus.quasiIso _)
  have hall : ∀ X, IsIso ((etaleDerivedBaseChange i t i' tZ hsq).app X) := by
    intro X
    have := hQ (DerivedCategory.Plus.Q.objPreimage X)
    let e := DerivedCategory.Plus.Q.objObjPreimageIso X
    let α := etaleDerivedBaseChange i t i' tZ hsq
    have hn : α.app X = ((etaleDirectImage i AddCommGrpCat.{u}).rightDerivedFunctorPlus ⋙
        (etaleInverseImage t).rightDerivedFunctorPlus).map e.inv ≫
          α.app (DerivedCategory.Plus.Q.obj (DerivedCategory.Plus.Q.objPreimage X)) ≫
            ((etaleInverseImage tZ).rightDerivedFunctorPlus ⋙
              (etaleDirectImage i' AddCommGrpCat.{u}).rightDerivedFunctorPlus).map e.hom := by
      rw [α.naturality_assoc, ← CategoryTheory.Functor.map_comp, e.inv_hom_id,
        CategoryTheory.Functor.map_id, Category.comp_id]
    rw [hn]
    infer_instance
  exact NatIso.isIso_of_isIso_app _

section OddPlaces

open NumberField

variable (K : Type u) [Field K] [NumberField K] (M : ℕ) [NeZero M] (v : oddClosedSupport K M)
  {T Z' : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of (Localization.Away (2 : 𝓞 K))))
  (i' : Z' ⟶ T) (tZ : Z' ⟶ Spec (CommRingCat.of (𝓞 K ⧸ v.1.asIdeal)))
  (hsq : i' ≫ t = tZ ≫ oddPlaceImmersion K M v)

/-- Closed base change at an odd deleted place, for any cartesian square. -/
theorem katoOddPlace_baseChangeMap_isIso (hpb : IsPullback i' tZ t (oddPlaceImmersion K M v)) :
    IsIso (etaleBaseChangeMap (oddPlaceImmersion K M v) t i' tZ hsq) :=
  etaleBaseChangeMap_isIso_of_isClosedImmersion _ t i' tZ hsq hpb

/-- Derived closed base change at an odd deleted place, for any cartesian square. -/
theorem katoOddPlace_derivedBaseChange_isIso
    (hpb : IsPullback i' tZ t (oddPlaceImmersion K M v)) :
    IsIso (etaleDerivedBaseChange (oddPlaceImmersion K M v) t i' tZ hsq) :=
  etaleDerivedBaseChange_isIso_of_isClosedImmersion _ t i' tZ hsq hpb

end OddPlaces

end ZInQ.Manuscript.RC.KatoSupport
