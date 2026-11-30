module

public import ZInQKernel.Contrib.OneProof.KatoEtaleDerivedSupport
public import ZInQKernel.Contrib.OneProof.KatoEtaleInverseImage

/-! Derived global sections of a sheaf complex supported on the odd closed
complement are derived sections on that complement. -/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace ZInQ.Manuscript.RC.KatoSupport

universe u

section Exact

variable {A B : Type*} [Category A] [Category B] [Abelian A] [Abelian B]
  [HasDerivedCategory A] [HasDerivedCategory B] [EnoughInjectives A]
  (F : A ⥤ B) [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]

/-- For an exact functor the canonical right-derived unit is an isomorphism on
every bounded-below complex, by comparison with an injective resolution. -/
theorem rightDerivedFunctorPlusUnit_isIso_of_exact (K : CochainComplex.Plus A) :
    IsIso (F.rightDerivedFunctorPlusUnit.app K) := by
  obtain ⟨n, hn⟩ := K.2
  obtain ⟨I, _, a, ha⟩ := CochainComplex.Plus.exists_quasiIso_injective K n
  let L := (InjectiveObject.ι A).mapCochainComplexPlus.obj I
  have : IsIso (F.rightDerivedFunctorPlusUnit.app L) := by dsimp [L]; infer_instance
  have : QuasiIso a.hom := ha
  have : IsIso (DerivedCategory.Plus.Q.map a) :=
    Localization.inverts _ (CochainComplex.Plus.quasiIso A) a ha
  have : IsIso (DerivedCategory.Plus.Q.map (F.mapCochainComplexPlus.map a)) := by
    apply Localization.inverts _ (CochainComplex.Plus.quasiIso B)
    rw [CochainComplex.Plus.quasiIso_iff]
    change QuasiIso ((F.mapHomologicalComplex _).map a.hom)
    infer_instance
  have hnat := F.rightDerivedFunctorPlusUnit.naturality a
  have : IsIso (F.rightDerivedFunctorPlusUnit.app K ≫
      (DerivedCategory.Plus.Q ⋙ F.rightDerivedFunctorPlus).map a) := by
    rw [← hnat]
    change IsIso (DerivedCategory.Plus.Q.map (F.mapCochainComplexPlus.map a) ≫ _)
    infer_instance
  have : IsIso ((DerivedCategory.Plus.Q ⋙ F.rightDerivedFunctorPlus).map a) := by
    change IsIso (F.rightDerivedFunctorPlus.map (DerivedCategory.Plus.Q.map a))
    infer_instance
  exact IsIso.of_isIso_comp_right _ ((DerivedCategory.Plus.Q ⋙ F.rightDerivedFunctorPlus).map a)

/-- For an exact functor, the right-derived functor on bounded-below objects
agrees with the induced functor on the unbounded derived category. -/
def iotaRightDerivedIsoOfExact (X : DerivedCategory.Plus A) :
    DerivedCategory.Plus.ι.obj (F.rightDerivedFunctorPlus.obj X) ≅
      F.mapDerivedCategory.obj (DerivedCategory.Plus.ι.obj X) := by
  have : (DerivedCategory.Plus.Q (C := A)).EssSurj :=
    Localization.essSurj _ (CochainComplex.Plus.quasiIso A)
  let K := DerivedCategory.Plus.Q.objPreimage X
  let e : DerivedCategory.Plus.Q.obj K ≅ X := DerivedCategory.Plus.Q.objObjPreimageIso X
  have := rightDerivedFunctorPlusUnit_isIso_of_exact F K
  exact DerivedCategory.Plus.ι.mapIso (F.rightDerivedFunctorPlus.mapIso e.symm ≪≫
      (asIso (F.rightDerivedFunctorPlusUnit.app K)).symm) ≪≫
    (DerivedCategory.Plus.QCompιIso B).app (F.mapCochainComplexPlus.obj K) ≪≫
    (F.mapDerivedCategoryFactors.app ((CochainComplex.Plus.ι A).obj K)).symm ≪≫
    F.mapDerivedCategory.mapIso (((DerivedCategory.Plus.QCompιIso A).app K).symm ≪≫
      DerivedCategory.Plus.ι.mapIso e)

end Exact

local instance etaleClosedSectionsDerivedCategory (X : Scheme.{u}) :
    HasDerivedCategory.{u + 1} (EtaleAb X) :=
  HasDerivedCategory.standard _

local instance etaleClosedSectionsDerivedAb : HasDerivedCategory.{u + 1} AddCommGrpCat.{u} :=
  HasDerivedCategory.standard _

/-- If the derived unit of `i^* ⊣ i_*` is an isomorphism at `B` and `i_*` is
exact, then `B` is the derived direct image of its derived inverse image. -/
def etaleDerivedDirectImageInverseImageIso {Z Y : Scheme.{u}} (i : Z ⟶ Y)
    [(etaleDirectImage i AddCommGrpCat.{u}).PreservesEpimorphisms]
    (B : DerivedCategory.Plus (EtaleAb Y))
    (hB : IsIso ((NatTrans.mapDerivedCategory (etaleInverseImageAdjunction i).unit).app
      (DerivedCategory.Plus.ι.obj B))) :
    (etaleDerivedDirectImage i).obj ((etaleInverseImage i).rightDerivedFunctorPlus.obj B) ≅ B := by
  let Ii := etaleInverseImage i
  let Di := etaleDirectImage i AddCommGrpCat.{u}
  let B' := Ii.rightDerivedFunctorPlus.obj B
  refine DerivedCategory.Plus.ι.preimageIso ?_
  exact iotaRightDerivedIsoOfExact Di B' ≪≫
    Di.mapDerivedCategory.mapIso (iotaRightDerivedIsoOfExact Ii B) ≪≫
    (Functor.mapDerivedCategoryCompIso Ii Di).app _ ≪≫
    (asIso ((NatTrans.mapDerivedCategory (etaleInverseImageAdjunction i).unit).app
      (DerivedCategory.Plus.ι.obj B))).symm ≪≫
    (Functor.mapDerivedCategoryIdIso _).app _

/-- Derived global sections of such a `B` are derived sections on the closed
side, by Leray for the closed map. -/
def etaleGammaOfClosedSupport {Z Y : Scheme.{u}} (i : Z ⟶ Y)
    [(etaleDirectImage i AddCommGrpCat.{u}).PreservesEpimorphisms]
    (B : DerivedCategory.Plus (EtaleAb Y))
    (hB : IsIso ((NatTrans.mapDerivedCategory (etaleInverseImageAdjunction i).unit).app
      (DerivedCategory.Plus.ι.obj B))) :
    (etaleDerivedGamma Y).obj B ≅
      (etaleDerivedGamma Z).obj ((etaleInverseImage i).rightDerivedFunctorPlus.obj B) :=
  (etaleDerivedGamma Y).mapIso (etaleDerivedDirectImageInverseImageIso i B hB).symm ≪≫
    (etaleDerivedDirectImageGammaIsoGeneral i).app _

open NumberField CategoryTheory.Pretriangulated in
/-- K16 third term: derived global sections on `Spec 𝓞_K[1/2]` of the actual
cofiber of `j_* F[0] ⟶ Rj_* F` are derived sections on the odd closed
complement of its derived inverse image. Only Stacks Tag 04CA is cited. -/
def katoLocalizationCofiberSectionsIso (K : Type u) [Field K] [NumberField K]
    (M : ℕ) [NeZero M] [(katoOddDirectImage K M).Full] [(katoOddDirectImage K M).Faithful]
    (F : EtaleAb (Spec (CommRingCat.of (Localization.Away ((2 : 𝓞 K) * (M : 𝓞 K))))))
    {B : DerivedCategory.Plus
      (EtaleAb (Spec (CommRingCat.of (Localization.Away (2 : 𝓞 K)))))}
    (g : _ ⟶ B) (h : B ⟶ _)
    (hT : Triangle.mk (katoFullLocalizationArrow K M F) g h ∈ distTriang _) :
    (etaleDerivedGamma _).obj B ≅ (etaleDerivedGamma _).obj
      ((etaleInverseImage (oddClosedImmersion K M)).rightDerivedFunctorPlus.obj B) :=
  haveI := katoOddDirectImage_preservesEpimorphisms K M
  etaleGammaOfClosedSupport (oddClosedImmersion K M) B
    (katoLocalizationCofiber_supportRecovery K M F g h hT)

end ZInQ.Manuscript.RC.KatoSupport
