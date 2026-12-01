module

public import ZInQKernel.Contrib.OneProof.KatoEtaleExactness
public import Mathlib.Algebra.Homology.DerivedCategory.ExactFunctor

/-! Derived closed-support recovery. For a bounded or unbounded complex whose
cohomology sheaves restrict to zero on the full-support open, the derived unit
of the inverse-image adjunction along the odd closed immersion is an
isomorphism. The only cited input is again Stacks Tag 04CA. -/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace ZInQ.Manuscript.RC.KatoSupport

universe u

local instance etaleDerivedSupportDerivedCategory (X : Scheme.{u}) :
    HasDerivedCategory.{u + 1} (EtaleAb X) :=
  HasDerivedCategory.standard _

instance etaleDirectImage_isRightAdjoint' {X Y : Scheme.{u}} (f : X ⟶ Y) :
    (etaleDirectImage f AddCommGrpCat.{u}).IsRightAdjoint :=
  etaleDirectImage_isRightAdjoint f

/-- A left exact functor preserving epimorphisms preserves finite colimits. -/
instance etaleDirectImage_preservesFiniteColimits_of_epi {Z Y : Scheme.{u}} (i : Z ⟶ Y)
    [(etaleDirectImage i AddCommGrpCat.{u}).PreservesEpimorphisms] :
    PreservesFiniteColimits (etaleDirectImage i AddCommGrpCat.{u}) := by
  let D := etaleDirectImage i AddCommGrpCat.{u}
  rw [Functor.preservesFiniteColimits_iff_forall_exact_map_and_epi]
  intro S hS
  have hl := (Functor.preservesFiniteLimits_iff_forall_exact_map_and_mono D).mp inferInstance S hS
  have := hS.epi_g
  exact ⟨hl.1, inferInstance⟩

/-- Derived support recovery: if every cohomology sheaf of `B` restricts to zero
on `U`, the derived unit `B ⟶ i_* i^* B` (both functors exact) is an isomorphism. -/
theorem etaleDerivedUnit_isIso_of_restriction_zero {U Z Y : Scheme.{u}} (j : U ⟶ Y)
    [IsOpenImmersion j] (i : Z ⟶ Y) (hcover : Set.range j ∪ Set.range i = Set.univ)
    (hi : ∀ H : EtaleAb Z, IsZero ((etaleOrdinaryRestriction j AddCommGrpCat.{u}).obj
      ((etaleDirectImage i AddCommGrpCat.{u}).obj H)))
    [(etaleDirectImage i AddCommGrpCat.{u}).Full] [(etaleDirectImage i AddCommGrpCat.{u}).Faithful]
    [(etaleDirectImage i AddCommGrpCat.{u}).PreservesEpimorphisms]
    (B : DerivedCategory (EtaleAb Y))
    (hB : ∀ q : ℤ, IsZero ((etaleOrdinaryRestriction j AddCommGrpCat.{u}).obj
      ((DerivedCategory.homologyFunctor (EtaleAb Y) q).obj B))) :
    IsIso ((NatTrans.mapDerivedCategory (etaleInverseImageAdjunction i).unit).app B) := by
  let η := (etaleInverseImageAdjunction i).unit
  let K := DerivedCategory.Q.objPreimage B
  let e : DerivedCategory.Q.obj K ≅ B := DerivedCategory.Q.objObjPreimageIso B
  suffices h : IsIso ((NatTrans.mapDerivedCategory η).app (DerivedCategory.Q.obj K)) by
    have hn := (NatTrans.mapDerivedCategory η).naturality e.hom
    have : IsIso ((NatTrans.mapDerivedCategory η).app (DerivedCategory.Q.obj K) ≫
        ((etaleInverseImage i ⋙ etaleDirectImage i AddCommGrpCat.{u}).mapDerivedCategory).map
          e.hom) := inferInstance
    rw [← hn] at this
    exact IsIso.of_isIso_comp_left
      ((𝟭 (Sheaf Y.smallEtaleTopology AddCommGrpCat.{u})).mapDerivedCategory.map e.hom) _
  rw [NatTrans.mapDerivedCategory_app_Q_obj]
  suffices hq : QuasiIso ((η.mapHomologicalComplex (ComplexShape.up ℤ)).app K) by
    have := (DerivedCategory.isIso_Q_map_iff_quasiIso _ _).mpr hq
    infer_instance
  rw [quasiIso_iff]
  intro q
  rw [quasiIsoAt_iff_isIso_homologyMap]
  have hK : IsZero ((etaleOrdinaryRestriction j AddCommGrpCat.{u}).obj (K.homology q)) := by
    refine (hB q).of_iso ((etaleOrdinaryRestriction j AddCommGrpCat.{u}).mapIso ?_)
    exact ((DerivedCategory.homologyFunctorFactors _ q).app K).symm ≪≫
      (DerivedCategory.homologyFunctor _ q).mapIso e
  have hu : IsIso (η.app (K.homology q)) :=
    etale_unit_isIso_of_restriction_zero j i hcover hi _ hK
  have hu' : IsIso (η.app (K.sc q).homology) := hu
  change IsIso (ShortComplex.homologyMap ((K.sc q).mapNatTrans η))
  rw [ShortComplex.homologyMap_mapNatTrans]
  infer_instance

open NumberField in
/-- K16 derived support recovery on the actual odd complement (Stacks Tag 04CA):
a complex on `Spec 𝓞_K[1/2]` whose cohomology sheaves vanish on
`Spec 𝓞_K[1/(2M)]` is the derived direct image of its derived inverse image. -/
theorem katoOddDerivedUnit_isIso (K : Type u) [Field K] [NumberField K] (M : ℕ) [NeZero M]
    [(katoOddDirectImage K M).Full] [(katoOddDirectImage K M).Faithful]
    (B : DerivedCategory (EtaleAb (Spec (CommRingCat.of (Localization.Away (2 : 𝓞 K))))))
    (hB : ∀ q : ℤ, IsZero ((etaleOrdinaryRestriction (katoFullOpen K M) AddCommGrpCat.{u}).obj
      ((DerivedCategory.homologyFunctor _ q).obj B))) :
    haveI := katoOddDirectImage_preservesEpimorphisms K M
    IsIso ((NatTrans.mapDerivedCategory
      (etaleInverseImageAdjunction (oddClosedImmersion K M)).unit).app B) := by
  have := katoOddDirectImage_preservesEpimorphisms K M
  exact etaleDerivedUnit_isIso_of_restriction_zero (katoFullOpen K M) (oddClosedImmersion K M)
    (katoFullOpen_union_oddClosed K M) (katoOddDirectImage_zero_on_fullOpen K M) B hB

open NumberField CategoryTheory.Pretriangulated in
/-- K16: the actual cofiber of `j_* F[0] ⟶ Rj_* F` on `Spec 𝓞_K[1/2]` is recovered
from the odd closed complement: its derived unit along the odd closed immersion is
an isomorphism. The only cited input is Stacks Tag 04CA. -/
theorem katoLocalizationCofiber_supportRecovery (K : Type u) [Field K] [NumberField K]
    (M : ℕ) [NeZero M] [(katoOddDirectImage K M).Full] [(katoOddDirectImage K M).Faithful]
    (F : EtaleAb (Spec (CommRingCat.of (Localization.Away ((2 : 𝓞 K) * (M : 𝓞 K))))))
    {B : DerivedCategory.Plus
      (EtaleAb (Spec (CommRingCat.of (Localization.Away (2 : 𝓞 K)))))}
    (g : _ ⟶ B) (h : B ⟶ _)
    (hT : Triangle.mk (katoFullLocalizationArrow K M F) g h ∈ distTriang _) :
    haveI := katoOddDirectImage_preservesEpimorphisms K M
    IsIso ((NatTrans.mapDerivedCategory
      (etaleInverseImageAdjunction (oddClosedImmersion K M)).unit).app
        (DerivedCategory.Plus.ι.obj B)) :=
  katoOddDerivedUnit_isIso K M _ (fun q => etaleOrdinaryRestriction_homology_isZero _
    (katoFullLocalizationCofiber_zero_on_open K M F g h hT) q)

end ZInQ.Manuscript.RC.KatoSupport
