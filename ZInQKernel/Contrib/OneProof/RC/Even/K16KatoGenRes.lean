import Mathlib.Combinatorics.Quiver.ReflQuiver
import ZInQKernel.Contrib.OneProof.K16IwasawaGlueSequence

/-! # Restriction to the generic point is injective on `H¹(Y, η_* 𝔄)`

For any morphism of schemes `f : X ⟶ Y` and an abelian étale sheaf `F` on `X`, the canonical
arrow `RΓ(Y, f_* F) ⟶ RΓ(Y, Rf_* F) ≅ RΓ(X, F)` (derived sections of the localization arrow,
then the Leray isomorphism) induces an injection on `H¹`: the cofiber of `f_* F[0] ⟶ Rf_* F`
has no cohomology sheaves in degrees `≤ 0`, so its derived sections have no `H⁰`.

* `katoGenGlobalArrow f F` : the canonical arrow (defined for every `f`, no open-immersion
  hypothesis).
* `katoGenGlobalArrow_H1_mono` (PROVED): `H¹` of it is a monomorphism.
* `katoGenGlobalArrow_H1_injective` (PROVED): the underlying map of groups is injective.
-/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated

noncomputable section

namespace ZInQ.Manuscript.RC.KatoSupport

universe u

attribute [local instance] etaleInverseImageDerivedCategory etaleInverseImageDerivedAb

variable {X Y : Scheme.{u}} (f : X ⟶ Y) (F : EtaleAb X)

/-- The canonical arrow `RΓ(Y, f_* F[0]) ⟶ RΓ(X, F[0])`: derived sections of the localization
arrow `f_* F[0] ⟶ Rf_* F`, followed by the Leray isomorphism `RΓ(Y, Rf_* -) ≅ RΓ(X, -)`. -/
def katoGenGlobalArrow :
    (etaleGamma Y).rightDerivedFunctorPlus.obj (DerivedCategory.Plus.Q.obj
        (etaleSheafInDegreeZero Y ((etaleDirectImage f AddCommGrpCat.{u}).obj F))) ⟶
      (etaleGamma X).rightDerivedFunctorPlus.obj
        (DerivedCategory.Plus.Q.obj (etaleSheafInDegreeZero X F)) :=
  (etaleGamma Y).rightDerivedFunctorPlus.map (etaleLocalizationArrow f F) ≫
    (etaleLeray f).hom.app (DerivedCategory.Plus.Q.obj (etaleSheafInDegreeZero X F))

/-- Derived sections of a localization triangle, with the middle object replaced through the
Leray isomorphism. -/
def katoGenGlobalTriangle {B : DerivedCategory.Plus (EtaleAb Y)}
    (g : (etaleDerivedDirectImage f).obj
      (DerivedCategory.Plus.Q.obj (etaleSheafInDegreeZero X F)) ⟶ B)
    (h : B ⟶ (DerivedCategory.Plus.Q.obj (etaleSheafInDegreeZero Y
      ((etaleDirectImage f AddCommGrpCat.{u}).obj F)))⟦(1 : ℤ)⟧) :
    Triangle (DerivedCategory.Plus AddCommGrpCat.{u}) :=
  let R := (etaleGamma Y).rightDerivedFunctorPlus
  let T := Triangle.mk (etaleLocalizationArrow f F) g h
  let e : R.obj ((etaleDerivedDirectImage f).obj
      (DerivedCategory.Plus.Q.obj (etaleSheafInDegreeZero X F))) ≅
      (etaleGamma X).rightDerivedFunctorPlus.obj
        (DerivedCategory.Plus.Q.obj (etaleSheafInDegreeZero X F)) :=
    (etaleLeray f).app (DerivedCategory.Plus.Q.obj (etaleSheafInDegreeZero X F))
  Triangle.mk (katoGenGlobalArrow f F) (e.inv ≫ R.map g) (R.mapTriangle.obj T).mor₃

theorem katoGenGlobalTriangle_distinguished {B : DerivedCategory.Plus (EtaleAb Y)}
    (g : (etaleDerivedDirectImage f).obj
      (DerivedCategory.Plus.Q.obj (etaleSheafInDegreeZero X F)) ⟶ B)
    (h : B ⟶ (DerivedCategory.Plus.Q.obj (etaleSheafInDegreeZero Y
      ((etaleDirectImage f AddCommGrpCat.{u}).obj F)))⟦(1 : ℤ)⟧)
    (hT : Triangle.mk (etaleLocalizationArrow f F) g h ∈ distTriang _) :
    katoGenGlobalTriangle f F g h ∈ distTriang _ := by
  let R := (etaleGamma Y).rightDerivedFunctorPlus
  let T := Triangle.mk (etaleLocalizationArrow f F) g h
  let V := R.mapTriangle.obj T
  let e : R.obj ((etaleDerivedDirectImage f).obj
      (DerivedCategory.Plus.Q.obj (etaleSheafInDegreeZero X F))) ≅
      (etaleGamma X).rightDerivedFunctorPlus.obj
        (DerivedCategory.Plus.Q.obj (etaleSheafInDegreeZero X F)) :=
    (etaleLeray f).app (DerivedCategory.Plus.Q.obj (etaleSheafInDegreeZero X F))
  refine isomorphic_distinguished V (R.map_distinguished T hT) _ ?_
  refine Triangle.isoMk _ _ (Iso.refl _) e.symm (Iso.refl _) ?_ ?_ ?_
  · change (R.map (etaleLocalizationArrow f F) ≫ e.hom) ≫ e.inv =
      𝟙 _ ≫ R.map (etaleLocalizationArrow f F)
    simp
  · change (e.inv ≫ R.map g) ≫ 𝟙 _ = e.inv ≫ R.map g
    simp
  · simp [katoGenGlobalTriangle, V, T, R]

/-- **`H¹(Y, f_* F) ⟶ H¹(X, F)` is a monomorphism**, for every morphism `f`. -/
theorem katoGenGlobalArrow_H1_mono :
    Mono ((DerivedCategory.homologyFunctor AddCommGrpCat.{u} 1).map
      ((DerivedCategory.Plus.ι (C := AddCommGrpCat.{u})).map (katoGenGlobalArrow f F))) := by
  obtain ⟨B, g, h, hT⟩ := etaleLocalizationArrow_triangle f F
  have hD := DerivedCategory.Plus.ι.map_distinguished _
    (katoGenGlobalTriangle_distinguished f F g h hT)
  exact (triangle_homology_les_one_two _ hD (etaleK16Glue_H0_cofiber_isZero f F g h hT)).1

/-- The underlying map of `H¹(Y, f_* F) ⟶ H¹(X, F)` is injective. -/
theorem katoGenGlobalArrow_H1_injective :
    Function.Injective ((DerivedCategory.homologyFunctor AddCommGrpCat.{u} 1).map
      ((DerivedCategory.Plus.ι (C := AddCommGrpCat.{u})).map (katoGenGlobalArrow f F))) := by
  have := katoGenGlobalArrow_H1_mono f F
  exact (AddCommGrpCat.mono_iff_injective _).mp this

end ZInQ.Manuscript.RC.KatoSupport
