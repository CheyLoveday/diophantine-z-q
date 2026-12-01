import ZInQKernel.Contrib.OneProof.KatoEtaleDerivedNeighborhoodCohomologyPresheaf
import ZInQKernel.Contrib.OneProof.KatoEtaleNbhdCofinal

/-! The stalk formula for the derived direct image, over pointed affine étale neighbourhoods.

The colimit in the derived stalk formula `etaleDerivedDirectImageStalkIso` (over the category of
all étale neighbourhoods of a geometric point, i.e. the elements of the fiber functor of
`pointSmallEtale`) is literally the colimit transferred by `nbhdStalkColimitIso` to the pointed
affine étale neighbourhoods `Nbhd A Ω`, at the geometric point `nbhdGeomPoint A Ω`. Composing the two
gives the stalk of `R^q j_* F` as a colimit over `Nbhd A Ω`. -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite StrictHenselization

namespace ZInQ.Manuscript.RC.KatoSupport

universe u

noncomputable local instance nbhdDerivedStalkDerivedCat (X : Scheme.{u}) :
    HasDerivedCategory.{u + 1} (Sheaf X.smallEtaleTopology AddCommGrpCat.{u}) :=
  HasDerivedCategory.standard _

variable {A : Type u} [CommRing A] (Ω : Type u) [Field Ω] [Algebra A Ω] [IsSepClosed Ω]
  {U : Scheme.{u}} (j : U ⟶ Spec (CommRingCat.of A))

/-- Stalk formula for `R^q j_* F` over pointed affine étale neighbourhoods: the stalk at
`nbhdGeomPoint A Ω` is the colimit over `Nbhd A Ω` of `H^q(Γ(V ×_X U, I^•))`. -/
noncomputable def nbhdDerivedDirectImageStalkIso
    (F : Sheaf U.smallEtaleTopology AddCommGrpCat.{u})
    (K : CochainComplex.Plus (InjectiveObject (Sheaf U.smallEtaleTopology AddCommGrpCat.{u})))
    (i : etaleSheafInDegreeZero U F ⟶ (InjectiveObject.ι _).mapCochainComplexPlus.obj K)
    (hi : CochainComplex.Plus.quasiIso _ i) (q : ℤ) :
    (Scheme.pointSmallEtale (nbhdGeomPoint A Ω)).sheafFiber.obj
        ((DerivedCategory.Plus.homologyFunctor _ q).obj
          ((etaleDerivedDirectImage j).obj
            (DerivedCategory.Plus.Q.obj (etaleSheafInDegreeZero U F)))) ≅
      colimit ((nbhdEtale A Ω).op ⋙
        etaleDirectImageSectionsHomology j ((InjectiveObject.ι _).mapCochainComplexPlus.obj K) q) :=
  etaleDerivedDirectImageStalkIso j F K i hi q (nbhdGeomPoint A Ω) ≪≫ nbhdStalkColimitIso A Ω _

/-- The colimit injection at a pointed neighbourhood `B`, composed with the inverse of
`nbhdDerivedDirectImageStalkIso`, is the injection of the derived stalk formula at the
étale neighbourhood `(Spec B, point of B)` attached to `B`. -/
@[reassoc]
theorem ι_nbhdDerivedDirectImageStalkIso_inv
    (F : Sheaf U.smallEtaleTopology AddCommGrpCat.{u})
    (K : CochainComplex.Plus (InjectiveObject (Sheaf U.smallEtaleTopology AddCommGrpCat.{u})))
    (i : etaleSheafInDegreeZero U F ⟶ (InjectiveObject.ι _).mapCochainComplexPlus.obj K)
    (hi : CochainComplex.Plus.quasiIso _ i) (q : ℤ) (B : (Nbhd A Ω)ᵒᵖ) :
    colimit.ι ((nbhdEtale A Ω).op ⋙
        etaleDirectImageSectionsHomology j ((InjectiveObject.ι _).mapCochainComplexPlus.obj K) q)
        (op B) ≫ (nbhdDerivedDirectImageStalkIso Ω j F K i hi q).inv =
      colimit.ι ((Functor.Elements.π (Scheme.pointSmallEtale (nbhdGeomPoint A Ω)).fiber).op ⋙
          etaleDirectImageSectionsHomology j ((InjectiveObject.ι _).mapCochainComplexPlus.obj K) q)
          (op ((nbhdToElements A Ω).obj B)) ≫
        (etaleDerivedDirectImageStalkIso j F K i hi q (nbhdGeomPoint A Ω)).inv := by
  simp only [nbhdDerivedDirectImageStalkIso, Iso.trans_inv, ι_nbhdStalkColimitIso_inv_assoc]
  rfl

/-- The same stalk formula with Mathlib's sheaf cohomology: the stalk of `R^q j_* F` at
`nbhdGeomPoint A Ω` is `colim_{B ∈ Nbhd A Ω} H^q(V_B ×_X U, F)`. -/
noncomputable def nbhdDerivedDirectImageStalkIsoCohomologyPresheaf
    (F : Sheaf U.smallEtaleTopology AddCommGrpCat.{u}) (q : ℕ) :
    (Scheme.pointSmallEtale (nbhdGeomPoint A Ω)).sheafFiber.obj
        ((DerivedCategory.Plus.homologyFunctor _ q).obj
          ((etaleDerivedDirectImage j).obj
            (DerivedCategory.Plus.Q.obj (etaleSheafInDegreeZero U F)))) ≅
      colimit ((nbhdEtale A Ω).op ⋙ (etaleBaseChange j).op ⋙ F.cohomologyPresheaf q) :=
  etaleDerivedDirectImageStalkIsoColimitCohomologyPresheaf' j F q (nbhdGeomPoint A Ω) ≪≫
    nbhdStalkColimitIso A Ω _

@[reassoc]
theorem ι_nbhdDerivedDirectImageStalkIsoCohomologyPresheaf_inv
    (F : Sheaf U.smallEtaleTopology AddCommGrpCat.{u}) (q : ℕ) (B : (Nbhd A Ω)ᵒᵖ) :
    colimit.ι ((nbhdEtale A Ω).op ⋙ (etaleBaseChange j).op ⋙ F.cohomologyPresheaf q) (op B) ≫
        (nbhdDerivedDirectImageStalkIsoCohomologyPresheaf Ω j F q).inv =
      colimit.ι ((Functor.Elements.π (Scheme.pointSmallEtale (nbhdGeomPoint A Ω)).fiber).op ⋙
          (etaleBaseChange j).op ⋙ F.cohomologyPresheaf q)
          (op ((nbhdToElements A Ω).obj B)) ≫
        (etaleDerivedDirectImageStalkIsoColimitCohomologyPresheaf' j F q (nbhdGeomPoint A Ω)).inv := by
  simp only [nbhdDerivedDirectImageStalkIsoCohomologyPresheaf, Iso.trans_inv,
    ι_nbhdStalkColimitIso_inv_assoc]
  rfl

end ZInQ.Manuscript.RC.KatoSupport
