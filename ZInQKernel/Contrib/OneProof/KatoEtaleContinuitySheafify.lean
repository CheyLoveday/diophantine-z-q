module

public import ZInQKernel.Contrib.OneProof.KatoEtaleContinuityBase

/-! Two comparison results for the continuity of étale cohomology along cofiltered limits
(Stacks 03Q6, 09YQ): the étale inverse image along `p : Y ⟶ X` is the sheafified left Kan
extension, along affine base change, of the restriction to the affine étale site of `X`; and
sheafification on the small étale site does not change the values at affine objects of a
presheaf whose restriction to the affine étale site is already a sheaf. -/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite

namespace ZInQ.Manuscript.RC.KatoSupport

universe u

attribute [local instance] etaleContinuityHasPullbacksAlong etaleContinuityStableAlong

variable {X Y : Scheme.{u}} (p : Y ⟶ X)

/-- S1: the inverse image is the sheafified Lan of the affine restriction.

Both `etaleInverseImage p` precomposed with the inverse of the restriction equivalence and the
sheafified left Kan extension along `etaleAffineBaseChange p` are left adjoint to
`etaleDirectImage p ⋙ etaleAffineRestrict X`; we compare them by uniqueness of left adjoints
and cancel the equivalence. -/
def etaleInverseImageIsoSheafifyLan :
    etaleInverseImage p ≅ etaleAffineRestrict X ⋙ sheafToPresheaf _ _ ⋙
      (etaleAffineBaseChange p).op.lan ⋙ presheafToSheaf Y.smallEtaleTopology AddCommGrpCat.{u} :=
  let E := Scheme.AffineEtale.sheafEquiv X AddCommGrpCat.{u}
  let adj₁ : E.functor ⋙ etaleInverseImage p ⊣ etaleDirectImage p _ ⋙ E.inverse :=
    E.toAdjunction.comp (etaleInverseImageAdjunction p)
  let adj₂ := Functor.sheafPullbackConstruction.sheafAdjunctionContinuous
    (etaleAffineBaseChange p) AddCommGrpCat.{u} (Scheme.AffineEtale.topology X)
      Y.smallEtaleTopology
  (Functor.leftUnitor _).symm ≪≫ Functor.isoWhiskerRight E.counitIso.symm _ ≪≫
    Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft E.inverse (adj₁.leftAdjointUniq adj₂)

/-- S2: sheafification does not change values at affine objects when the restriction to the
affine site is already a sheaf.

The sheafification map is locally bijective; restricting along the cocontinuous inclusion of the
affine étale site keeps it locally bijective, and a locally bijective morphism of sheaves is an
isomorphism. -/
theorem isIso_toSheafify_app_of_isSheaf_affine (L : Y.Etaleᵒᵖ ⥤ AddCommGrpCat.{u})
    (hL : Presheaf.IsSheaf (Scheme.AffineEtale.topology Y) ((Scheme.AffineEtale.Spec Y).op ⋙ L))
    (T : Y.AffineEtale) :
    IsIso ((toSheafify Y.smallEtaleTopology L).app (op ((Scheme.AffineEtale.Spec Y).obj T))) := by
  let G := Scheme.AffineEtale.Spec Y
  let f := Functor.whiskerLeft G.op (toSheafify Y.smallEtaleTopology L)
  have h₁ : Presheaf.IsLocallyInjective (Scheme.AffineEtale.topology Y) f :=
    Presheaf.isLocallyInjective_whisker _ Y.smallEtaleTopology G _
  have h₂ : Presheaf.IsLocallySurjective (Scheme.AffineEtale.topology Y) f :=
    Presheaf.isLocallySurjective_whisker _ Y.smallEtaleTopology G _
  let F₁ : Sheaf (Scheme.AffineEtale.topology Y) AddCommGrpCat.{u} := ⟨_, hL⟩
  let F₂ : Sheaf (Scheme.AffineEtale.topology Y) AddCommGrpCat.{u} :=
    (etaleAffineRestrict Y).obj ((presheafToSheaf _ _).obj L)
  let φ : F₁ ⟶ F₂ := ⟨f⟩
  have : IsIso φ := (Sheaf.isLocallyBijective_iff_isIso φ).1 ⟨h₁, h₂⟩
  have : IsIso f := inferInstanceAs (IsIso ((sheafToPresheaf _ _).map φ))
  exact inferInstanceAs (IsIso (f.app (op T)))

/-- The value of the sheafification at an affine object, identified with the value of the
presheaf when its restriction to the affine étale site is a sheaf. Its inverse is the
sheafification map (`etaleSheafifyAffineValueIso_inv`). -/
def etaleSheafifyAffineValueIso (L : Y.Etaleᵒᵖ ⥤ AddCommGrpCat.{u})
    (hL : Presheaf.IsSheaf (Scheme.AffineEtale.topology Y) ((Scheme.AffineEtale.Spec Y).op ⋙ L))
    (T : Y.AffineEtale) :
    ((presheafToSheaf Y.smallEtaleTopology AddCommGrpCat.{u}).obj L).obj.obj
        (op ((Scheme.AffineEtale.Spec Y).obj T)) ≅
      L.obj (op ((Scheme.AffineEtale.Spec Y).obj T)) :=
  haveI := isIso_toSheafify_app_of_isSheaf_affine L hL T
  (asIso ((toSheafify Y.smallEtaleTopology L).app (op ((Scheme.AffineEtale.Spec Y).obj T)))).symm

theorem etaleSheafifyAffineValueIso_inv (L : Y.Etaleᵒᵖ ⥤ AddCommGrpCat.{u})
    (hL : Presheaf.IsSheaf (Scheme.AffineEtale.topology Y) ((Scheme.AffineEtale.Spec Y).op ⋙ L))
    (T : Y.AffineEtale) :
    (etaleSheafifyAffineValueIso L hL T).inv =
      (toSheafify Y.smallEtaleTopology L).app (op ((Scheme.AffineEtale.Spec Y).obj T)) :=
  rfl

end ZInQ.Manuscript.RC.KatoSupport
