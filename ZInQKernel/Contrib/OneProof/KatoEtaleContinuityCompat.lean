module

public import ZInQKernel.Contrib.OneProof.KatoEtaleContinuity

/-! Compatibility of the identification of Stacks 03Q6 (2) with the canonical maps: under
`etaleInverseImageSectionsIso`, the stage-`j` coprojection of the colimit of sections becomes the
adjunction unit `F(Vⱼ) → G(Vⱼ ×_X Y)` followed by restriction to `V`. The key input is the
compatibility of `etaleInverseImageIsoSheafifyLan` with the adjunction units. -/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite

namespace ZInQ.Manuscript.RC.KatoSupport

universe u

attribute [local instance] etaleContinuityHasPullbacksAlong etaleContinuityStableAlong

variable {X Y : Scheme.{u}} {p : Y ⟶ X}

set_option backward.isDefEq.respectTransparency false in
/-- The unit of the adjunction "sheafified left Kan extension ⊣ pushforward" along affine base
change: the Kan extension unit followed by the sheafification map. -/
theorem sheafPullbackConstruction_unit_app
    (M : Sheaf (Scheme.AffineEtale.topology X) AddCommGrpCat.{u}) :
    (sheafToPresheaf _ _).map ((Functor.sheafPullbackConstruction.sheafAdjunctionContinuous
      (etaleAffineBaseChange p) AddCommGrpCat.{u} (Scheme.AffineEtale.topology X)
      Y.smallEtaleTopology).unit.app M) =
      (etaleAffineBaseChange p).op.lanUnit.app M.obj ≫
        Functor.whiskerLeft (etaleAffineBaseChange p).op
          (toSheafify Y.smallEtaleTopology ((etaleAffineBaseChange p).op.lan.obj M.obj)) := by
  have h := Adjunction.map_restrictFullyFaithful_unit_app
    (adj := ((etaleAffineBaseChange p).op.lanAdjunction AddCommGrpCat.{u}).comp
      (sheafificationAdjunction Y.smallEtaleTopology AddCommGrpCat.{u}))
    (fullyFaithfulSheafToPresheaf _ _) (Functor.FullyFaithful.id _)
    (L := Functor.sheafPullbackConstruction.sheafPullback (etaleAffineBaseChange p)
      AddCommGrpCat.{u} (Scheme.AffineEtale.topology X) Y.smallEtaleTopology)
    (R := (etaleAffineBaseChange p).sheafPushforwardContinuous AddCommGrpCat.{u}
      (Scheme.AffineEtale.topology X) Y.smallEtaleTopology) (Iso.refl _) (Iso.refl _) M
  refine h.trans ?_
  rw [Adjunction.comp_unit_app, Functor.lanAdjunction_unit]
  simp

/-- Compatibility of `etaleInverseImageIsoSheafifyLan` with the units: the sheafified Kan
extension unit followed by the comparison iso is the restriction of the unit of
`etaleInverseImageAdjunction p`. -/
theorem etaleInverseImageIsoSheafifyLan_unit (F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u}) :
    (Functor.sheafPullbackConstruction.sheafAdjunctionContinuous
      (etaleAffineBaseChange p) AddCommGrpCat.{u} (Scheme.AffineEtale.topology X)
      Y.smallEtaleTopology).unit.app ((etaleAffineRestrict X).obj F) ≫
      ((etaleAffineBaseChange p).sheafPushforwardContinuous AddCommGrpCat.{u} _ _).map
        ((etaleInverseImageIsoSheafifyLan p).inv.app F) =
    (etaleAffineRestrict X).map ((etaleInverseImageAdjunction p).unit.app F) := by
  let E := Scheme.AffineEtale.sheafEquiv X AddCommGrpCat.{u}
  let adj₁ : E.functor ⋙ etaleInverseImage p ⊣ etaleDirectImage p _ ⋙ E.inverse :=
    E.toAdjunction.comp (etaleInverseImageAdjunction p)
  let adj₂ := Functor.sheafPullbackConstruction.sheafAdjunctionContinuous
    (etaleAffineBaseChange p) AddCommGrpCat.{u} (Scheme.AffineEtale.topology X)
      Y.smallEtaleTopology
  have h1 := Adjunction.unit_leftAdjointUniq_hom_app adj₂ adj₁ ((etaleAffineRestrict X).obj F)
  have hθ : (etaleInverseImageIsoSheafifyLan p).inv.app F =
      (adj₁.leftAdjointUniq adj₂).inv.app (E.inverse.obj F) ≫
        (etaleInverseImage p).map (E.counit.app F) := by
    dsimp only [etaleInverseImageIsoSheafifyLan]
    simp only [Iso.trans_inv, NatTrans.comp_app, Functor.isoWhiskerRight_inv,
      Functor.whiskerRight_app, Iso.symm_inv, Functor.leftUnitor_hom_app, Category.assoc]
    rfl
  rw [hθ]
  erw [Functor.map_comp]
  have h1' : adj₂.unit.app ((etaleAffineRestrict X).obj F) ≫
      ((etaleAffineBaseChange p).sheafPushforwardContinuous AddCommGrpCat.{u} _ _).map
        ((adj₁.leftAdjointUniq adj₂).inv.app (E.inverse.obj F)) =
      adj₁.unit.app ((etaleAffineRestrict X).obj F) := h1
  rw [← Category.assoc]
  erw [h1']
  rw [Adjunction.comp_unit_app]
  have h2 := (etaleInverseImageAdjunction p).unit.naturality (E.counit.app F)
  change (E.unit.app (E.inverse.obj F) ≫
      E.inverse.map ((etaleInverseImageAdjunction p).unit.app (E.functor.obj (E.inverse.obj F)))) ≫
      E.inverse.map ((etaleDirectImage p _).map ((etaleInverseImage p).map (E.counit.app F))) =
    E.inverse.map ((etaleInverseImageAdjunction p).unit.app F)
  rw [Category.assoc, ← E.inverse.map_comp]
  erw [← h2]
  rw [E.inverse.map_comp, ← Category.assoc, Functor.id_map, E.unit_inverse_comp]
  erw [Category.id_comp]
  rfl

/-- Componentwise form of `etaleInverseImageIsoSheafifyLan_unit` at an affine étale
`X`-scheme `A`. -/
@[reassoc]
theorem etaleInverseImageIsoSheafifyLan_unit_app
    (F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u})
    (A : X.AffineEtale) :
    ((etaleAffineBaseChange p).op.lanUnit.app ((etaleAffineRestrict X).obj F).obj).app (op A) ≫
      (toSheafify Y.smallEtaleTopology (etaleLanPullback p ((etaleAffineRestrict X).obj F).obj)).app
        (op ((etaleAffineBaseChange p).obj A)) ≫
      ((sheafToPresheaf _ _).map ((etaleInverseImageIsoSheafifyLan p).inv.app F)).app
        (op ((etaleAffineBaseChange p).obj A)) =
    ((sheafToPresheaf _ _).map ((etaleInverseImageAdjunction p).unit.app F)).app
      (op ((Scheme.AffineEtale.Spec X).obj A)) := by
  have key := congr_app (congrArg (sheafToPresheaf _ _).map
    (etaleInverseImageIsoSheafifyLan_unit (p := p) F)) (op A)
  erw [Functor.map_comp, sheafPullbackConstruction_unit_app] at key
  exact key

/-- The identification of Stacks 03Q6 (2) sends the stage-`j` sections to their image under the
canonical map `F(Vⱼ) → (p_*G)(Vⱼ) = G(Vⱼ ×_X Y) → G(V)` (adjunction unit, then restriction). -/
theorem ι_etaleInverseImageSectionsIso_inv {I : Type u} [SmallCategory I] [IsCofiltered I]
    (PY : EtaleProPresentation p I (Scheme.Etale.mk (𝟙 Y)))
    (F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u})
    {J : Type u} [SmallCategory J] [IsCofiltered J] (V : Y.Etale) [IsAffine V.left]
    (P : EtaleProPresentation p J V) (j : J) :
    colimit.ι (P.D.op ⋙ ((etaleAffineRestrict X).obj F).obj) (op j) ≫
        (etaleInverseImageSectionsIso PY F V P).inv =
      ((sheafToPresheaf _ _).map ((etaleInverseImageAdjunction p).unit.app F)).app
          (op ((Scheme.AffineEtale.Spec X).obj (P.D.obj j))) ≫
        ((etaleInverseImage p).obj F).obj.map (P.toBaseChange j).op := by
  refine Eq.trans ?_ (etaleInverseImageIsoSheafifyLan_unit_app_assoc (p := p) F (P.D.obj j) _)
  simp only [etaleInverseImageSectionsIso, Iso.trans_inv, Category.assoc, Functor.mapIso_inv,
    Iso.op_inv, Iso.symm_inv, Iso.op_hom, Iso.app_inv, etaleSheafifyAffineValueIso_inv]
  rw [P.ι_lanValueIso_inv_assoc]
  congr 1
  rw [← Functor.map_comp_assoc]
  erw [(toSheafify Y.smallEtaleTopology _).naturality_assoc]
  erw [((sheafToPresheaf _ _).map ((etaleInverseImageIsoSheafifyLan p).inv.app F)).naturality_assoc]
  congr 2
  erw [← Functor.map_comp]
  rw [Category.assoc, ← op_comp, Iso.inv_hom_id, op_id, Category.comp_id]
  rfl

end ZInQ.Manuscript.RC.KatoSupport
