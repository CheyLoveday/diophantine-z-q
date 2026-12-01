module

public import ZInQKernel.Contrib.OneProof.KatoEtaleContinuitySheaf

/-! Continuity of étale sections along cofiltered limits (Stacks 03Q6 for `H⁰`, the case used in
Theorem 03Q9 = 59.53.1).

Setting: `p : Y ⟶ X` and a presentation `PY` of `Y` as the limit of a cofiltered diagram
`D : I ⥤ X.AffineEtale` of affine étale `X`-schemes (e.g. `Y = X ×_S Spec 𝒪^{sh}` presented by
the affine étale neighbourhoods `X ×_S Vᵢ`). For an abelian étale sheaf `F` on `X` and its
inverse image `G = etaleInverseImage p F`:

* `etaleInverseImageSectionsIso` (Stacks 03Q6 step (2)): for every affine étale `Y`-scheme `V`
  presented as `lim Vⱼ` by affine étale `X`-schemes, `G(V) ≅ colim_j F(Vⱼ)`;
* `etaleInverseImageGlobalSectionsIso` (the `H⁰` statement): `Γ(Y, G) ≅ colim_i F(Dᵢ)`;
* every affine étale `V → Y` admits such a presentation (`EtaleProPresentation.exists_descent`,
  from Stacks 00U2 (9)).

Since each `Dᵢ → X` is étale, `F(Dᵢ)` is `H⁰(Dᵢ, F|_{Dᵢ})`, so the right side is the colimit of
the sections on the stages. -/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite

namespace ZInQ.Manuscript.RC.KatoSupport

universe u

attribute [local instance] etaleContinuityHasPullbacksAlong etaleContinuityStableAlong

variable {X Y : Scheme.{u}} {p : Y ⟶ X}

/-- The restriction of `F` to the affine étale site is `F` on the underlying étale schemes. -/
theorem etaleAffineRestrict_obj_obj (F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u})
    (U : X.AffineEtale) :
    ((etaleAffineRestrict X).obj F).obj.obj (op U) =
      F.obj.obj (op ((Scheme.AffineEtale.Spec X).obj U)) := rfl

/-- The affine étale `Y`-scheme `Spec Γ(V) → V → Y` attached to an étale `Y`-scheme `V`. -/
def etaleAffineModel (V : Y.Etale) [IsAffine V.left] : Y.AffineEtale :=
  Scheme.AffineEtale.mk (V.left.isoSpec.inv ≫ V.hom)

/-- For affine `V`, the affine model is isomorphic to `V` in the small étale site. -/
def etaleAffineModelIso (V : Y.Etale) [IsAffine V.left] :
    (Scheme.AffineEtale.Spec Y).obj (etaleAffineModel V) ≅ V :=
  MorphismProperty.Over.isoMk V.left.isoSpec.symm rfl

/-- Stacks 03Q6, step (2): the sections of the inverse image over an affine étale `Y`-scheme
`V = lim Vⱼ` presented by affine étale `X`-schemes are the colimit of the sections of `F`
over the stages, provided `Y` itself is presented (`PY`). -/
def etaleInverseImageSectionsIso {I : Type u} [SmallCategory I] [IsCofiltered I]
    (PY : EtaleProPresentation p I (Scheme.Etale.mk (𝟙 Y)))
    (F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u})
    {J : Type u} [SmallCategory J] [IsCofiltered J] (V : Y.Etale) [IsAffine V.left]
    (P : EtaleProPresentation p J V) :
    ((etaleInverseImage p).obj F).obj.obj (op V) ≅
      colimit (P.D.op ⋙ ((etaleAffineRestrict X).obj F).obj) :=
  let L := etaleLanPullback p ((etaleAffineRestrict X).obj F).obj
  let hL := etaleLanPullback_isSheaf_affine PY F
  let T := etaleAffineModel V
  let e := etaleAffineModelIso V
  ((etaleInverseImage p).obj F).obj.mapIso e.op ≪≫
    ((sheafToPresheaf _ _).mapIso ((etaleInverseImageIsoSheafifyLan p).app F)).app
      (op ((Scheme.AffineEtale.Spec Y).obj T)) ≪≫
    etaleSheafifyAffineValueIso L hL T ≪≫ L.mapIso e.op.symm ≪≫ P.lanValueIso _

/-- The `H⁰` statement of Stacks 03Q6 in the presented case: global sections of the inverse
image on the limit are the colimit of the sections on the stages. -/
def etaleInverseImageGlobalSectionsIso {I : Type u} [SmallCategory I] [IsCofiltered I]
    (PY : EtaleProPresentation p I (Scheme.Etale.mk (𝟙 Y)))
    (F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u}) [IsAffine Y] :
    ((etaleInverseImage p).obj F).obj.obj (op (Scheme.Etale.mk (𝟙 Y))) ≅
      colimit (PY.D.op ⋙ ((etaleAffineRestrict X).obj F).obj) :=
  haveI : IsAffine (Scheme.Etale.mk (𝟙 Y)).left := inferInstanceAs (IsAffine Y)
  etaleInverseImageSectionsIso PY F _ PY

theorem etaleSheafifyAffineValueIso_hom_naturality {L₁ L₂ : Y.Etaleᵒᵖ ⥤ AddCommGrpCat.{u}}
    (β : L₁ ⟶ L₂)
    (hL₁ : Presheaf.IsSheaf (Scheme.AffineEtale.topology Y) ((Scheme.AffineEtale.Spec Y).op ⋙ L₁))
    (hL₂ : Presheaf.IsSheaf (Scheme.AffineEtale.topology Y) ((Scheme.AffineEtale.Spec Y).op ⋙ L₂))
    (T : Y.AffineEtale) :
    (etaleSheafifyAffineValueIso L₁ hL₁ T).hom ≫ β.app _ =
      ((sheafToPresheaf _ _).map ((presheafToSheaf Y.smallEtaleTopology _).map β)).app _ ≫
        (etaleSheafifyAffineValueIso L₂ hL₂ T).hom := by
  rw [← cancel_epi (etaleSheafifyAffineValueIso L₁ hL₁ T).inv, Iso.inv_hom_id_assoc,
    ← cancel_mono (etaleSheafifyAffineValueIso L₂ hL₂ T).inv, Category.assoc, Category.assoc,
    Iso.hom_inv_id, Category.comp_id, etaleSheafifyAffineValueIso_inv,
    etaleSheafifyAffineValueIso_inv]
  exact congr_app (toSheafify_naturality Y.smallEtaleTopology β) _

/-- The identification of Stacks 03Q6 (2) is natural in the sheaf `F`. -/
theorem etaleInverseImageSectionsIso_naturality {I : Type u} [SmallCategory I] [IsCofiltered I]
    (PY : EtaleProPresentation p I (Scheme.Etale.mk (𝟙 Y)))
    {F₁ F₂ : Sheaf X.smallEtaleTopology AddCommGrpCat.{u}} (α : F₁ ⟶ F₂)
    {J : Type u} [SmallCategory J] [IsCofiltered J] (V : Y.Etale) [IsAffine V.left]
    (P : EtaleProPresentation p J V) :
    ((sheafToPresheaf _ _).map ((etaleInverseImage p).map α)).app (op V) ≫
        (etaleInverseImageSectionsIso PY F₂ V P).hom =
      (etaleInverseImageSectionsIso PY F₁ V P).hom ≫
        colim.map (Functor.whiskerLeft P.D.op
          ((sheafToPresheaf _ _).map ((etaleAffineRestrict X).map α))) := by
  let β := (etaleAffineBaseChange p).op.lan.map
    ((sheafToPresheaf _ _).map ((etaleAffineRestrict X).map α))
  have h3 := etaleSheafifyAffineValueIso_hom_naturality β (etaleLanPullback_isSheaf_affine PY F₁)
    (etaleLanPullback_isSheaf_affine PY F₂) (etaleAffineModel V)
  have h2 := congr_app (congrArg (sheafToPresheaf _ _).map
    ((etaleInverseImageIsoSheafifyLan p).hom.naturality α))
    (op ((Scheme.AffineEtale.Spec Y).obj (etaleAffineModel V)))
  have h5 := P.lanValueIso_naturality_right ((sheafToPresheaf _ _).map ((etaleAffineRestrict X).map α))
  simp only [Functor.map_comp, NatTrans.comp_app] at h2
  simp only [etaleInverseImageSectionsIso, Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom,
    Iso.op_hom, Iso.op_inv, Iso.app_hom, Category.assoc]
  erw [← NatTrans.naturality_assoc]
  congr 1
  erw [reassoc_of% h2]
  congr 1
  erw [← reassoc_of% h3]
  congr 1
  erw [← NatTrans.naturality_assoc]
  congr 1

/-- Every affine étale `Y`-scheme is presented by affine étale `X`-schemes once `Y` is
(Stacks 03Q6 step (1), from Stacks 00U2 (9)). -/
theorem EtaleProPresentation.exists_of_isAffine {I : Type u} [SmallCategory I] [IsCofiltered I]
    (PY : EtaleProPresentation p I (Scheme.Etale.mk (𝟙 Y))) (V : Y.Etale) [IsAffine V.left] :
    ∃ (i₀ : I), Nonempty (EtaleProPresentation p (Over i₀) V) := by
  let gV : V ⟶ Scheme.Etale.mk (𝟙 Y) := MorphismProperty.Over.homMk V.hom (Category.comp_id _) trivial
  obtain ⟨i₀, h⟩ := PY.exists_descent gV
  obtain ⟨PV, -, -, -⟩ := h i₀ (𝟙 i₀)
  exact ⟨i₀, ⟨PV⟩⟩

/-- Stacks 03Q6 (2), existence form: for every affine étale `V → Y` there are a stage `i₀` and
a presentation `V = lim_{i ≤ i₀} Vᵢ` with `G(V) ≅ colim_{i ≤ i₀} F(Vᵢ)`. -/
theorem etaleInverseImage_sections_colimit {I : Type u} [SmallCategory I] [IsCofiltered I]
    (PY : EtaleProPresentation p I (Scheme.Etale.mk (𝟙 Y)))
    (F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u}) (V : Y.Etale) [IsAffine V.left] :
    ∃ (i₀ : I) (P : EtaleProPresentation p (Over i₀) V),
      Nonempty (((etaleInverseImage p).obj F).obj.obj (op V) ≅
        colimit (P.D.op ⋙ ((etaleAffineRestrict X).obj F).obj)) := by
  obtain ⟨i₀, ⟨P⟩⟩ := PY.exists_of_isAffine V
  exact ⟨i₀, P, ⟨etaleInverseImageSectionsIso PY F V P⟩⟩

end ZInQ.Manuscript.RC.KatoSupport
