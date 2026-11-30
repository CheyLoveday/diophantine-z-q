import ZInQKernel.Contrib.OneProof.KatoEtaleOddStrictStalk

/-! # The stalk of a direct image along a base-changed neighbourhood presentation

Let `A₀ → A₁` be a ring map, `Ω` a separably closed field over `A₀`, and let `L` be the pushout
`A₁ ⊗_{A₀} A₀^{sh}` (given by `g`, `q` and the pushout square `h`). For an abelian étale sheaf `G`
on `Spec A₁`, the stalk at the geometric point `Spec Ω ⟶ Spec A₀` of the direct image of `G` along
`Spec A₁ ⟶ Spec A₀` is the group of global sections of the inverse image of `G` on `Spec L`
(`nbhdDirectImageStalkIso`). This generalizes `katoOddPlaceDirectImageStalkIso`, which is the
special case of the odd-place pushout square (`katoOddPlaceDirectImageStalkIso_eq`).

* `toPresheafFiber_nbhdDirectImageStalkIso_hom`: on the stalk injection at a pointed
  neighbourhood `B`, the isomorphism is the identification of the base change of `Spec B` with the
  stage `Spec (A₁ ⊗_{A₀} B)`, followed by the adjunction unit and the restriction to `Spec L`.
* `nbhdDirectImageStalkIso_naturality`: the isomorphism is natural in `G`.
* `nbhdProPresentation_toBaseChange_left_fst` and companions: the stage maps
  `Spec L ⟶ Spec (A₁ ⊗_{A₀} B)` of the canonical maps to the base changes. -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite StrictHenselization
open scoped TensorProduct

namespace ZInQ.Manuscript.RC.KatoSupport

universe u

attribute [local instance] etaleContinuityHasPullbacksAlong etaleContinuityStableAlong

section StageMap

variable {A₀ A₁ : Type u} [CommRing A₀] [CommRing A₁] [Algebra A₀ A₁]
  (Ω : Type u) [Field Ω] [Algebra A₀ Ω]
  {L : Type u} [CommRing L] (g : StrictHenselization A₀ Ω →+* L) (q : A₁ →+* L)
  (h : IsPushout (CommRingCat.ofHom (algebraMap A₀ A₁))
     (CommRingCat.ofHom (algebraMap A₀ (StrictHenselization A₀ Ω)))
     (CommRingCat.ofHom q) (CommRingCat.ofHom g))

set_option backward.isDefEq.respectTransparency false in
/-- The stage leg of the canonical map from `Spec L` to the base change of the stage at `B`:
it is `Spec` of the comparison map `A₁ ⊗[A₀] B → L`. -/
@[reassoc (attr := simp)]
theorem nbhdProPresentation_toBaseChange_left_fst (B : (Nbhd A₀ Ω)ᵒᵖ) :
    ((nbhdProPresentation Ω g q h).toBaseChange B).left ≫ pullback.fst _ _ =
      Spec.map (CommRingCat.ofHom (nbhdBaseChangeLift Ω g q h B.unop)) :=
  ((nbhdProPresentation Ω g q h).toBaseChange_left_fst B).trans
    (nbhdProPresentation_π_app Ω g q h B)

set_option backward.isDefEq.respectTransparency false in
/-- The second leg of the canonical map from `Spec L` to the base change of the stage at `B` is
the identity of `Spec L`. -/
@[reassoc (attr := simp)]
theorem nbhdProPresentation_toBaseChange_left_snd (B : (Nbhd A₀ Ω)ᵒᵖ) :
    ((nbhdProPresentation Ω g q h).toBaseChange B).left ≫ pullback.snd _ _ =
      𝟙 (Spec (CommRingCat.of L)) :=
  pullback.lift_snd _ _ _

set_option backward.isDefEq.respectTransparency false in
/-- The stage leg followed by the projection to the neighbourhood `Spec B` is `Spec` of
`g ∘ ι B : B → A₀^{sh} → L`. -/
@[reassoc]
theorem nbhdProPresentation_toBaseChange_left_fst_includeRight (B : (Nbhd A₀ Ω)ᵒᵖ) :
    ((nbhdProPresentation Ω g q h).toBaseChange B).left ≫ pullback.fst _ _ ≫
        Spec.map (CommRingCat.ofHom
          (Algebra.TensorProduct.includeRight (R := A₀) (A := A₁) (B := B.unop.Ring)).toRingHom) =
      Spec.map (CommRingCat.ofHom (g.comp (ι B.unop))) := by
  rw [nbhdProPresentation_toBaseChange_left_fst_assoc, ← Spec.map_comp]
  congr 1
  exact CommRingCat.hom_ext (RingHom.ext fun b => nbhdBaseChangeLift_one_tmul Ω g q h B.unop b)

set_option backward.isDefEq.respectTransparency false in
/-- The stage leg followed by the structure map of the stage is `Spec q`. -/
@[reassoc]
theorem nbhdProPresentation_toBaseChange_left_fst_algebraMap (B : (Nbhd A₀ Ω)ᵒᵖ) :
    ((nbhdProPresentation Ω g q h).toBaseChange B).left ≫ pullback.fst _ _ ≫
        Spec.map (CommRingCat.ofHom (algebraMap A₁ (A₁ ⊗[A₀] B.unop.Ring))) =
      Spec.map (CommRingCat.ofHom q) := by
  rw [nbhdProPresentation_toBaseChange_left_fst_assoc]
  exact nbhdProPresentation_w_aux Ω g q h B

set_option backward.isDefEq.respectTransparency false in
/-- Under the identification of the stage with the base change `Spec B ×_{Spec A₀} Spec A₁`, the
stage leg has first component `Spec (g ∘ ι B)`. -/
@[reassoc]
theorem nbhdProPresentation_toBaseChange_left_fst_objIso_fst (B : (Nbhd A₀ Ω)ᵒᵖ) :
    ((nbhdProPresentation Ω g q h).toBaseChange B).left ≫ pullback.fst _ _ ≫
        (nbhdBaseChangeObjIso A₁ Ω B.unop).hom ≫ pullback.fst _ _ =
      Spec.map (CommRingCat.ofHom (g.comp (ι B.unop))) := by
  rw [nbhdBaseChangeObjIso_hom_fst]
  exact nbhdProPresentation_toBaseChange_left_fst_includeRight Ω g q h B

set_option backward.isDefEq.respectTransparency false in
/-- Under the identification of the stage with the base change `Spec B ×_{Spec A₀} Spec A₁`, the
stage leg has second component `Spec q`. -/
@[reassoc]
theorem nbhdProPresentation_toBaseChange_left_fst_objIso_snd (B : (Nbhd A₀ Ω)ᵒᵖ) :
    ((nbhdProPresentation Ω g q h).toBaseChange B).left ≫ pullback.fst _ _ ≫
        (nbhdBaseChangeObjIso A₁ Ω B.unop).hom ≫ pullback.snd _ _ =
      Spec.map (CommRingCat.ofHom q) := by
  rw [nbhdBaseChangeObjIso_hom_snd]
  exact nbhdProPresentation_toBaseChange_left_fst_algebraMap Ω g q h B

end StageMap

section FiberInv

variable (A : Type u) [CommRing A] (Ω : Type u) [Field Ω] [Algebra A Ω] [IsSepClosed Ω]

set_option backward.isDefEq.respectTransparency false in
/-- The inverse of `nbhdSheafFiberIso` on the colimit injection at a pointed neighbourhood is the
canonical map to the stalk. -/
@[reassoc]
theorem ι_nbhdSheafFiberIso_inv (G : Sheaf (Spec (CommRingCat.of A)).smallEtaleTopology
      AddCommGrpCat.{u}) (B : Nbhd A Ω) :
    colimit.ι ((nbhdEtale A Ω).op ⋙
        (sheafToPresheaf (Spec (CommRingCat.of A)).smallEtaleTopology AddCommGrpCat.{u}).obj G)
        (op (op B)) ≫ (nbhdSheafFiberIso A Ω G).inv =
      (Scheme.pointSmallEtale (nbhdGeomPoint A Ω)).toPresheafFiber ((nbhdEtale A Ω).obj (op B))
        (nbhdPointOver A Ω B) G.obj := by
  rw [Iso.comp_inv_eq]
  exact (toPresheafFiber_nbhdStalkColimitIso_hom A Ω _ B).symm

set_option backward.isDefEq.respectTransparency false in
/-- `nbhdSheafFiberIso` sends the canonical map to the stalk at a pointed neighbourhood to the
colimit injection at that neighbourhood. -/
@[reassoc]
theorem toPresheafFiber_nbhdSheafFiberIso_hom
    (G : Sheaf (Spec (CommRingCat.of A)).smallEtaleTopology AddCommGrpCat.{u}) (B : Nbhd A Ω) :
    (Scheme.pointSmallEtale (nbhdGeomPoint A Ω)).toPresheafFiber ((nbhdEtale A Ω).obj (op B))
        (nbhdPointOver A Ω B) G.obj ≫ (nbhdSheafFiberIso A Ω G).hom =
      colimit.ι ((nbhdEtale A Ω).op ⋙
        (sheafToPresheaf (Spec (CommRingCat.of A)).smallEtaleTopology AddCommGrpCat.{u}).obj G)
        (op (op B)) :=
  toPresheafFiber_nbhdStalkColimitIso_hom A Ω _ B

end FiberInv

section StalkIso

variable {A₀ A₁ : Type u} [CommRing A₀] [CommRing A₁] [Algebra A₀ A₁]
  (Ω : Type u) [Field Ω] [Algebra A₀ Ω] [IsSepClosed Ω]
  {L : Type u} [CommRing L] (g : StrictHenselization A₀ Ω →+* L) (q : A₁ →+* L)
  (h : IsPushout (CommRingCat.ofHom (algebraMap A₀ A₁))
     (CommRingCat.ofHom (algebraMap A₀ (StrictHenselization A₀ Ω)))
     (CommRingCat.ofHom q) (CommRingCat.ofHom g))

/-- The stalk of the direct image along `Spec A₁ ⟶ Spec A₀` at the geometric point
`Spec Ω ⟶ Spec A₀` is the group of global sections of the inverse image on `Spec L`, where
`L = A₁ ⊗_{A₀} A₀^{sh}` (Stacks 03Q9 in degree zero). -/
noncomputable def nbhdDirectImageStalkIso (G : EtaleAb (Spec (CommRingCat.of A₁))) :
    (Scheme.pointSmallEtale (nbhdGeomPoint A₀ Ω)).sheafFiber.obj
        ((etaleDirectImage (Spec.map (CommRingCat.ofHom (algebraMap A₀ A₁))) AddCommGrpCat.{u}).obj G) ≅
      ((etaleInverseImage (Spec.map (CommRingCat.ofHom q))).obj G).obj.obj
          (op (Scheme.Etale.mk (𝟙 (Spec (CommRingCat.of L))))) :=
  nbhdSheafFiberIso _ Ω _ ≪≫
    HasColimit.isoOfNatIso (Functor.isoWhiskerRight (NatIso.op (nbhdBaseChangeIso A₁ Ω)) G.obj) ≪≫
    (etaleInverseImageGlobalSectionsIso (nbhdProPresentation Ω g q h) G).symm

set_option backward.isDefEq.respectTransparency false in
/-- The stage-map description: on the stalk injection at a pointed neighbourhood `B`, the
isomorphism is the identification of the base change of `Spec B` with the stage, followed by the
adjunction unit and the restriction to `Spec L`. -/
@[reassoc]
theorem toPresheafFiber_nbhdDirectImageStalkIso_hom (G : EtaleAb (Spec (CommRingCat.of A₁)))
    (B : Nbhd A₀ Ω) :
    (Scheme.pointSmallEtale (nbhdGeomPoint A₀ Ω)).toPresheafFiber ((nbhdEtale A₀ Ω).obj (op B))
        (nbhdPointOver A₀ Ω B)
        ((etaleDirectImage (Spec.map (CommRingCat.ofHom (algebraMap A₀ A₁))) AddCommGrpCat.{u}).obj G).obj ≫
      (nbhdDirectImageStalkIso Ω g q h G).hom =
    G.obj.map ((nbhdBaseChangeIso A₁ Ω).hom.app (op B)).op ≫
      ((sheafToPresheaf _ _).map ((etaleInverseImageAdjunction (Spec.map (CommRingCat.ofHom q))).unit.app G)).app
        (op ((Scheme.AffineEtale.Spec _).obj ((nbhdProPresentation Ω g q h).D.obj (op B)))) ≫
      ((etaleInverseImage (Spec.map (CommRingCat.ofHom q))).obj G).obj.map
        ((nbhdProPresentation Ω g q h).toBaseChange (op B)).op := by
  rw [nbhdDirectImageStalkIso, Iso.trans_hom, Iso.trans_hom]
  erw [toPresheafFiber_nbhdSheafFiberIso_hom_assoc]
  rw [HasColimit.ι_isoOfNatIso_hom_assoc, Iso.symm_hom, etaleInverseImageGlobalSectionsIso]
  erw [ι_etaleInverseImageSectionsIso_inv]
  rfl

set_option backward.isDefEq.respectTransparency false in
/-- Naturality of `nbhdDirectImageStalkIso` in the sheaf. -/
theorem nbhdDirectImageStalkIso_naturality {G₁ G₂ : EtaleAb (Spec (CommRingCat.of A₁))}
    (α : G₁ ⟶ G₂) :
    (Scheme.pointSmallEtale (nbhdGeomPoint A₀ Ω)).sheafFiber.map
        ((etaleDirectImage (Spec.map (CommRingCat.ofHom (algebraMap A₀ A₁))) AddCommGrpCat.{u}).map α) ≫
      (nbhdDirectImageStalkIso Ω g q h G₂).hom =
    (nbhdDirectImageStalkIso Ω g q h G₁).hom ≫
      ((sheafToPresheaf _ _).map ((etaleInverseImage (Spec.map (CommRingCat.ofHom q))).map α)).app
        (op (Scheme.Etale.mk (𝟙 (Spec (CommRingCat.of L))))) := by
  rw [← cancel_epi (nbhdSheafFiberIso A₀ Ω
    ((etaleDirectImage (Spec.map (CommRingCat.ofHom (algebraMap A₀ A₁))) AddCommGrpCat.{u}).obj G₁)).inv]
  apply colimit.hom_ext
  rintro ⟨⟨B⟩⟩
  rw [ι_nbhdSheafFiberIso_inv_assoc, ι_nbhdSheafFiberIso_inv_assoc,
    toPresheafFiber_nbhdDirectImageStalkIso_hom_assoc]
  erw [GrothendieckTopology.Point.toPresheafFiber_naturality_assoc]
  erw [toPresheafFiber_nbhdDirectImageStalkIso_hom]
  have h1 := ((sheafToPresheaf _ AddCommGrpCat.{u}).map
    ((etaleInverseImage (Spec.map (CommRingCat.ofHom q))).map α)).naturality
      ((nbhdProPresentation Ω g q h).toBaseChange (op B)).op
  have h2 : ((sheafToPresheaf _ AddCommGrpCat.{u}).map
        ((etaleInverseImageAdjunction (Spec.map (CommRingCat.ofHom q))).unit.app G₁)).app
          (op ((Scheme.AffineEtale.Spec _).obj ((nbhdProPresentation Ω g q h).D.obj (op B)))) ≫
      ((sheafToPresheaf _ AddCommGrpCat.{u}).map
        ((etaleInverseImage (Spec.map (CommRingCat.ofHom q))).map α)).app
          (op ((etaleAffineBaseChange (Spec.map (CommRingCat.ofHom q))).obj
            ((nbhdProPresentation Ω g q h).D.obj (op B)))) =
      ((sheafToPresheaf _ AddCommGrpCat.{u}).map α).app
          (op ((Scheme.AffineEtale.Spec _).obj ((nbhdProPresentation Ω g q h).D.obj (op B)))) ≫
        ((sheafToPresheaf _ AddCommGrpCat.{u}).map
          ((etaleInverseImageAdjunction (Spec.map (CommRingCat.ofHom q))).unit.app G₂)).app
            (op ((Scheme.AffineEtale.Spec _).obj ((nbhdProPresentation Ω g q h).D.obj (op B)))) := by
    have := congr_app (congrArg (sheafToPresheaf _ AddCommGrpCat.{u}).map
      ((etaleInverseImageAdjunction (Spec.map (CommRingCat.ofHom q))).unit.naturality α))
      (op ((Scheme.AffineEtale.Spec _).obj ((nbhdProPresentation Ω g q h).D.obj (op B))))
    simp only [Functor.map_comp, NatTrans.comp_app, Functor.id_map, Functor.comp_map] at this
    exact this.symm
  have h3 := ((sheafToPresheaf _ AddCommGrpCat.{u}).map α).naturality
    ((nbhdBaseChangeIso A₁ Ω).hom.app (op B)).op
  erw [h1, reassoc_of% h2, ← reassoc_of% h3]
  rfl

end StalkIso

section OddPlace

attribute [local instance] katoFullAlgebra

variable (K : Type u) [Field K] [NumberField K] {M : ℕ} [NeZero M]
variable (v : oddClosedSupport K M)
variable (Ω : Type u) [Field Ω] [Algebra (katoOddPlaceLocalRing K v) Ω]
  [Algebra (Localization.Away (2 : NumberField.RingOfIntegers K)) Ω]
  [IsScalarTower (Localization.Away (2 : NumberField.RingOfIntegers K)) (katoOddPlaceLocalRing K v) Ω]
  [Algebra (IsLocalRing.ResidueField (katoOddPlaceLocalRing K v)) Ω]
  [IsScalarTower (katoOddPlaceLocalRing K v) (IsLocalRing.ResidueField (katoOddPlaceLocalRing K v)) Ω]
  [IsSepClosed Ω]

set_option backward.isDefEq.respectTransparency false in
/-- The odd-place stalk isomorphism is the special case of `nbhdDirectImageStalkIso` for the
odd-place pushout square. -/
theorem katoOddPlaceDirectImageStalkIso_eq
    (F : Sheaf (Spec (CommRingCat.of (Localization.Away
      ((2 : NumberField.RingOfIntegers K) * (M : NumberField.RingOfIntegers K))))).smallEtaleTopology
      AddCommGrpCat.{u}) :
    katoOddPlaceDirectImageStalkIso K v Ω F =
      nbhdDirectImageStalkIso Ω _ _ (katoDyadicStrict_isPushout K v Ω) F :=
  rfl

/-- Naturality of the odd-place stalk isomorphism in the sheaf. -/
theorem katoOddPlaceDirectImageStalkIso_naturality
    {F₁ F₂ : Sheaf (Spec (CommRingCat.of (Localization.Away
      ((2 : NumberField.RingOfIntegers K) * (M : NumberField.RingOfIntegers K))))).smallEtaleTopology
      AddCommGrpCat.{u}} (α : F₁ ⟶ F₂) :
    (Scheme.pointSmallEtale (nbhdGeomPoint (Localization.Away (2 : NumberField.RingOfIntegers K))
        Ω)).sheafFiber.map ((katoFullDirectImage K M).map α) ≫
      (katoOddPlaceDirectImageStalkIso K v Ω F₂).hom =
    (katoOddPlaceDirectImageStalkIso K v Ω F₁).hom ≫
      ((sheafToPresheaf _ _).map ((etaleInverseImage (katoTraitGenericToFull K
        (FractionRing (katoOddPlaceStrict K v Ω)) (katoOddPlaceStrict_modulus_ne_zero K v Ω))).map
          α)).app (op (Scheme.Etale.mk (𝟙 (Spec (CommRingCat.of
            (FractionRing (katoOddPlaceStrict K v Ω))))))) :=
  nbhdDirectImageStalkIso_naturality Ω _ _ (katoDyadicStrict_isPushout K v Ω) α

end OddPlace

end ZInQ.Manuscript.RC.KatoSupport
