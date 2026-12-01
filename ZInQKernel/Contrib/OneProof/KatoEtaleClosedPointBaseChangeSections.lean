import ZInQKernel.Contrib.OneProof.KatoEtaleBaseChange

/-! The base-change map on sections

For a commutative square of schemes
```
  T_U --t_U--> U
   |j_T        |j
   v           v
   T  ---t---> Y
```
and an étale `V` over `Y`, the canonical isomorphism
`T_U ×_T (T ×_Y V) ≅ T_U ×_U (U ×_Y V)` of étale `T_U`-schemes describes the
composition square of direct images on sections, and hence the sheaf-level
base-change map `t^* j_* ⟶ j_{T*} t_U^*` after the adjunction units. -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Functor CategoryTheory.Limits Opposite

namespace ZInQ.Manuscript.RC.KatoSupport

universe u

local instance closedPointBCSecHasPullbacksAlong {X Y : Scheme.{u}} (f : X ⟶ Y) :
    MorphismProperty.HasPullbacksAlong (@Etale : MorphismProperty Scheme.{u}) f :=
  ⟨fun g _ => inferInstanceAs (HasPullback g f)⟩

local instance closedPointBCSecStableAlong {X Y : Scheme.{u}} (f : X ⟶ Y) :
    MorphismProperty.IsStableUnderBaseChangeAlong (@Etale : MorphismProperty Scheme.{u}) f where
  of_isPullback := MorphismProperty.IsStableUnderBaseChange.of_isPullback (P := @Etale)

section

variable {TU U T Y : Scheme.{u}} (j : U ⟶ Y) (t : T ⟶ Y) (jT : TU ⟶ T) (tU : TU ⟶ U)
  (hsq : jT ≫ t = tU ≫ j)

/-- The canonical isomorphism `TU ×_T (T ×_Y V) ≅ TU ×_U (U ×_Y V)` of étale
`TU`-schemes: the component at `V` of the canonical isomorphism of iterated
base changes around the square. -/
noncomputable def etaleSquareIso (V : Y.Etale) :
    (etaleBaseChange jT).obj ((etaleBaseChange t).obj V) ≅
      (etaleBaseChange tU).obj ((etaleBaseChange j).obj V) :=
  (etaleBaseChangeSquareIso j t jT tU hsq).app V

/-- The component of the square isomorphism, spelled out. -/
theorem etaleSquareIso_eq (V : Y.Etale) :
    etaleSquareIso j t jT tU hsq V =
      (etaleBaseChangeComp jT t).symm.app V ≪≫ eqToIso (by rw [hsq]) ≪≫
        (etaleBaseChangeComp tU j).app V := by
  ext1
  simp [etaleSquareIso, etaleBaseChangeSquareIso, eqToHom_app]

/-- Transport of an étale scheme along an equality of base morphisms does not
change the second projection. -/
theorem closedPointBCSec_eqToHom_snd {g g' : TU ⟶ Y} (e : g = g') (V : Y.Etale) :
    ((eqToHom (congrArg etaleBaseChange e)).app V).left ≫ pullback.snd V.hom g' =
      pullback.snd V.hom g := by
  subst e
  exact Category.id_comp _

/-- Transport of an étale scheme along an equality of base morphisms does not
change the first projection. -/
theorem closedPointBCSec_eqToHom_fst {g g' : TU ⟶ Y} (e : g = g') (V : Y.Etale) :
    ((eqToHom (congrArg etaleBaseChange e)).app V).left ≫ pullback.fst V.hom g' =
      pullback.fst V.hom g := by
  subst e
  exact Category.id_comp _

/-- The composition isomorphism of base changes preserves the projection to the
base. -/
theorem closedPointBCSec_comp_hom_snd {X X' Z : Scheme.{u}} (f : X ⟶ X') (g : X' ⟶ Z)
    (V : Z.Etale) :
    ((etaleBaseChangeComp f g).hom.app V).left ≫ pullback.snd _ _ =
      pullback.snd V.hom (f ≫ g) := by
  change ((pullback.congrHom rfl rfl).hom ≫ (pullbackLeftPullbackSndIso V.hom g f).inv) ≫
    pullback.snd _ _ = _
  simp

/-- The composition isomorphism of base changes preserves the projection to `V`. -/
theorem closedPointBCSec_comp_hom_fst_fst {X X' Z : Scheme.{u}} (f : X ⟶ X') (g : X' ⟶ Z)
    (V : Z.Etale) :
    ((etaleBaseChangeComp f g).hom.app V).left ≫ pullback.fst _ _ ≫ pullback.fst _ _ =
      pullback.fst V.hom (f ≫ g) :=
  MorphismProperty.Over.pullbackComp_left_fst_fst (P := @Etale) (Q := ⊤) f g V

/-- The two components of the composition isomorphism cancel on underlying schemes. -/
theorem closedPointBCSec_comp_inv_hom_left {X X' Z : Scheme.{u}} (f : X ⟶ X') (g : X' ⟶ Z)
    (V : Z.Etale) {W : Scheme.{u}}
    (k : ((etaleBaseChange f).obj ((etaleBaseChange g).obj V)).left ⟶ W) :
    ((etaleBaseChangeComp f g).inv.app V).left ≫ ((etaleBaseChangeComp f g).hom.app V).left ≫ k =
      k := by
  have h := congrArg (fun φ => φ.left) ((etaleBaseChangeComp f g).inv_hom_id_app V)
  exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ k) h).trans (Category.id_comp k))

/-- The inverse composition isomorphism preserves the projection to the base. -/
theorem closedPointBCSec_comp_inv_snd {X X' Z : Scheme.{u}} (f : X ⟶ X') (g : X' ⟶ Z)
    (V : Z.Etale) :
    ((etaleBaseChangeComp f g).inv.app V).left ≫ pullback.snd V.hom (f ≫ g) =
      pullback.snd _ _ := by
  rw [← closedPointBCSec_comp_hom_snd f g V]
  exact closedPointBCSec_comp_inv_hom_left f g V _

/-- The inverse composition isomorphism preserves the projection to `V`. -/
theorem closedPointBCSec_comp_inv_fst {X X' Z : Scheme.{u}} (f : X ⟶ X') (g : X' ⟶ Z)
    (V : Z.Etale) :
    ((etaleBaseChangeComp f g).inv.app V).left ≫ pullback.fst V.hom (f ≫ g) =
      pullback.fst _ _ ≫ pullback.fst _ _ := by
  rw [← closedPointBCSec_comp_hom_fst_fst f g V]
  exact closedPointBCSec_comp_inv_hom_left f g V _

/-- The square isomorphism lies over `T_U`. -/
theorem etaleSquareIso_hom_snd (V : Y.Etale) :
    (etaleSquareIso j t jT tU hsq V).hom.left ≫ pullback.snd _ _ = pullback.snd _ _ := by
  change (((etaleBaseChangeComp jT t).inv.app V).left ≫
    ((eqToHom (congrArg etaleBaseChange hsq)).app V).left ≫
      ((etaleBaseChangeComp tU j).hom.app V).left) ≫ pullback.snd _ _ = _
  refine (Category.assoc _ _ _).trans ?_
  refine (whisker_eq _ ((Category.assoc _ _ _).trans
    (whisker_eq _ (closedPointBCSec_comp_hom_snd tU j V)))).trans ?_
  refine (whisker_eq _ (closedPointBCSec_eqToHom_snd hsq V)).trans ?_
  exact closedPointBCSec_comp_inv_snd jT t V

/-- The square isomorphism is compatible with the projections to `V`. -/
theorem etaleSquareIso_hom_fst_fst (V : Y.Etale) :
    (etaleSquareIso j t jT tU hsq V).hom.left ≫ pullback.fst _ _ ≫ pullback.fst _ _ =
      pullback.fst _ _ ≫ pullback.fst _ _ := by
  change (((etaleBaseChangeComp jT t).inv.app V).left ≫
    ((eqToHom (congrArg etaleBaseChange hsq)).app V).left ≫
      ((etaleBaseChangeComp tU j).hom.app V).left) ≫ pullback.fst _ _ ≫ pullback.fst _ _ = _
  refine (Category.assoc _ _ _).trans ?_
  refine (whisker_eq _ ((Category.assoc _ _ _).trans
    (whisker_eq _ (closedPointBCSec_comp_hom_fst_fst tU j V)))).trans ?_
  refine (whisker_eq _ (closedPointBCSec_eqToHom_fst hsq V)).trans ?_
  exact closedPointBCSec_comp_inv_fst jT t V

/-- The formal mate identity: the base-change map after the unit of `t^* ⊣ t_*`
is the unit of `t_U^* ⊣ t_{U*}` followed by the composition square. -/
theorem etaleBaseChangeMap_unit (G : EtaleAb U) :
    (etaleInverseImageAdjunction t).unit.app ((etaleDirectImage j AddCommGrpCat.{u}).obj G) ≫
      (etaleDirectImage t AddCommGrpCat.{u}).map ((etaleBaseChangeMap j t jT tU hsq).app G) =
    (etaleDirectImage j AddCommGrpCat.{u}).map ((etaleInverseImageAdjunction tU).unit.app G) ≫
      (etaleDirectImageSquare j t jT tU hsq).app ((etaleInverseImage tU).obj G) :=
  (unit_mateEquiv_symm (etaleInverseImageAdjunction tU) (etaleInverseImageAdjunction t)
    (etaleDirectImageSquare j t jT tU hsq) G).symm

/-- The composition square of direct images on sections over `V` is restriction
along the canonical isomorphism of iterated base changes of `V`. -/
theorem etaleDirectImageSquare_app_sections (H : EtaleAb TU) (V : Y.Etale) :
    ((sheafToPresheaf _ _).map ((etaleDirectImageSquare j t jT tU hsq).app H)).app (op V) =
      H.obj.map (etaleSquareIso j t jT tU hsq V).hom.op :=
  rfl

/-- The base-change map on sections over `V`. -/
theorem etaleBaseChangeMap_sections (G : EtaleAb U) (V : Y.Etale) :
    ((sheafToPresheaf _ _).map ((etaleInverseImageAdjunction t).unit.app
        ((etaleDirectImage j AddCommGrpCat.{u}).obj G))).app (op V) ≫
      ((sheafToPresheaf _ _).map ((etaleBaseChangeMap j t jT tU hsq).app G)).app
        (op ((etaleBaseChange t).obj V)) =
    ((sheafToPresheaf _ _).map ((etaleInverseImageAdjunction tU).unit.app G)).app
        (op ((etaleBaseChange j).obj V)) ≫
      ((etaleInverseImage tU).obj G).obj.map (etaleSquareIso j t jT tU hsq V).hom.op := by
  have h := congrArg (fun φ => ((sheafToPresheaf _ _).map φ).app (op V))
    (etaleBaseChangeMap_unit j t jT tU hsq G)
  simp only [Functor.map_comp, NatTrans.comp_app] at h
  rw [etaleDirectImageSquare_app_sections] at h
  exact h

end

end ZInQ.Manuscript.RC.KatoSupport
