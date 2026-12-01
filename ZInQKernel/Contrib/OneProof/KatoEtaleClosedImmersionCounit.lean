module

public import ZInQKernel.Contrib.OneProof.KatoEtaleClosedBaseChangeFormal

/-! Counit of the closed direct image, categorical part

For a morphism of schemes `f : X ⟶ Y`, the counit `f^* f_* G ⟶ G` is an
isomorphism as soon as `f_*` is bijective on morphisms into the skyscraper sheaves
at the geometric points `etaleResiduePoint X x` (checked on stalks, by Yoneda and the
skyscraper adjunction; no description of `f^*` on stalks is used).

For a geometric point `s` of `X`, the stalk of `f_* P` at the comap point
`(pointSmallEtale s).comap (etaleBaseChange f)` maps canonically to the stalk of `P`
at `s` (`etaleComapStalkMap`); if the functor of elements
`(etaleBaseChange f ⋙ fiber).Elements ⥤ fiber.Elements` is initial this map is an
isomorphism, and then `f_*` is bijective on morphisms into the skyscraper sheaves at `s`.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Functor CategoryTheory.Limits Opposite

namespace ZInQ.Manuscript.RC.KatoSupport

universe u

/-- The counit of `f^* ⊣ f_*` at `G` is an isomorphism once `f_*` is bijective on
morphisms from `G` into the skyscraper sheaves at the points `etaleResiduePoint X x`. -/
theorem etaleCounit_isIso_of_skyscraper {X Y : Scheme.{u}} (f : X ⟶ Y) (G : EtaleAb X)
    (h : ∀ (x : X) (M : AddCommGrpCat.{u}), Function.Bijective
      (fun φ : G ⟶ (Scheme.pointSmallEtale (etaleResiduePoint X x)).skyscraperSheaf M =>
        (etaleDirectImage f AddCommGrpCat.{u}).map φ)) :
    IsIso ((etaleInverseImageAdjunction f).counit.app G) := by
  rw [((Scheme.isConservativeFamilyOfPoints_pointSmallEtale' X).jointlyReflectIsomorphisms
    AddCommGrpCat.{u}).isIso_iff]
  rintro ⟨Φ, ⟨x⟩⟩
  let Ψ := Scheme.pointSmallEtale (etaleResiduePoint X x)
  change IsIso (Ψ.sheafFiber.map ((etaleInverseImageAdjunction f).counit.app G))
  apply isIso_of_coyoneda_map_bijective
  intro M
  let adjF := etaleInverseImageAdjunction f
  let A := Ψ.skyscraperSheafAdjunction (A := AddCommGrpCat.{u})
  let ε := adjF.counit.app G
  have key : (fun u : Ψ.sheafFiber.obj G ⟶ M => Ψ.sheafFiber.map ε ≫ u) =
      (A.homEquiv _ M).symm ∘ (adjF.homEquiv _ _).symm ∘
        (fun φ => (etaleDirectImage f AddCommGrpCat.{u}).map φ) ∘ (A.homEquiv G M) := by
    funext u
    simp only [Function.comp_apply]
    apply (A.homEquiv _ M).injective
    erw [Equiv.apply_symm_apply, A.homEquiv_naturality_left]
    apply (adjF.homEquiv _ _).injective
    erw [Equiv.apply_symm_apply]
    rw [Adjunction.homEquiv_unit, CategoryTheory.Functor.map_comp,
      ← Category.assoc, adjF.right_triangle_components, Category.id_comp]
    rfl
  change Function.Bijective (fun u : Ψ.sheafFiber.obj G ⟶ M => Ψ.sheafFiber.map ε ≫ u)
  rw [key]
  exact (Equiv.bijective _).comp ((Equiv.bijective _).comp ((h x M).comp (Equiv.bijective _)))

section Comap

variable {X Y : Scheme.{u}} (f : X ⟶ Y) {Ω : Type u} [Field Ω] [IsSepClosed Ω]
  (s : Spec (.of Ω) ⟶ X)

/-- The point of the small étale site of `Y` obtained from a geometric point of `X`
by precomposing its fiber functor with base change along `f`. -/
abbrev etaleComapPoint : Y.smallEtaleTopology.Point :=
  (Scheme.pointSmallEtale s).comap (etaleBaseChange f) (etaleBaseChange_coverPreserving f)

/-- The functor of elements induced by base change along `f`. -/
abbrev etaleComapElements :
    (etaleBaseChange f ⋙ (Scheme.pointSmallEtale s).fiber).Elements ⥤
      (Scheme.pointSmallEtale s).fiber.Elements :=
  Functor.Elements.precomp (etaleBaseChange f) (Scheme.pointSmallEtale s).fiber

/-- The canonical map from the stalk of `f_* P` at the comap point to the stalk of `P`
at `s`. -/
def etaleComapStalkMap (P : X.Etaleᵒᵖ ⥤ AddCommGrpCat.{u}) :
    (etaleComapPoint f s).presheafFiber.obj ((etaleBaseChange f).op ⋙ P) ⟶
      (Scheme.pointSmallEtale s).presheafFiber.obj P :=
  (etaleComapPoint f s).presheafFiberDesc
    (fun V v => (Scheme.pointSmallEtale s).toPresheafFiber ((etaleBaseChange f).obj V) v P)
    (fun _ _ g v => (Scheme.pointSmallEtale s).toPresheafFiber_w ((etaleBaseChange f).map g) v P)

@[reassoc (attr := simp)]
theorem toPresheafFiber_etaleComapStalkMap (P : X.Etaleᵒᵖ ⥤ AddCommGrpCat.{u}) (V : Y.Etale)
    (v : (etaleComapPoint f s).fiber.obj V) :
    (etaleComapPoint f s).toPresheafFiber V v ((etaleBaseChange f).op ⋙ P) ≫
        etaleComapStalkMap f s P =
      (Scheme.pointSmallEtale s).toPresheafFiber ((etaleBaseChange f).obj V) v P :=
  (etaleComapPoint f s).toPresheafFiber_presheafFiberDesc _ _ V v

/-- If the functor of elements is initial, the canonical stalk map is an isomorphism. -/
theorem etaleComapStalkMap_isIso [(etaleComapElements f s).Initial]
    (P : X.Etaleᵒᵖ ⥤ AddCommGrpCat.{u}) : IsIso (etaleComapStalkMap f s P) := by
  have e : etaleComapStalkMap f s P =
      colimit.pre ((Functor.Elements.π (Scheme.pointSmallEtale s).fiber).op ⋙ P)
        (etaleComapElements f s).op := by
    apply (etaleComapPoint f s).presheafFiber_hom_ext
    intro V v
    rw [toPresheafFiber_etaleComapStalkMap]
    exact (colimit.ι_pre ((Functor.Elements.π (Scheme.pointSmallEtale s).fiber).op ⋙ P)
      (etaleComapElements f s).op (op (Functor.elementsMk _ V v))).symm
  rw [e]
  have := Functor.final_op_of_initial (etaleComapElements f s)
  exact Functor.Final.colimit_pre_isIso _

/-- Direct image of a morphism into a skyscraper sheaf, in terms of the canonical
stalk map. -/
theorem etaleDirectImage_map_skyscraper (G : EtaleAb X) (M : AddCommGrpCat.{u})
    (g : (Scheme.pointSmallEtale s).presheafFiber.obj G.obj ⟶ M) :
    ((etaleDirectImage f AddCommGrpCat.{u}).map
        ((Scheme.pointSmallEtale s).skyscraperSheafAdjunction.homEquiv G M g)).hom =
      (etaleComapPoint f s).skyscraperPresheafHomEquiv
        (etaleComapStalkMap f s G.obj ≫ g) := by
  refine NatTrans.ext (funext fun V => Pi.hom_ext _ _ fun v => ?_)
  have hg := (Scheme.pointSmallEtale s).skyscraperSheafAdjunction_homEquiv_apply_hom (F := G) g
  change (((Scheme.pointSmallEtale s).skyscraperSheafAdjunction.homEquiv G M g).hom.app
      (op ((etaleBaseChange f).obj V.unop))) ≫ Pi.π _ v = _
  erw [hg, GrothendieckTopology.Point.skyscraperPresheafHomEquiv_app_π,
    GrothendieckTopology.Point.skyscraperPresheafHomEquiv_app_π,
    toPresheafFiber_etaleComapStalkMap_assoc]
  rfl

/-- If the functor of elements is initial, `f_*` is bijective on morphisms into the
skyscraper sheaves at `s`. -/
theorem etaleDirectImage_skyscraper_bijective [(etaleComapElements f s).Initial]
    (G : EtaleAb X) (M : AddCommGrpCat.{u}) :
    Function.Bijective
      (fun φ : G ⟶ (Scheme.pointSmallEtale s).skyscraperSheaf M =>
        (etaleDirectImage f AddCommGrpCat.{u}).map φ) := by
  let A := (Scheme.pointSmallEtale s).skyscraperSheafAdjunction (A := AddCommGrpCat.{u})
  let A' := (etaleComapPoint f s).skyscraperSheafAdjunction (A := AddCommGrpCat.{u})
  let κ := etaleComapStalkMap f s G.obj
  have hκ : IsIso κ := etaleComapStalkMap_isIso f s G.obj
  have hk : ∀ g, (etaleDirectImage f AddCommGrpCat.{u}).map (A.homEquiv G M g) =
      A'.homEquiv ((etaleDirectImage f AddCommGrpCat.{u}).obj G) M (κ ≫ g) := by
    intro g
    apply (sheafToPresheaf _ _).map_injective
    change ((etaleDirectImage f AddCommGrpCat.{u}).map (A.homEquiv G M g)).hom =
      ((A'.homEquiv ((etaleDirectImage f AddCommGrpCat.{u}).obj G) M) (κ ≫ g)).hom
    erw [etaleDirectImage_map_skyscraper]
    exact ((etaleComapPoint f s).skyscraperSheafAdjunction_homEquiv_apply_hom
      (F := (etaleDirectImage f AddCommGrpCat.{u}).obj G) (κ ≫ g)).symm
  refine ⟨fun φ₁ φ₂ h => ?_, fun ψ => ?_⟩
  · obtain ⟨g₁, rfl⟩ := (A.homEquiv G M).surjective φ₁
    obtain ⟨g₂, rfl⟩ := (A.homEquiv G M).surjective φ₂
    have h' : A'.homEquiv ((etaleDirectImage f AddCommGrpCat.{u}).obj G) M (κ ≫ g₁) =
        A'.homEquiv ((etaleDirectImage f AddCommGrpCat.{u}).obj G) M (κ ≫ g₂) :=
      (hk g₁).symm.trans (h.trans (hk g₂))
    rw [(A'.homEquiv _ M).injective h' |> (cancel_epi κ).mp]
  · obtain ⟨b, rfl⟩ := (A'.homEquiv ((etaleDirectImage f AddCommGrpCat.{u}).obj G) M).surjective ψ
    let κi : (Scheme.pointSmallEtale s).presheafFiber.obj G.obj ⟶
        (etaleComapPoint f s).presheafFiber.obj ((etaleBaseChange f).op ⋙ G.obj) :=
      @CategoryTheory.inv _ _ _ _ κ hκ
    have hκi : κ ≫ κi = 𝟙 _ := @IsIso.hom_inv_id _ _ _ _ κ hκ
    refine ⟨A.homEquiv G M (κi ≫ b), ?_⟩
    refine (hk (κi ≫ b)).trans ?_
    exact congrArg _ ((Category.assoc _ _ _).symm.trans
      ((congrArg (fun k => k ≫ b) hκi).trans (Category.id_comp b)))

end Comap

/-- Counit of a direct image whose functors of elements at all residue points are
initial: it is an isomorphism. -/
theorem etaleCounit_isIso_of_initial {X Y : Scheme.{u}} (f : X ⟶ Y)
    (hinit : ∀ x : X, (etaleComapElements f (etaleResiduePoint X x)).Initial) (G : EtaleAb X) :
    IsIso ((etaleInverseImageAdjunction f).counit.app G) := by
  apply etaleCounit_isIso_of_skyscraper
  intro x M
  have := hinit x
  exact etaleDirectImage_skyscraper_bijective f (etaleResiduePoint X x) G M

end ZInQ.Manuscript.RC.KatoSupport
