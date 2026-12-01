module

public import ZInQKernel.Contrib.OneProof.KatoEtaleGenericSpread
public import ZInQKernel.Contrib.OneProof.KatoEtaleGenericEqualize

/-! # The étale counit at the generic point is an isomorphism

Let `R` be a domain with fraction field `K` and `η : Spec K ⟶ Spec R` the generic point. For an
abelian sheaf `G` on the small étale site of `Spec K`, the counit `η^* η_* G ⟶ G` of the
inverse-image/direct-image adjunction is an isomorphism; equivalently `η_*` is fully faithful.

Proof. The geometric point `x̄ : Spec Kˢ ⟶ Spec K` is a conservative point, so it suffices to
check the stalk at `x̄`. Through the comparison of stalks for the inverse image, the stalk of the
counit is the canonical map of filtered colimits
`colim_{(W, w)} G(W ×_{Spec R} Spec K) ⟶ colim_{(V, y)} G(V)` induced by base change of étale
neighbourhoods. This functor on (cofiltered) categories of elements is initial: every étale
neighbourhood of `x̄` receives a map from a base-changed one (spreading out a finite separable
extension of `K` to a standard étale `R`-algebra, then correcting the point by a Galois
automorphism), and two maps from a base-changed neighbourhood that agree at the point agree
after shrinking the neighbourhood over `Spec R` (the agreement locus is open since the target
is unramified, and the generic fibre carries the subspace topology). -/

@[expose] public noncomputable section

universe u

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace ZInQ.Contrib.EtaleGenericStalk

open ZInQ.Manuscript.RC.KatoSupport ZInQ.Contrib.EtaleFieldGalois

local instance counitHasPullbacksAlong {X Y : Scheme.{u}} (f : X ⟶ Y) :
    MorphismProperty.HasPullbacksAlong (@Etale : MorphismProperty Scheme.{u}) f :=
  ⟨fun g _ => inferInstanceAs (HasPullback g f)⟩

local instance counitStableAlong {X Y : Scheme.{u}} (f : X ⟶ Y) :
    MorphismProperty.IsStableUnderBaseChangeAlong (@Etale : MorphismProperty Scheme.{u}) f where
  of_isPullback := MorphismProperty.IsStableUnderBaseChange.of_isPullback (P := @Etale)

section Conjugate

variable {C D : Type*} [Category* C] [Category* D] {L₁ L₂ : C ⥤ D} {R₁ R₂ : D ⥤ C}
  (adj₁ : L₁ ⊣ R₁) (adj₂ : L₂ ⊣ R₂)

/-- Precomposing with the conjugate of a transformation of right adjoints, in terms of
the adjunction bijections. -/
theorem conjugateEquiv_symm_app_comp (β : R₁ ⟶ R₂) (c : C) (d : D) (h : L₁.obj c ⟶ d) :
    ((conjugateEquiv adj₁ adj₂).symm β).app c ≫ h =
      (adj₂.homEquiv c d).symm (adj₁.homEquiv c d h ≫ β.app d) := by
  apply (adj₂.homEquiv c d).injective
  rw [Equiv.apply_symm_apply, Adjunction.homEquiv_unit, Adjunction.homEquiv_unit,
    Functor.map_comp, ← Category.assoc, ← unit_conjugateEquiv_symm, Category.assoc,
    Category.assoc, β.naturality]

end Conjugate

section Stalk

variable {X Y : Scheme.{u}} (f : X ⟶ Y) {Ω : Type u} [Field Ω] [IsSepClosed Ω]
  (s : Spec (.of Ω) ⟶ X)

/-- The point of the small étale site of `Y` obtained from the geometric point `s` of
`X` by base change of étale neighbourhoods. -/
abbrev comapPoint : Y.smallEtaleTopology.Point :=
  (Scheme.pointSmallEtale s).comap (etaleBaseChange f) (etaleBaseChange_coverPreserving f)

/-- Base change of étale neighbourhoods, on categories of elements of the fibers. -/
def elementsBaseChange :
    (etaleBaseChange f ⋙ (Scheme.pointSmallEtale s).fiber).Elements ⥤
      (Scheme.pointSmallEtale s).fiber.Elements where
  obj x := (Scheme.pointSmallEtale s).fiber.elementsMk ((etaleBaseChange f).obj x.1) x.2
  map {x y} g := ⟨(etaleBaseChange f).map g.1, g.2⟩

/-- The stalk at `s` of the counit, precomposed with the comparison of stalks,
sends the germ of a section over `W ×_Y X` at the base-changed point to the germ at `s`. -/
theorem toPresheafFiber_comap_counit (G : Sheaf X.smallEtaleTopology AddCommGrpCat.{u})
    (W : Y.Etale) (w : (comapPoint f s).fiber.obj W) :
    (comapPoint f s).toPresheafFiber W w ((etaleDirectImage f AddCommGrpCat.{u}).obj G).obj ≫
      ((Scheme.pointSmallEtale s).sheafFiberComapIso (etaleBaseChange f)
        (etaleBaseChange_coverPreserving f) AddCommGrpCat.{u}).hom.app
          ((etaleDirectImage f AddCommGrpCat.{u}).obj G) ≫
      (Scheme.pointSmallEtale s).sheafFiber.map ((etaleInverseImageAdjunction f).counit.app G) =
    (Scheme.pointSmallEtale s).toPresheafFiber ((etaleBaseChange f).obj W) w G.obj := by
  let Φ := Scheme.pointSmallEtale s
  let adjΦ := Φ.skyscraperSheafAdjunction (A := AddCommGrpCat.{u})
  let adj := etaleInverseImageAdjunction f
  let D := etaleDirectImage f AddCommGrpCat.{u}
  have key : ((Scheme.pointSmallEtale s).sheafFiberComapIso (etaleBaseChange f)
        (etaleBaseChange_coverPreserving f) AddCommGrpCat.{u}).hom.app (D.obj G) ≫
        Φ.sheafFiber.map (adj.counit.app G) =
      ((comapPoint f s).skyscraperSheafAdjunction.homEquiv _ _).symm
        (D.map (adjΦ.unit.app G)) := by
    refine (conjugateEquiv_symm_app_comp (adj.comp adjΦ)
      (comapPoint f s).skyscraperSheafAdjunction _ _ _ _).trans ?_
    congr 1
    rw [Adjunction.comp_homEquiv]
    change adj.homEquiv _ _ (adjΦ.homEquiv _ _ (Φ.sheafFiber.map (adj.counit.app G))) ≫ 𝟙 _ = _
    rw [Category.comp_id, Adjunction.homEquiv_unit adjΦ, adjΦ.unit_naturality,
      adj.homEquiv_naturality_right, Adjunction.homEquiv_unit adj,
      adj.right_triangle_components, Category.id_comp]
    rfl
  refine (congrArg (fun k => (comapPoint f s).toPresheafFiber W w (D.obj G).obj ≫ k) key).trans ?_
  erw [GrothendieckTopology.Point.skyscraperSheafAdjunction_homEquiv_symm_apply]
  refine ((comapPoint f s).toPresheafFiber_skyscraperPresheafHomEquiv_symm
    (P := (D.obj G).obj) (M := Φ.sheafFiber.obj G) (D.map (adjΦ.unit.app G)).hom W w).trans ?_
  change (adjΦ.unit.app G).hom.app (Opposite.op ((etaleBaseChange f).obj W)) ≫ Pi.π _ w = _
  rw [← adjΦ.homEquiv_id]
  erw [GrothendieckTopology.Point.skyscraperSheafAdjunction_homEquiv_apply_hom]
  exact (Φ.skyscraperPresheafHomEquiv_app_π (𝟙 (Φ.presheafFiber.obj G.obj))
    ((etaleBaseChange f).obj W) w).trans (Category.comp_id _)

instance elementsBaseChange_hasColimitsOfShape :
    HasColimitsOfShape (etaleBaseChange f ⋙ (Scheme.pointSmallEtale s).fiber).Elementsᵒᵖ
      AddCommGrpCat.{u} :=
  inferInstanceAs (HasColimitsOfShape (comapPoint f s).fiber.Elementsᵒᵖ AddCommGrpCat.{u})

/-- The stalk of the counit at `s`, after the comparison of stalks, is the canonical map of
colimits induced by base change of étale neighbourhoods. -/
theorem comap_counit_eq_pre (G : Sheaf X.smallEtaleTopology AddCommGrpCat.{u}) :
    ((Scheme.pointSmallEtale s).sheafFiberComapIso (etaleBaseChange f)
        (etaleBaseChange_coverPreserving f) AddCommGrpCat.{u}).hom.app
          ((etaleDirectImage f AddCommGrpCat.{u}).obj G) ≫
      (Scheme.pointSmallEtale s).sheafFiber.map ((etaleInverseImageAdjunction f).counit.app G) =
    colimit.pre ((Functor.Elements.π (Scheme.pointSmallEtale s).fiber).op ⋙ G.obj)
      (elementsBaseChange f s).op := by
  apply GrothendieckTopology.Point.presheafFiber_hom_ext (comapPoint f s)
  intro W w
  refine (toPresheafFiber_comap_counit f s G W w).trans ?_
  exact (colimit.ι_pre ((Functor.Elements.π (Scheme.pointSmallEtale s).fiber).op ⋙ G.obj)
    (elementsBaseChange f s).op (Opposite.op ((comapPoint f s).fiber.elementsMk W w))).symm

/-- If base change of étale neighbourhoods is initial on categories of elements, the
stalk at `s` of the counit of the inverse-image/direct-image adjunction is an isomorphism. -/
theorem isIso_sheafFiber_counit [(elementsBaseChange f s).Initial]
    (G : Sheaf X.smallEtaleTopology AddCommGrpCat.{u}) :
    IsIso ((Scheme.pointSmallEtale s).sheafFiber.map
      ((etaleInverseImageAdjunction f).counit.app G)) := by
  have h := comap_counit_eq_pre f s G
  have : IsIso (((Scheme.pointSmallEtale s).sheafFiberComapIso (etaleBaseChange f)
        (etaleBaseChange_coverPreserving f) AddCommGrpCat.{u}).hom.app
          ((etaleDirectImage f AddCommGrpCat.{u}).obj G) ≫
      (Scheme.pointSmallEtale s).sheafFiber.map
        ((etaleInverseImageAdjunction f).counit.app G)) := by
    rw [h]
    exact Functor.Final.colimit_pre_isIso (F := (elementsBaseChange f s).op)
      (G := (Functor.Elements.π (Scheme.pointSmallEtale s).fiber).op ⋙ G.obj)
  exact IsIso.of_isIso_comp_left (((Scheme.pointSmallEtale s).sheafFiberComapIso
    (etaleBaseChange f) (etaleBaseChange_coverPreserving f) AddCommGrpCat.{u}).hom.app
      ((etaleDirectImage f AddCommGrpCat.{u}).obj G)) _

end Stalk

section Generic

variable (R : Type u) [CommRing R] [IsDomain R] (K : Type u) [Field K]
  [Algebra R K] [IsFractionRing R K] (Ω : Type u) [Field Ω] [Algebra K Ω] [IsSepClosed Ω]
  [Algebra.IsSeparable K Ω]

instance genericElements_isCofiltered :
    IsCofiltered (etaleBaseChange (Spec.map (CommRingCat.ofHom (algebraMap R K))) ⋙
      (point K Ω).fiber).Elements :=
  inferInstanceAs (IsCofiltered
    (comapPoint (Spec.map (CommRingCat.ofHom (algebraMap R K))) (geomPt K Ω)).fiber.Elements)

/-- Spreading out: every étale neighbourhood of the geometric point of `Spec K` receives a
map from the generic fibre of an étale neighbourhood over `Spec R`. -/
theorem generic_exists_hom
    (d : (point K Ω).fiber.Elements) :
    ∃ c, Nonempty ((elementsBaseChange (Spec.map (CommRingCat.ofHom (algebraMap R K)))
      (geomPt K Ω)).obj c ⟶ d) := by
  obtain ⟨E, _, f', hf'⟩ := exists_factor_basePt d.1 d.2
  obtain ⟨W, g₀, hg₀, ⟨x⟩⟩ := exists_etale_spread R K E
  let u := etaleBaseChange (Spec.map (CommRingCat.ofHom (algebraMap R K)))
  let g : u.obj W ⟶ specE E := MorphismProperty.Over.homMk g₀ hg₀
  have : Etale (u.obj W).hom := (u.obj W).prop
  obtain ⟨l, hl, -⟩ := Scheme.exists_fac_of_etale_of_isSepClosed (u.obj W).hom (geomPt K Ω) x
    (Subsingleton.elim (α := Spec (CommRingCat.of K)) _ _)
  let w₀ : Fib K Ω (u.obj W) := Over.homMk l hl
  obtain ⟨σ, hσ⟩ := exists_galOver_comp_basePt E ((point K Ω).fiber.map g w₀)
  let w : Fib K Ω (u.obj W) := galOver σ⁻¹ ≫ w₀
  have hw : (point K Ω).fiber.map g w = basePt E := by
    change galOver σ⁻¹ ≫ ((point K Ω).fiber.map g w₀) = basePt E
    rw [← hσ, ← Category.assoc, ← galOver_mul, inv_mul_cancel, galOver_one, Category.id_comp]
  refine ⟨(u ⋙ (point K Ω).fiber).elementsMk W w, ⟨⟨g ≫ f', ?_⟩⟩⟩
  change (point K Ω).fiber.map f' ((point K Ω).fiber.map g w) = d.2
  exact (congrArg ((point K Ω).fiber.map f') hw).trans hf'

omit [Algebra.IsSeparable K Ω] in
/-- Equalisation: two maps from a base-changed neighbourhood agreeing at the geometric point
agree after shrinking the neighbourhood over `Spec R`. -/
theorem generic_exists_equalize {d : (point K Ω).fiber.Elements}
    {c : (etaleBaseChange (Spec.map (CommRingCat.ofHom (algebraMap R K))) ⋙
      (point K Ω).fiber).Elements}
    (a a' : (elementsBaseChange (Spec.map (CommRingCat.ofHom (algebraMap R K)))
      (geomPt K Ω)).obj c ⟶ d) :
    ∃ (c' : _) (t : c' ⟶ c),
      (elementsBaseChange (Spec.map (CommRingCat.ofHom (algebraMap R K))) (geomPt K Ω)).map t ≫ a =
      (elementsBaseChange (Spec.map (CommRingCat.ofHom (algebraMap R K))) (geomPt K Ω)).map t ≫ a' := by
  have h : (c.2 : Fib K Ω _) ≫ (Scheme.Etale.forget (Spec (CommRingCat.of K))).map a.hom =
      c.2 ≫ (Scheme.Etale.forget (Spec (CommRingCat.of K))).map a'.hom :=
    a.2.trans a'.2.symm
  obtain ⟨W', t, w', hw', heq⟩ := exists_etale_equalize R K Ω a.hom a'.hom c.2 h
  refine ⟨(etaleBaseChange (Spec.map (CommRingCat.ofHom (algebraMap R K))) ⋙
      (point K Ω).fiber).elementsMk W' w', ⟨t, hw'⟩, ?_⟩
  apply Functor.Elements.hom_ext
  exact heq

instance genericElementsBaseChange_initial :
    (elementsBaseChange (Spec.map (CommRingCat.ofHom (algebraMap R K))) (geomPt K Ω)).Initial :=
  Functor.initial_of_exists_of_isCofiltered _ (generic_exists_hom R K Ω)
    (fun a a' => generic_exists_equalize R K Ω a a')

end Generic

/-- For the generic point `η : Spec K ⟶ Spec R` of a domain `R` with fraction field `K`, the
counit `η^* η_* G ⟶ G` of the étale inverse-image/direct-image adjunction is an isomorphism. -/
theorem etaleGenericCounit_isIso (R : Type u) [CommRing R] [IsDomain R] (K : Type u) [Field K]
    [Algebra R K] [IsFractionRing R K]
    (G : Sheaf (Spec (CommRingCat.of K)).smallEtaleTopology AddCommGrpCat.{u}) :
    IsIso ((ZInQ.Manuscript.RC.KatoSupport.etaleInverseImageAdjunction
      (Spec.map (CommRingCat.ofHom (algebraMap R K)))).counit.app G) :=
  point_reflects_iso (Ω := SeparableClosure K) _
    (isIso_sheafFiber_counit (Spec.map (CommRingCat.ofHom (algebraMap R K)))
      (geomPt K (SeparableClosure K)) G)

/-- Hence the étale direct image along the generic point is fully faithful:
`η_* ⋙ η^*` is isomorphic to the identity through the counit. -/
def etaleGenericCounitIso (R : Type u) [CommRing R] [IsDomain R] (K : Type u) [Field K]
    [Algebra R K] [IsFractionRing R K] :
    etaleDirectImage (Spec.map (CommRingCat.ofHom (algebraMap R K))) AddCommGrpCat.{u} ⋙
      etaleInverseImage (Spec.map (CommRingCat.ofHom (algebraMap R K))) ≅
      𝟭 (Sheaf (Spec (CommRingCat.of K)).smallEtaleTopology AddCommGrpCat.{u}) :=
  haveI : IsIso (etaleInverseImageAdjunction
      (Spec.map (CommRingCat.ofHom (algebraMap R K)))).counit :=
    @NatIso.isIso_of_isIso_app _ _ _ _ _ _ _ (etaleGenericCounit_isIso R K)
  asIso (etaleInverseImageAdjunction (Spec.map (CommRingCat.ofHom (algebraMap R K)))).counit

end ZInQ.Contrib.EtaleGenericStalk
