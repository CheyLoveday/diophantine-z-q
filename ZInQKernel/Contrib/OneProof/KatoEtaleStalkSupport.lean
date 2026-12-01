module

public import ZInQKernel.Contrib.OneProof.KatoEtaleOpenSupport
public import Mathlib.AlgebraicGeometry.Sites.EtalePoint
public import Mathlib.Algebra.Homology.DerivedCategory.HomologySequence

/-! Geometric stalks over the full-support open. At every geometric point
of the open, the cohomology sheaves of the actual localization cofiber and
the closed direct image have zero stalk. -/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated Opposite

namespace ZInQ.Manuscript.RC.KatoSupport

universe u

local instance etaleStalkSupportDerivedCategory (X : Scheme.{u}) :
    HasDerivedCategory.{u + 1} (EtaleAb X) :=
  HasDerivedCategory.standard _

/-- The projection from the restricted neighborhood `X ×_Y U`, viewed over `Y`,
to the original étale neighborhood `X`. -/
def etaleRestrictNeighborhood {U Y : Scheme.{u}} (j : U ⟶ Y) [Etale j] (X : Y.Etale) :
    (etalePostcompose j).obj ((etaleBaseChange j).obj X) ⟶ X :=
  MorphismProperty.Over.homMk (pullback.fst X.hom j) (by
    change pullback.fst X.hom j ≫ X.hom = pullback.snd X.hom j ≫ j
    exact pullback.condition) trivial

/-- A presheaf that vanishes on every étale neighborhood coming from `U` has
zero fiber at every geometric point of `U`: each neighborhood of the point
is refined by its restriction to `U`. -/
theorem pointSmallEtale_presheafFiber_isZero {U Y : Scheme.{u}} (j : U ⟶ Y) [Etale j]
    {Ω : Type u} [Field Ω] [IsSepClosed Ω] (s : Spec (.of Ω) ⟶ U)
    (P : Y.Etaleᵒᵖ ⥤ AddCommGrpCat.{u})
    (hP : ∀ W : U.Etale, IsZero (P.obj (op ((etalePostcompose j).obj W)))) :
    IsZero ((Scheme.pointSmallEtale (s ≫ j)).presheafFiber.obj P) := by
  let Φ := Scheme.pointSmallEtale (s ≫ j)
  rw [IsZero.iff_id_eq_zero]
  refine Φ.presheafFiber_hom_ext (fun X x => ?_)
  rw [Category.comp_id, comp_zero]
  let W := (etaleBaseChange j).obj X
  let f := etaleRestrictNeighborhood j X
  have hw : x.left ≫ X.hom = s ≫ j := Over.w x
  let x' : Φ.fiber.obj ((etalePostcompose j).obj W) :=
    Over.homMk (pullback.lift x.left s hw) (by
      change pullback.lift x.left s hw ≫ pullback.snd X.hom j ≫ j = s ≫ j
      exact pullback.lift_snd_assoc _ _ hw j)
  have hx : Φ.fiber.map f x' = x := by
    apply Over.OverMorphism.ext
    change pullback.lift x.left s hw ≫ pullback.fst X.hom j = x.left
    exact pullback.lift_fst _ _ _
  rw [← hx, ← Φ.toPresheafFiber_w f x' P, (hP W).eq_of_tgt (P.map f.op) 0, zero_comp]

/-- Sheaf form: if the restriction of `G` to `U` is zero, so is every stalk
of `G` at a geometric point of `U`. -/
theorem pointSmallEtale_sheafFiber_isZero {U Y : Scheme.{u}} (j : U ⟶ Y) [Etale j]
    {Ω : Type u} [Field Ω] [IsSepClosed Ω] (s : Spec (.of Ω) ⟶ U) (G : EtaleAb Y)
    (hG : IsZero ((etaleOrdinaryRestriction j AddCommGrpCat.{u}).obj G)) :
    IsZero ((Scheme.pointSmallEtale (s ≫ j)).sheafFiber.obj G) := by
  change IsZero ((Scheme.pointSmallEtale (s ≫ j)).presheafFiber.obj G.obj)
  apply pointSmallEtale_presheafFiber_isZero j s G.obj
  intro W
  have h0 := congrArg (fun φ : (etaleOrdinaryRestriction j AddCommGrpCat.{u}).obj G ⟶ _ =>
    φ.hom.app (op W)) (hG.eq_of_src (𝟙 _) 0)
  exact (IsZero.iff_id_eq_zero _).mpr h0

/-- An exact restriction functor detects vanishing of cohomology sheaves:
if a bounded-below complex restricts to zero, so does each cohomology sheaf. -/
theorem etaleOrdinaryRestriction_homology_isZero {X Y : Scheme.{u}} (j : X ⟶ Y)
    [IsOpenImmersion j] {B : DerivedCategory.Plus (EtaleAb Y)}
    (hB : IsZero ((etaleRestrictDerived j).obj B)) (q : ℤ) :
    IsZero ((etaleOrdinaryRestriction j AddCommGrpCat.{u}).obj
      ((DerivedCategory.homologyFunctor (EtaleAb Y) q).obj (DerivedCategory.Plus.ι.obj B))) := by
  let P := etaleOrdinaryRestriction j AddCommGrpCat.{u}
  let K := DerivedCategory.Q.objPreimage (DerivedCategory.Plus.ι.obj B)
  let e : DerivedCategory.Q.obj K ≅ DerivedCategory.Plus.ι.obj B :=
    DerivedCategory.Q.objObjPreimageIso _
  have h1 : IsZero (P.mapDerivedCategory.obj (DerivedCategory.Q.obj K)) :=
    hB.of_iso (P.mapDerivedCategory.mapIso e)
  have h2 : IsZero (DerivedCategory.Q.obj ((P.mapHomologicalComplex _).obj K)) :=
    h1.of_iso (P.mapDerivedCategoryFactors.app K).symm
  have h3 : IsZero (((P.mapHomologicalComplex _).obj K).homology q) :=
    ((DerivedCategory.homologyFunctor _ q).map_isZero h2).of_iso
      ((DerivedCategory.homologyFunctorFactors _ q).app _).symm
  have h4 : IsZero (P.obj (K.homology q)) :=
    h3.of_iso ((K.sc q).mapHomologyIso P).symm
  exact h4.of_iso (P.mapIso ((DerivedCategory.homologyFunctor _ q).mapIso e.symm ≪≫
    (DerivedCategory.homologyFunctorFactors _ q).app K))

/-- The cohomology sheaves of the actual localization cofiber have zero
stalk at every geometric point of the open. -/
theorem etaleLocalizationCofiber_homology_stalk_zero {X Y : Scheme.{u}} (j : X ⟶ Y)
    [IsOpenImmersion j] (F : EtaleAb X) {B : DerivedCategory.Plus (EtaleAb Y)}
    (g : _ ⟶ B) (h : B ⟶ _)
    (hT : Triangle.mk (etaleLocalizationArrow j F) g h ∈ distTriang _)
    {Ω : Type u} [Field Ω] [IsSepClosed Ω] (s : Spec (.of Ω) ⟶ X) (q : ℤ) :
    IsZero ((Scheme.pointSmallEtale (s ≫ j)).sheafFiber.obj
      ((DerivedCategory.homologyFunctor (EtaleAb Y) q).obj (DerivedCategory.Plus.ι.obj B))) :=
  pointSmallEtale_sheafFiber_isZero j s _
    (etaleOrdinaryRestriction_homology_isZero j (etaleLocalizationCofiber_zero_on_open j F g h hT) q)

open NumberField in
/-- K16 specialization for `Spec 𝓞_K[1/(2M)] ⊆ Spec 𝓞_K[1/2]`. -/
theorem katoFullLocalizationCofiber_homology_stalk_zero (K : Type u) [Field K] (M : ℕ)
    (F : EtaleAb (Spec (CommRingCat.of (Localization.Away ((2 : 𝓞 K) * (M : 𝓞 K))))))
    {B : DerivedCategory.Plus
      (EtaleAb (Spec (CommRingCat.of (Localization.Away (2 : 𝓞 K)))))}
    (g : _ ⟶ B) (h : B ⟶ _)
    (hT : Triangle.mk (katoFullLocalizationArrow K M F) g h ∈ distTriang _)
    {Ω : Type u} [Field Ω] [IsSepClosed Ω]
    (s : Spec (.of Ω) ⟶ Spec (CommRingCat.of (Localization.Away ((2 : 𝓞 K) * (M : 𝓞 K)))))
    (q : ℤ) :
    IsZero ((Scheme.pointSmallEtale (s ≫ katoFullOpen K M)).sheafFiber.obj
      ((DerivedCategory.homologyFunctor _ q).obj (DerivedCategory.Plus.ι.obj B))) :=
  etaleLocalizationCofiber_homology_stalk_zero (katoFullOpen K M) F g h hT s q

open NumberField in
/-- The closed direct image has zero stalk at every geometric point of the
full-support open. -/
theorem katoOddDirectImage_stalk_zero_on_fullOpen (K : Type u) [Field K] [NumberField K]
    (M : ℕ) [NeZero M] (F : EtaleAb (Spec (CommRingCat.of (𝓞 K ⧸ oddClosedIdeal K M))))
    {Ω : Type u} [Field Ω] [IsSepClosed Ω]
    (s : Spec (.of Ω) ⟶ Spec (CommRingCat.of (Localization.Away ((2 : 𝓞 K) * (M : 𝓞 K))))) :
    IsZero ((Scheme.pointSmallEtale (s ≫ katoFullOpen K M)).sheafFiber.obj
      ((katoOddDirectImage K M).obj F)) :=
  pointSmallEtale_sheafFiber_isZero _ s _ (katoOddDirectImage_zero_on_fullOpen K M F)

/-- The geometric point at `y` given by a separable closure of its residue
field; these are the points of Mathlib's conservative family. -/
abbrev etaleResiduePoint (S : Scheme.{u}) (y : S) :
    Spec (.of (SeparableClosure (S.residueField y))) ⟶ S :=
  (Scheme.SpecToEquivOfField (SeparableClosure (S.residueField y)) _).2
    ⟨y, CommRingCat.ofHom (algebraMap (S.residueField y) _)⟩

theorem etaleResiduePoint_apply (S : Scheme.{u}) (y : S)
    (t : Spec (.of (SeparableClosure (S.residueField y)))) : etaleResiduePoint S y t = y := by
  obtain rfl := Subsingleton.elim t default
  simp [etaleResiduePoint, Scheme.SpecToEquivOfField]

/-- Stalk recognition across the open and its complement: for sheaves whose
restrictions to `U` vanish, a map is an isomorphism as soon as it is one on
the stalks at the points outside `U`. -/
theorem etale_isIso_of_restriction_zero {U Y : Scheme.{u}} (j : U ⟶ Y) [IsOpenImmersion j]
    {G G' : EtaleAb Y} (φ : G ⟶ G')
    (hG : IsZero ((etaleOrdinaryRestriction j AddCommGrpCat.{u}).obj G))
    (hG' : IsZero ((etaleOrdinaryRestriction j AddCommGrpCat.{u}).obj G'))
    (hφ : ∀ y : Y, y ∉ Set.range j →
      IsIso ((Scheme.pointSmallEtale (etaleResiduePoint Y y)).sheafFiber.map φ)) :
    IsIso φ := by
  rw [((Scheme.isConservativeFamilyOfPoints_pointSmallEtale' Y).jointlyReflectIsomorphisms
    AddCommGrpCat.{u}).isIso_iff]
  rintro ⟨Φ, ⟨y⟩⟩
  by_cases hy : y ∈ Set.range j
  · have hs : Set.range (etaleResiduePoint Y y) ⊆ Set.range j := by
      rintro _ ⟨t, rfl⟩
      rwa [etaleResiduePoint_apply]
    change IsIso ((Scheme.pointSmallEtale (etaleResiduePoint Y y)).sheafFiber.map φ)
    rw [← IsOpenImmersion.lift_fac j (etaleResiduePoint Y y) hs]
    exact (pointSmallEtale_sheafFiber_isZero j _ G hG).isIso
      (pointSmallEtale_sheafFiber_isZero j _ G' hG') _
  · exact hφ y hy

/-- Derived form: a map between bounded-below complexes whose cohomology
sheaves restrict to zero on `U` is an isomorphism once all its cohomology maps
are isomorphisms on the stalks at the points outside `U`. -/
theorem etaleDerived_isIso_of_restriction_zero {U Y : Scheme.{u}} (j : U ⟶ Y) [IsOpenImmersion j]
    {T T' : DerivedCategory (EtaleAb Y)} (ψ : T ⟶ T')
    (hT : ∀ q : ℤ, IsZero ((etaleOrdinaryRestriction j AddCommGrpCat.{u}).obj
      ((DerivedCategory.homologyFunctor (EtaleAb Y) q).obj T)))
    (hT' : ∀ q : ℤ, IsZero ((etaleOrdinaryRestriction j AddCommGrpCat.{u}).obj
      ((DerivedCategory.homologyFunctor (EtaleAb Y) q).obj T')))
    (hψ : ∀ (q : ℤ) (y : Y), y ∉ Set.range j →
      IsIso ((Scheme.pointSmallEtale (etaleResiduePoint Y y)).sheafFiber.map
        ((DerivedCategory.homologyFunctor (EtaleAb Y) q).map ψ))) :
    IsIso ψ := by
  rw [DerivedCategory.isIso_iff]
  intro q
  exact etale_isIso_of_restriction_zero j _ (hT q) (hT' q) (hψ q)

end ZInQ.Manuscript.RC.KatoSupport
