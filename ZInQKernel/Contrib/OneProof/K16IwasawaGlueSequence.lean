import ZInQKernel.Contrib.OneProof.KatoEtaleK16Naturality
import Mathlib.Algebra.Homology.DerivedCategory.DerivabilityStructureInjectives
import Mathlib.Algebra.Homology.DerivedCategory.TStructure

/-! # The finite-level K16 long exact sequence in degrees `0`–`2`

Let `j : X ⟶ Y` be an open immersion (for K16: `X = U = Spec 𝓞_K[1/(2M)]`,
`Y = Spec 𝓞_K[1/2]`, `j = katoFullOpen K M`), `F` an abelian étale sheaf on `X`, and
`j_* F[0] → Rj_* F → B → j_* F[0][1]` a distinguished triangle on the localization arrow
(any completion `(g, h)`). Applying `RΓ(Y, -)` and the Leray isomorphism
`RΓ(Y, Rj_* F) ≅ RΓ(X, F)` (`etaleDerivedDirectImageGammaIso`) gives the distinguished triangle
`etaleGlobalLocalizationTriangleD j F g h`, whose first arrow is the canonical arrow
`etaleK16GlobalArrow j F` for every completion (`etaleGlobalLocalizationTriangleD_mor₁`).

Main results.

* `rightDerivedFunctorPlus_homology_isZero_of_isGE`: a right derived functor (of any additive
  functor, through injective resolutions) sends objects cohomologically `≥ n` to objects with
  no cohomology in degrees `< n`.
* `etaleK16Glue_H0_cofiber_isZero` (G2): `H⁰(RΓ(Y, B)) = 0`, since `B` has no cohomology
  sheaves in degrees `≤ 0` (`etaleLocalizationCofiber_homology`).
* `etaleK16Glue_les` (G1): the sequence
  `0 → H¹(RΓ(Y, j_*F[0])) → H¹(RΓ(X, F[0])) → H¹(RΓ(Y, B)) → H²(RΓ(Y, j_*F[0]))
     → H²(RΓ(X, F[0])) → H²(RΓ(Y, B))`
  is exact, with first maps `H^q` of the canonical arrow, middle maps `H^q` of the second arrow
  of the triangle, and connecting map `DerivedCategory.HomologySequence.δ`.
  `katoK16Glue_les` is the K16 instance `j = katoFullOpen K M`.
* `etaleK16Glue_naturality` (G3): for any coefficient map `α : F ⟶ G` and any two completions,
  there is `c : B_F ⟶ B_G` such that the maps `H^q(j_* α)`, `H^q(α)`, `H^q(c)` commute with all
  maps of the two sequences (including the connecting maps).
-/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
open IsLocalRing NumberField

noncomputable section

namespace ZInQ.Manuscript.RC.KatoSupport

universe u

attribute [local instance] etaleInverseImageDerivedCategory etaleInverseImageDerivedAb

section Abstract

variable {C : Type*} [Category C] [Abelian C] [HasDerivedCategory C]

/-- The long exact cohomology sequence of a distinguished triangle in degrees `1, 2`, with
injectivity at the start when the third object has no `H⁰`. -/
theorem triangle_homology_les_one_two (T : Triangle (DerivedCategory C)) (hT : T ∈ distTriang _)
    (h0 : IsZero ((DerivedCategory.homologyFunctor C 0).obj T.obj₃)) :
    Mono ((DerivedCategory.homologyFunctor C 1).map T.mor₁) ∧
    (∃ hz : (DerivedCategory.homologyFunctor C 1).map T.mor₁ ≫
        (DerivedCategory.homologyFunctor C 1).map T.mor₂ = 0,
      (ShortComplex.mk _ _ hz).Exact) ∧
    (∃ hz : (DerivedCategory.homologyFunctor C 1).map T.mor₂ ≫
        DerivedCategory.HomologySequence.δ T 1 2 = 0,
      (ShortComplex.mk _ _ hz).Exact) ∧
    (∃ hz : DerivedCategory.HomologySequence.δ T 1 2 ≫
        (DerivedCategory.homologyFunctor C 2).map T.mor₁ = 0,
      (ShortComplex.mk _ _ hz).Exact) ∧
    (∃ hz : (DerivedCategory.homologyFunctor C 2).map T.mor₁ ≫
        (DerivedCategory.homologyFunctor C 2).map T.mor₂ = 0,
      (ShortComplex.mk _ _ hz).Exact) := by
  refine ⟨?_, ⟨_, DerivedCategory.HomologySequence.exact₂ T hT 1⟩,
    ⟨_, DerivedCategory.HomologySequence.exact₃ T hT 1 2⟩,
    ⟨_, DerivedCategory.HomologySequence.exact₁ T hT 1 2⟩,
    ⟨_, DerivedCategory.HomologySequence.exact₂ T hT 2⟩⟩
  exact (DerivedCategory.HomologySequence.mono_homologyMap_mor₁_iff T hT 0 1).mpr
    (h0.eq_of_src _ _)

end Abstract

/-- A two-square pasting identity, used to avoid rewriting under dependent types. -/
theorem comp_comp_eq_of_squares {C : Type*} [Category C] {P P' Q Q' W S : C} (ei : P ⟶ Q)
    (mg : Q ⟶ W) (mc : W ⟶ S) (ra : P ⟶ P') (ei' : P' ⟶ Q') (mg' : Q' ⟶ S) (mb : Q ⟶ Q')
    (h1 : mg ≫ mc = mb ≫ mg') (h2 : ra ≫ ei' = ei ≫ mb) :
    ei ≫ mg ≫ mc = ra ≫ ei' ≫ mg' := by
  rw [h1, ← Category.assoc, ← h2, Category.assoc]

section DerivedGE

variable {A B : Type*} [Category A] [Category B] [Abelian A] [Abelian B]
  [HasDerivedCategory A] [HasDerivedCategory B] [EnoughInjectives A]
  (G : A ⥤ B) [G.Additive]

/-- A right derived functor sends objects cohomologically `≥ n` to objects with no cohomology
in degrees `< n`. -/
theorem rightDerivedFunctorPlus_homology_isZero_of_isGE (X : DerivedCategory.Plus A) (n : ℤ)
    [X.IsGE n] (q : ℤ) (hq : q < n) :
    IsZero ((DerivedCategory.homologyFunctor B q).obj
      (DerivedCategory.Plus.ι.obj (G.rightDerivedFunctorPlus.obj X))) := by
  obtain ⟨L, hL, ⟨e⟩⟩ := DerivedCategory.Plus.exists_injective_nonempty_iso X n
  let K := (InjectiveObject.ι A).mapCochainComplexPlus.obj L
  have hK : K.obj.IsStrictlyGE n :=
    (CochainComplex.isStrictlyGE_mapHomologicalComplex_obj_iff L.obj (InjectiveObject.ι A) n).mpr
      hL
  have : IsIso (G.rightDerivedFunctorPlusUnit.app K) := by dsimp [K]; infer_instance
  let e' : G.rightDerivedFunctorPlus.obj X ≅
      DerivedCategory.Plus.Q.obj (G.mapCochainComplexPlus.obj K) :=
    G.rightDerivedFunctorPlus.mapIso e.symm ≪≫ (asIso (G.rightDerivedFunctorPlusUnit.app K)).symm
  refine IsZero.of_iso ?_ ((DerivedCategory.homologyFunctor B q).mapIso
    (DerivedCategory.Plus.ι.mapIso e' ≪≫ (DerivedCategory.Plus.QCompιIso B).app _) ≪≫
      (DerivedCategory.homologyFunctorFactors B q).app _)
  exact ShortComplex.isZero_homology_of_isZero_X₂
    (S := ((G.mapHomologicalComplex (ComplexShape.up ℤ)).obj K.obj).sc q)
    (G.map_isZero (K.obj.isZero_of_isStrictlyGE n q hq))

omit [EnoughInjectives A] in
/-- An object of `D⁺` with no cohomology in degrees `≤ 0` is cohomologically `≥ 1`. -/
theorem plus_isGE_one_of_homology_isZero (X : DerivedCategory.Plus A)
    (hX : ∀ q : ℤ, q ≤ 0 → IsZero ((DerivedCategory.homologyFunctor A q).obj
      (DerivedCategory.Plus.ι.obj X))) : X.IsGE 1 :=
  (X.isGE_ι_obj_iff 1).mp ((DerivedCategory.isGE_iff _ 1).mpr fun i hi => hX i (by lia))

/-- A right derived functor of an object with no cohomology in degrees `≤ 0` has no
cohomology in degrees `≤ 0`. -/
theorem rightDerivedFunctorPlus_homology_isZero_of_nonpos (X : DerivedCategory.Plus A)
    (hX : ∀ q : ℤ, q ≤ 0 → IsZero ((DerivedCategory.homologyFunctor A q).obj
      (DerivedCategory.Plus.ι.obj X))) (q : ℤ) (hq : q ≤ 0) :
    IsZero ((DerivedCategory.homologyFunctor B q).obj
      (DerivedCategory.Plus.ι.obj (G.rightDerivedFunctorPlus.obj X))) := by
  have := plus_isGE_one_of_homology_isZero X hX
  exact rightDerivedFunctorPlus_homology_isZero_of_isGE G X 1 q (by lia)

end DerivedGE

section Etale

variable {X Y : Scheme.{u}} (j : X ⟶ Y) [IsOpenImmersion j]

omit [IsOpenImmersion j] in
/-- **G2.** `H⁰(RΓ(Y, B)) = 0` for the cofiber `B` of `j_* F[0] ⟶ Rj_* F` (any distinguished
completion): `B` has no cohomology sheaves in degrees `≤ 0`. In fact `H^q(RΓ(Y, B)) = 0` for
all `q ≤ 0`. -/
theorem etaleK16Glue_cofiber_homology_isZero (F : EtaleAb X)
    {B : DerivedCategory.Plus (EtaleAb Y)} (g : _ ⟶ B) (h : B ⟶ _)
    (hT : Triangle.mk (etaleLocalizationArrow j F) g h ∈ distTriang _) (q : ℤ) (hq : q ≤ 0) :
    IsZero ((DerivedCategory.homologyFunctor AddCommGrpCat.{u} q).obj
      (DerivedCategory.Plus.ι.obj ((etaleGamma Y).rightDerivedFunctorPlus.obj B))) :=
  rightDerivedFunctorPlus_homology_isZero_of_nonpos (etaleGamma Y) B
    (etaleLocalizationCofiber_homology j F g h hT).1 q hq

omit [IsOpenImmersion j] in
/-- **G2.** `H⁰(RΓ(Y, B)) = 0`. -/
theorem etaleK16Glue_H0_cofiber_isZero (F : EtaleAb X)
    {B : DerivedCategory.Plus (EtaleAb Y)} (g : _ ⟶ B) (h : B ⟶ _)
    (hT : Triangle.mk (etaleLocalizationArrow j F) g h ∈ distTriang _) :
    IsZero ((DerivedCategory.homologyFunctor AddCommGrpCat.{u} 0).obj
      (DerivedCategory.Plus.ι.obj ((etaleGamma Y).rightDerivedFunctorPlus.obj B))) :=
  etaleK16Glue_cofiber_homology_isZero j F g h hT 0 le_rfl

/-- The global localization triangle (after `RΓ(Y, -)` and Leray) is distinguished in the
unbounded derived category. -/
theorem etaleGlobalLocalizationTriangleD_distinguished (F : EtaleAb X)
    {B : DerivedCategory.Plus (EtaleAb Y)} (g : _ ⟶ B) (h : B ⟶ _)
    (hT : Triangle.mk (etaleLocalizationArrow j F) g h ∈ distTriang _) :
    etaleGlobalLocalizationTriangleD j F g h ∈ distTriang _ :=
  DerivedCategory.Plus.ι.map_distinguished _ (etaleGlobalLocalization_triangle j F g h hT)

/-- **G1. The finite-level long exact sequence in degrees `0`–`2`.**
`0 → H¹(RΓ(Y, j_*F[0])) → H¹(RΓ(X, F[0])) → H¹(RΓ(Y, B)) → H²(RΓ(Y, j_*F[0]))
  → H²(RΓ(X, F[0])) → H²(RΓ(Y, B))` is exact. The first maps are `H^q` of the canonical arrow
`etaleK16GlobalArrow j F` (derived sections of the localization arrow followed by the Leray
isomorphism), the middle maps `H^q` of the second arrow of the triangle, and the connecting
map the homology-sequence `δ` of the distinguished triangle. -/
theorem etaleK16Glue_les (F : EtaleAb X)
    {B : DerivedCategory.Plus (EtaleAb Y)} (g : _ ⟶ B) (h : B ⟶ _)
    (hT : Triangle.mk (etaleLocalizationArrow j F) g h ∈ distTriang _) :
    Mono ((DerivedCategory.homologyFunctor AddCommGrpCat.{u} 1).map
      ((DerivedCategory.Plus.ι (C := AddCommGrpCat.{u})).map (etaleK16GlobalArrow j F))) ∧
    (∃ hz : (DerivedCategory.homologyFunctor AddCommGrpCat.{u} 1).map
        ((DerivedCategory.Plus.ι (C := AddCommGrpCat.{u})).map (etaleK16GlobalArrow j F)) ≫
        (DerivedCategory.homologyFunctor AddCommGrpCat.{u} 1).map
          (etaleGlobalLocalizationTriangleD j F g h).mor₂ = 0,
      (ShortComplex.mk _ _ hz).Exact) ∧
    (∃ hz : (DerivedCategory.homologyFunctor AddCommGrpCat.{u} 1).map
          (etaleGlobalLocalizationTriangleD j F g h).mor₂ ≫
        DerivedCategory.HomologySequence.δ (etaleGlobalLocalizationTriangleD j F g h) 1 2 = 0,
      (ShortComplex.mk _ _ hz).Exact) ∧
    (∃ hz : DerivedCategory.HomologySequence.δ (etaleGlobalLocalizationTriangleD j F g h) 1 2 ≫
        (DerivedCategory.homologyFunctor AddCommGrpCat.{u} 2).map
          ((DerivedCategory.Plus.ι (C := AddCommGrpCat.{u})).map (etaleK16GlobalArrow j F)) = 0,
      (ShortComplex.mk _ _ hz).Exact) ∧
    (∃ hz : (DerivedCategory.homologyFunctor AddCommGrpCat.{u} 2).map
          ((DerivedCategory.Plus.ι (C := AddCommGrpCat.{u})).map (etaleK16GlobalArrow j F)) ≫
        (DerivedCategory.homologyFunctor AddCommGrpCat.{u} 2).map
          (etaleGlobalLocalizationTriangleD j F g h).mor₂ = 0,
      (ShortComplex.mk _ _ hz).Exact) :=
  triangle_homology_les_one_two _ (etaleGlobalLocalizationTriangleD_distinguished j F g h hT)
    (etaleK16Glue_H0_cofiber_isZero j F g h hT)

omit [IsOpenImmersion j] in
/-- The map of triangles in `D⁺(Y)` induced by a coefficient map, completed on the cofibers. -/
theorem etaleLocalizationTriangle_exists_hom {F G : EtaleAb X} (α : F ⟶ G)
    {B B' : DerivedCategory.Plus (EtaleAb Y)} (g : _ ⟶ B) (h : B ⟶ _) (g' : _ ⟶ B')
    (h' : B' ⟶ _) (hT : Triangle.mk (etaleLocalizationArrow j F) g h ∈ distTriang _)
    (hT' : Triangle.mk (etaleLocalizationArrow j G) g' h' ∈ distTriang _) :
    ∃ c : B ⟶ B',
      g ≫ c = (etaleDerivedDirectImage j).map
        (DerivedCategory.Plus.Q.map (etaleSheafInDegreeZeroMap X α)) ≫ g' ∧
      h ≫ (DerivedCategory.Plus.Q.map (etaleSheafInDegreeZeroMap Y
        ((etaleDirectImage j AddCommGrpCat.{u}).map α)))⟦(1 : ℤ)⟧' = c ≫ h' :=
  complete_distinguished_triangle_morphism _ _ hT hT' _ _
    (etaleLocalizationArrow_naturality j α).symm

/-- The Leray isomorphism is natural: `RΓ(X, α) = e_F⁻¹ ≫ RΓ(Y, Rj_* α) ≫ e_G`. -/
theorem etaleDerivedDirectImageGammaIso_inv_naturality' {F G : EtaleAb X} (α : F ⟶ G) :
    (etaleGamma X).rightDerivedFunctorPlus.map
        (DerivedCategory.Plus.Q.map (etaleSheafInDegreeZeroMap X α)) ≫
        ((etaleDerivedDirectImageGammaIso j).app
          (DerivedCategory.Plus.Q.obj (etaleSheafInDegreeZero X G))).inv =
      ((etaleDerivedDirectImageGammaIso j).app
          (DerivedCategory.Plus.Q.obj (etaleSheafInDegreeZero X F))).inv ≫
        (etaleGamma Y).rightDerivedFunctorPlus.map ((etaleDerivedDirectImage j).map
          (DerivedCategory.Plus.Q.map (etaleSheafInDegreeZeroMap X α))) :=
  (etaleDerivedDirectImageGammaIso j).inv.naturality _

theorem etaleGlobalLocalizationTriangleHom_comm₂ {F G : EtaleAb X} (α : F ⟶ G)
    {B B' : DerivedCategory.Plus (EtaleAb Y)} (g : _ ⟶ B) (g' : _ ⟶ B') (c : B ⟶ B')
    (hc₂ : g ≫ c = (etaleDerivedDirectImage j).map
        (DerivedCategory.Plus.Q.map (etaleSheafInDegreeZeroMap X α)) ≫ g') :
    ((etaleDerivedDirectImageGammaIso j).app
          (DerivedCategory.Plus.Q.obj (etaleSheafInDegreeZero X F))).inv ≫
        (etaleGamma Y).rightDerivedFunctorPlus.map g ≫
          (etaleGamma Y).rightDerivedFunctorPlus.map c =
      (etaleGamma X).rightDerivedFunctorPlus.map
          (DerivedCategory.Plus.Q.map (etaleSheafInDegreeZeroMap X α)) ≫
        ((etaleDerivedDirectImageGammaIso j).app
          (DerivedCategory.Plus.Q.obj (etaleSheafInDegreeZero X G))).inv ≫
          (etaleGamma Y).rightDerivedFunctorPlus.map g' := by
  have h1 : (etaleGamma Y).rightDerivedFunctorPlus.map g ≫
      (etaleGamma Y).rightDerivedFunctorPlus.map c =
      (etaleGamma Y).rightDerivedFunctorPlus.map ((etaleDerivedDirectImage j).map
        (DerivedCategory.Plus.Q.map (etaleSheafInDegreeZeroMap X α))) ≫
        (etaleGamma Y).rightDerivedFunctorPlus.map g' := by
    rw [← CategoryTheory.Functor.map_comp, hc₂, CategoryTheory.Functor.map_comp]
  exact comp_comp_eq_of_squares _ _ _ _ _ _ _ h1
    (etaleDerivedDirectImageGammaIso_inv_naturality' j α)

/-- The morphism of global localization triangles induced by `α` and a cofiber map `c`. -/
def etaleGlobalLocalizationTriangleHom {F G : EtaleAb X} (α : F ⟶ G)
    {B B' : DerivedCategory.Plus (EtaleAb Y)} (g : _ ⟶ B) (h : B ⟶ _) (g' : _ ⟶ B')
    (h' : B' ⟶ _) (c : B ⟶ B')
    (hc₂ : g ≫ c = (etaleDerivedDirectImage j).map
        (DerivedCategory.Plus.Q.map (etaleSheafInDegreeZeroMap X α)) ≫ g')
    (hc₃ : h ≫ (DerivedCategory.Plus.Q.map (etaleSheafInDegreeZeroMap Y
        ((etaleDirectImage j AddCommGrpCat.{u}).map α)))⟦(1 : ℤ)⟧' = c ≫ h') :
    etaleGlobalLocalizationTriangle j F g h ⟶ etaleGlobalLocalizationTriangle j G g' h' :=
  let φ : Triangle.mk (etaleLocalizationArrow j F) g h ⟶
      Triangle.mk (etaleLocalizationArrow j G) g' h' :=
    Triangle.homMk _ _ _ _ c (etaleLocalizationArrow_naturality j α).symm hc₂ hc₃
  Triangle.homMk _ _
    ((etaleGamma Y).rightDerivedFunctorPlus.map (DerivedCategory.Plus.Q.map
      (etaleSheafInDegreeZeroMap Y ((etaleDirectImage j AddCommGrpCat.{u}).map α))))
    ((etaleGamma X).rightDerivedFunctorPlus.map
      (DerivedCategory.Plus.Q.map (etaleSheafInDegreeZeroMap X α)))
    ((etaleGamma Y).rightDerivedFunctorPlus.map c)
    (by
      change etaleK16GlobalArrow j F ≫ _ = _ ≫ etaleK16GlobalArrow j G
      exact (etaleK16GlobalArrow_naturality j α).symm)
    ((Category.assoc _ _ _).trans (etaleGlobalLocalizationTriangleHom_comm₂ j α g g' c hc₂))
    ((etaleGamma Y).rightDerivedFunctorPlus.mapTriangle.map φ).comm₃

@[simp]
theorem etaleGlobalLocalizationTriangleHom_hom₁ {F G : EtaleAb X} (α : F ⟶ G)
    {B B' : DerivedCategory.Plus (EtaleAb Y)} (g : _ ⟶ B) (h : B ⟶ _) (g' : _ ⟶ B')
    (h' : B' ⟶ _) (c : B ⟶ B') (hc₂ hc₃) :
    (etaleGlobalLocalizationTriangleHom j α g h g' h' c hc₂ hc₃).hom₁ =
      (etaleGamma Y).rightDerivedFunctorPlus.map (DerivedCategory.Plus.Q.map
        (etaleSheafInDegreeZeroMap Y ((etaleDirectImage j AddCommGrpCat.{u}).map α))) := rfl

@[simp]
theorem etaleGlobalLocalizationTriangleHom_hom₂ {F G : EtaleAb X} (α : F ⟶ G)
    {B B' : DerivedCategory.Plus (EtaleAb Y)} (g : _ ⟶ B) (h : B ⟶ _) (g' : _ ⟶ B')
    (h' : B' ⟶ _) (c : B ⟶ B') (hc₂ hc₃) :
    (etaleGlobalLocalizationTriangleHom j α g h g' h' c hc₂ hc₃).hom₂ =
      (etaleGamma X).rightDerivedFunctorPlus.map
        (DerivedCategory.Plus.Q.map (etaleSheafInDegreeZeroMap X α)) := rfl

@[simp]
theorem etaleGlobalLocalizationTriangleHom_hom₃ {F G : EtaleAb X} (α : F ⟶ G)
    {B B' : DerivedCategory.Plus (EtaleAb Y)} (g : _ ⟶ B) (h : B ⟶ _) (g' : _ ⟶ B')
    (h' : B' ⟶ _) (c : B ⟶ B') (hc₂ hc₃) :
    (etaleGlobalLocalizationTriangleHom j α g h g' h' c hc₂ hc₃).hom₃ =
      (etaleGamma Y).rightDerivedFunctorPlus.map c := rfl

/-- **G3, explicit form.** For a cofiber map `c` completing the map of localization triangles
induced by `α`, the maps `H^q(j_* α)`, `H^q(α)` and `H^q(c)` commute with the first maps, the
second maps and the connecting maps of the two sequences. -/
theorem etaleK16Glue_squares {F G : EtaleAb X} (α : F ⟶ G)
    {B B' : DerivedCategory.Plus (EtaleAb Y)} (g : _ ⟶ B) (h : B ⟶ _) (g' : _ ⟶ B')
    (h' : B' ⟶ _) (c : B ⟶ B')
    (hc₂ : g ≫ c = (etaleDerivedDirectImage j).map
        (DerivedCategory.Plus.Q.map (etaleSheafInDegreeZeroMap X α)) ≫ g')
    (hc₃ : h ≫ (DerivedCategory.Plus.Q.map (etaleSheafInDegreeZeroMap Y
        ((etaleDirectImage j AddCommGrpCat.{u}).map α)))⟦(1 : ℤ)⟧' = c ≫ h') :
      (∀ q : ℤ, (DerivedCategory.homologyFunctor AddCommGrpCat.{u} q).map
          ((DerivedCategory.Plus.ι (C := AddCommGrpCat.{u})).map (etaleK16GlobalArrow j F)) ≫
          (DerivedCategory.homologyFunctor AddCommGrpCat.{u} q).map
            ((DerivedCategory.Plus.ι (C := AddCommGrpCat.{u})).map
              ((etaleGamma X).rightDerivedFunctorPlus.map
                (DerivedCategory.Plus.Q.map (etaleSheafInDegreeZeroMap X α)))) =
        (DerivedCategory.homologyFunctor AddCommGrpCat.{u} q).map
            ((DerivedCategory.Plus.ι (C := AddCommGrpCat.{u})).map
              ((etaleGamma Y).rightDerivedFunctorPlus.map (DerivedCategory.Plus.Q.map
                (etaleSheafInDegreeZeroMap Y ((etaleDirectImage j AddCommGrpCat.{u}).map α))))) ≫
          (DerivedCategory.homologyFunctor AddCommGrpCat.{u} q).map
            ((DerivedCategory.Plus.ι (C := AddCommGrpCat.{u})).map (etaleK16GlobalArrow j G))) ∧
      (∀ q : ℤ, (DerivedCategory.homologyFunctor AddCommGrpCat.{u} q).map
            (etaleGlobalLocalizationTriangleD j F g h).mor₂ ≫
          (DerivedCategory.homologyFunctor AddCommGrpCat.{u} q).map
            ((DerivedCategory.Plus.ι (C := AddCommGrpCat.{u})).map
              ((etaleGamma Y).rightDerivedFunctorPlus.map c)) =
        (DerivedCategory.homologyFunctor AddCommGrpCat.{u} q).map
            ((DerivedCategory.Plus.ι (C := AddCommGrpCat.{u})).map
              ((etaleGamma X).rightDerivedFunctorPlus.map
                (DerivedCategory.Plus.Q.map (etaleSheafInDegreeZeroMap X α)))) ≫
          (DerivedCategory.homologyFunctor AddCommGrpCat.{u} q).map
            (etaleGlobalLocalizationTriangleD j G g' h').mor₂) ∧
      (∀ (n₀ n₁ : ℤ) (hn : n₀ + 1 = n₁),
        DerivedCategory.HomologySequence.δ (etaleGlobalLocalizationTriangleD j F g h) n₀ n₁ hn ≫
          (DerivedCategory.homologyFunctor AddCommGrpCat.{u} n₁).map
            ((DerivedCategory.Plus.ι (C := AddCommGrpCat.{u})).map
              ((etaleGamma Y).rightDerivedFunctorPlus.map (DerivedCategory.Plus.Q.map
                (etaleSheafInDegreeZeroMap Y ((etaleDirectImage j AddCommGrpCat.{u}).map α))))) =
        (DerivedCategory.homologyFunctor AddCommGrpCat.{u} n₀).map
            ((DerivedCategory.Plus.ι (C := AddCommGrpCat.{u})).map
              ((etaleGamma Y).rightDerivedFunctorPlus.map c)) ≫
          DerivedCategory.HomologySequence.δ (etaleGlobalLocalizationTriangleD j G g' h') n₀ n₁
            hn) := by
  let ψ := (DerivedCategory.Plus.ι (C := AddCommGrpCat.{u})).mapTriangle.map
    (etaleGlobalLocalizationTriangleHom j α g h g' h' c hc₂ hc₃)
  refine ⟨fun q => ?_, fun q => ?_, fun n₀ n₁ hn => ?_⟩
  · exact ((DerivedCategory.homologyFunctor AddCommGrpCat.{u} q).map_comp _ _).symm.trans
      ((congrArg (DerivedCategory.homologyFunctor AddCommGrpCat.{u} q).map ψ.comm₁).trans
        ((DerivedCategory.homologyFunctor AddCommGrpCat.{u} q).map_comp _ _))
  · exact ((DerivedCategory.homologyFunctor AddCommGrpCat.{u} q).map_comp _ _).symm.trans
      ((congrArg (DerivedCategory.homologyFunctor AddCommGrpCat.{u} q).map ψ.comm₂).trans
        ((DerivedCategory.homologyFunctor AddCommGrpCat.{u} q).map_comp _ _))
  · exact ((DerivedCategory.homologyFunctor AddCommGrpCat.{u} 0).homologySequenceδ_naturality
      ψ n₀ n₁ hn).symm

/-- **G3. Naturality of the finite-level sequence in the coefficient sheaf.** For
`α : F ⟶ G` and distinguished completions for `F` and `G`, there is a cofiber map
`c : B_F ⟶ B_G` such that `H^q(j_* α)`, `H^q(α)` and `H^q(c)` commute with the first maps, the
second maps and the connecting maps of the two sequences. -/
theorem etaleK16Glue_naturality {F G : EtaleAb X} (α : F ⟶ G)
    {B B' : DerivedCategory.Plus (EtaleAb Y)} (g : _ ⟶ B) (h : B ⟶ _) (g' : _ ⟶ B')
    (h' : B' ⟶ _) (hT : Triangle.mk (etaleLocalizationArrow j F) g h ∈ distTriang _)
    (hT' : Triangle.mk (etaleLocalizationArrow j G) g' h' ∈ distTriang _) :
    ∃ c : B ⟶ B',
      (∀ q : ℤ, (DerivedCategory.homologyFunctor AddCommGrpCat.{u} q).map
          ((DerivedCategory.Plus.ι (C := AddCommGrpCat.{u})).map (etaleK16GlobalArrow j F)) ≫
          (DerivedCategory.homologyFunctor AddCommGrpCat.{u} q).map
            ((DerivedCategory.Plus.ι (C := AddCommGrpCat.{u})).map
              ((etaleGamma X).rightDerivedFunctorPlus.map
                (DerivedCategory.Plus.Q.map (etaleSheafInDegreeZeroMap X α)))) =
        (DerivedCategory.homologyFunctor AddCommGrpCat.{u} q).map
            ((DerivedCategory.Plus.ι (C := AddCommGrpCat.{u})).map
              ((etaleGamma Y).rightDerivedFunctorPlus.map (DerivedCategory.Plus.Q.map
                (etaleSheafInDegreeZeroMap Y ((etaleDirectImage j AddCommGrpCat.{u}).map α))))) ≫
          (DerivedCategory.homologyFunctor AddCommGrpCat.{u} q).map
            ((DerivedCategory.Plus.ι (C := AddCommGrpCat.{u})).map (etaleK16GlobalArrow j G))) ∧
      (∀ q : ℤ, (DerivedCategory.homologyFunctor AddCommGrpCat.{u} q).map
            (etaleGlobalLocalizationTriangleD j F g h).mor₂ ≫
          (DerivedCategory.homologyFunctor AddCommGrpCat.{u} q).map
            ((DerivedCategory.Plus.ι (C := AddCommGrpCat.{u})).map
              ((etaleGamma Y).rightDerivedFunctorPlus.map c)) =
        (DerivedCategory.homologyFunctor AddCommGrpCat.{u} q).map
            ((DerivedCategory.Plus.ι (C := AddCommGrpCat.{u})).map
              ((etaleGamma X).rightDerivedFunctorPlus.map
                (DerivedCategory.Plus.Q.map (etaleSheafInDegreeZeroMap X α)))) ≫
          (DerivedCategory.homologyFunctor AddCommGrpCat.{u} q).map
            (etaleGlobalLocalizationTriangleD j G g' h').mor₂) ∧
      (∀ (n₀ n₁ : ℤ) (hn : n₀ + 1 = n₁),
        DerivedCategory.HomologySequence.δ (etaleGlobalLocalizationTriangleD j F g h) n₀ n₁ hn ≫
          (DerivedCategory.homologyFunctor AddCommGrpCat.{u} n₁).map
            ((DerivedCategory.Plus.ι (C := AddCommGrpCat.{u})).map
              ((etaleGamma Y).rightDerivedFunctorPlus.map (DerivedCategory.Plus.Q.map
                (etaleSheafInDegreeZeroMap Y ((etaleDirectImage j AddCommGrpCat.{u}).map α))))) =
        (DerivedCategory.homologyFunctor AddCommGrpCat.{u} n₀).map
            ((DerivedCategory.Plus.ι (C := AddCommGrpCat.{u})).map
              ((etaleGamma Y).rightDerivedFunctorPlus.map c)) ≫
          DerivedCategory.HomologySequence.δ (etaleGlobalLocalizationTriangleD j G g' h') n₀ n₁
            hn) := by
  obtain ⟨c, hc₂, hc₃⟩ := etaleLocalizationTriangle_exists_hom j α g h g' h' hT hT'
  exact ⟨c, etaleK16Glue_squares j α g h g' h' c hc₂ hc₃⟩

end Etale

section K16

variable (K : Type u) [Field K] [NumberField K] (M : ℕ)

omit [NumberField K] in
/-- **G1 for K16.** For `U = Spec 𝓞_K[1/(2M)]`, `Y = Spec 𝓞_K[1/2]`, `j = katoFullOpen K M`,
any abelian étale sheaf `F` on `U` and any distinguished completion of the localization arrow,
the sequence `0 → H¹(Y, j_*F) → H¹(U, F) → H¹(Y, B) → H²(Y, j_*F) → H²(U, F) → H²(Y, B)` is
exact. -/
theorem katoK16Glue_les
    (F : EtaleAb (Spec (CommRingCat.of (Localization.Away ((2 : 𝓞 K) * (M : 𝓞 K))))))
    {B : DerivedCategory.Plus (EtaleAb (Spec (CommRingCat.of (Localization.Away (2 : 𝓞 K)))))}
    (g : _ ⟶ B) (h : B ⟶ _)
    (hT : Triangle.mk (etaleLocalizationArrow (katoFullOpen K M) F) g h ∈ distTriang _) :
    Mono ((DerivedCategory.homologyFunctor AddCommGrpCat.{u} 1).map
      ((DerivedCategory.Plus.ι (C := AddCommGrpCat.{u})).map
        (etaleK16GlobalArrow (katoFullOpen K M) F))) ∧
    (∃ hz : (DerivedCategory.homologyFunctor AddCommGrpCat.{u} 1).map
        ((DerivedCategory.Plus.ι (C := AddCommGrpCat.{u})).map
          (etaleK16GlobalArrow (katoFullOpen K M) F)) ≫
        (DerivedCategory.homologyFunctor AddCommGrpCat.{u} 1).map
          (etaleGlobalLocalizationTriangleD (katoFullOpen K M) F g h).mor₂ = 0,
      (ShortComplex.mk _ _ hz).Exact) ∧
    (∃ hz : (DerivedCategory.homologyFunctor AddCommGrpCat.{u} 1).map
          (etaleGlobalLocalizationTriangleD (katoFullOpen K M) F g h).mor₂ ≫
        DerivedCategory.HomologySequence.δ
          (etaleGlobalLocalizationTriangleD (katoFullOpen K M) F g h) 1 2 = 0,
      (ShortComplex.mk _ _ hz).Exact) ∧
    (∃ hz : DerivedCategory.HomologySequence.δ
          (etaleGlobalLocalizationTriangleD (katoFullOpen K M) F g h) 1 2 ≫
        (DerivedCategory.homologyFunctor AddCommGrpCat.{u} 2).map
          ((DerivedCategory.Plus.ι (C := AddCommGrpCat.{u})).map
            (etaleK16GlobalArrow (katoFullOpen K M) F)) = 0,
      (ShortComplex.mk _ _ hz).Exact) ∧
    (∃ hz : (DerivedCategory.homologyFunctor AddCommGrpCat.{u} 2).map
          ((DerivedCategory.Plus.ι (C := AddCommGrpCat.{u})).map
            (etaleK16GlobalArrow (katoFullOpen K M) F)) ≫
        (DerivedCategory.homologyFunctor AddCommGrpCat.{u} 2).map
          (etaleGlobalLocalizationTriangleD (katoFullOpen K M) F g h).mor₂ = 0,
      (ShortComplex.mk _ _ hz).Exact) :=
  etaleK16Glue_les (katoFullOpen K M) F g h hT

omit [NumberField K] in
/-- **G2 for K16.** `H⁰(RΓ(Y, B)) = 0`, so `H¹(Y, j_*F) → H¹(U, F)` is injective. -/
theorem katoK16Glue_H0_cofiber_isZero
    (F : EtaleAb (Spec (CommRingCat.of (Localization.Away ((2 : 𝓞 K) * (M : 𝓞 K))))))
    {B : DerivedCategory.Plus (EtaleAb (Spec (CommRingCat.of (Localization.Away (2 : 𝓞 K)))))}
    (g : _ ⟶ B) (h : B ⟶ _)
    (hT : Triangle.mk (etaleLocalizationArrow (katoFullOpen K M) F) g h ∈ distTriang _) :
    IsZero ((DerivedCategory.homologyFunctor AddCommGrpCat.{u} 0).obj
      (DerivedCategory.Plus.ι.obj ((etaleGamma (Spec (CommRingCat.of
        (Localization.Away (2 : 𝓞 K))))).rightDerivedFunctorPlus.obj B))) :=
  etaleK16Glue_H0_cofiber_isZero (katoFullOpen K M) F g h hT

end K16

end ZInQ.Manuscript.RC.KatoSupport
