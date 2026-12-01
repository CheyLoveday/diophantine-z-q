module

public import ZInQKernel.Contrib.OneProof.HochschildSerreEdge
public import ZInQKernel.Contrib.OneProof.KatoLocalInflationCone

/-! # The inflation chain map and its cone

The integration lane's `localInflationTriangle infl` is the image in the
derived category of the mapping-cone triangle of a chain map `infl : A ⟶ L` of
complexes over an abelian category. Here we realize Hochschild–Serre inflation
`RΓ(D ⧸ I, M^I) ⟶ RΓ(D, M)` as such a chain map of complexes of abelian groups:

* `hsInflationModel I M` gives complexes `A`, `L`, a chain map `infl : A ⟶ L`,
  and isomorphisms `Q(A) ≅ RΓ(D ⧸ I, τ_{<1} R(−)^I M)` (whose cohomology is
  `H^q(D ⧸ I, M^I)`, `hsIso₁`) and `Q(L) ≅ RΓ(D ⧸ I, R(−)^I M)` (whose cohomology is
  `H^q(D, M)`, `hsIso₂`), under which `Q(infl)` is the first map of the
  Hochschild–Serre triangle `hsTriangle` (the derived inflation, NSW I.6, II.4);
* the cone of `infl` is identified with the third term of that triangle, so,
  if `H^q(I, M) = 0` for `q ≥ 2`, `H²(Cone(infl)) ≅ H¹(D ⧸ I, H¹(I, M))`
  (`hsConeH2Iso`);
* if moreover `D ⧸ I` has cohomological dimension `≤ 1`, the hypotheses
  `H²(A) = H³(A) = 0` of `H2LocalInflationIso` hold, and the composite
  `H²(D, M) ≅ H²(L) ≅ H²(Cone(infl)) ≅ H¹(D ⧸ I, H¹(I, M))` is the edge
  isomorphism `h2EdgeIso` (`hsCone_H2_compat`).

The chain-level representative is obtained from the derived morphism by the
calculus of fractions of the homotopy category; it is unique up to the
isomorphisms recorded, which is all the cone statements depend on. -/

@[expose] public noncomputable section

universe w u

open CategoryTheory Limits Pretriangulated DerivedCategory

namespace ZInQ.Contrib.HochschildSerre

section Lift

variable {C : Type*} [Category* C] [Abelian C] [HasDerivedCategory C]

/-- A chain map of complexes representing a morphism of the derived category. -/
structure ChainMapModel {Y₁ Y₂ : DerivedCategory C} (f : Y₁ ⟶ Y₂) where
  /-- the source complex -/
  A : CochainComplex C ℤ
  /-- the target complex -/
  L : CochainComplex C ℤ
  /-- the chain map -/
  map : A ⟶ L
  /-- the source identification -/
  isoA : Q.obj A ≅ Y₁
  /-- the target identification -/
  isoL : Q.obj L ≅ Y₂
  comm : Q.map map ≫ isoL.hom = isoA.hom ≫ f

lemma nonempty_chainMapModel_aux {Y₁ Y₂ : DerivedCategory C} (f : Y₁ ⟶ Y₂)
    (ψ : Arrow (HomotopyCategory C (ComplexShape.up ℤ))) (e : Qh.mapArrow.obj ψ ≅ Arrow.mk f) :
    Nonempty (ChainMapModel f) := by
  obtain ⟨K₁, K₂, h⟩ := ψ
  obtain ⟨A, rfl⟩ := HomotopyCategory.quotient_obj_surjective K₁
  obtain ⟨L, rfl⟩ := HomotopyCategory.quotient_obj_surjective K₂
  obtain ⟨g, rfl⟩ := (HomotopyCategory.quotient C (ComplexShape.up ℤ)).map_surjective h
  refine ⟨⟨A, L, g, ((quotientCompQhIso C).app A).symm ≪≫ Arrow.leftFunc.mapIso e,
    ((quotientCompQhIso C).app L).symm ≪≫ Arrow.rightFunc.mapIso e, ?_⟩⟩
  have w := e.hom.w
  have n := (quotientCompQhIso C).inv.naturality g
  dsimp at w n ⊢
  have w' : Qh.map ((HomotopyCategory.quotient C (ComplexShape.up ℤ)).map g) ≫ e.hom.right =
      e.hom.left ≫ f := w.symm
  rw [reassoc_of% n, Category.assoc, w']

lemma nonempty_chainMapModel {Y₁ Y₂ : DerivedCategory C} (f : Y₁ ⟶ Y₂) :
    Nonempty (ChainMapModel f) :=
  nonempty_chainMapModel_aux f _ (Qh.mapArrow.objObjPreimageIso (Arrow.mk f))

end Lift

variable [HasDerivedCategory.{w} AddCommGrpCat.{u}]
  {D : Type u} [Group D] [TopologicalSpace D] [IsTopologicalGroup D] (I : Subgroup D) [I.Normal]
  (M : DiscMod D)

/-- A chosen chain-level model of Hochschild–Serre inflation
`RΓ(D ⧸ I, M^I) ⟶ RΓ(D, M)`. -/
def hsInflationModel : ChainMapModel (hsTriangle I M).mor₁ :=
  (nonempty_chainMapModel _).some

/-- **The inflation chain map** `infl : A ⟶ L` of complexes of abelian groups. -/
abbrev hsInflationChainMap : (hsInflationModel I M).A ⟶ (hsInflationModel I M).L :=
  (hsInflationModel I M).map

/-- `H^q(A) ≅ H^q(D ⧸ I, M^I)`. -/
def hsInflationSourceIso (q : ℤ) :
    (homologyFunctor AddCommGrpCat.{u} q).obj (Q.obj (hsInflationModel I M).A) ≅
      groupCoh (D ⧸ I) q ((invariantsFunctor I).obj M) :=
  (homologyFunctor AddCommGrpCat.{u} q).mapIso (hsInflationModel I M).isoA ≪≫ hsIso₁ I M q

/-- `H^q(L) ≅ H^q(D, M)`. -/
def hsInflationTargetIso (q : ℤ) :
    (homologyFunctor AddCommGrpCat.{u} q).obj (Q.obj (hsInflationModel I M).L) ≅ groupCoh D q M :=
  (homologyFunctor AddCommGrpCat.{u} q).mapIso (hsInflationModel I M).isoL ≪≫ hsIso₂ I M q

/-- On `H¹` the chain map induces Hochschild–Serre inflation. -/
lemma hsInflationChainMap_H1 :
    (homologyFunctor AddCommGrpCat.{u} 1).map (Q.map (hsInflationChainMap I M)) ≫
        (hsInflationTargetIso I M 1).hom =
      (hsInflationSourceIso I M 1).hom ≫ hsInflation I M := by
  simp only [hsInflationTargetIso, hsInflationSourceIso, hsInflation, Iso.trans_hom,
    Functor.mapIso_hom, Category.assoc, Iso.hom_inv_id_assoc]
  rw [← Functor.map_comp_assoc, (hsInflationModel I M).comm, Functor.map_comp_assoc]

lemma exists_hsConeTriangleIso :
    ∃ e : CochainComplex.mappingCone.triangle (hsInflationChainMap I M) |>
        (Q.mapTriangle.obj ·) |> (· ≅ hsTriangle I M),
      e.hom.hom₁ = (hsInflationModel I M).isoA.hom ∧ e.hom.hom₂ = (hsInflationModel I M).isoL.hom :=
  exists_iso_of_arrow_iso _ _ (mappingCone_triangle_distinguished _) (hsTriangle_distinguished I M)
    (Arrow.isoMk (hsInflationModel I M).isoA (hsInflationModel I M).isoL
      (hsInflationModel I M).comm.symm)

/-- The local inflation triangle of `infl` is isomorphic to the Hochschild–Serre
triangle, extending the given identifications of the first two terms. -/
def hsConeTriangleIso :
    ZInQ.Manuscript.RC.KatoSupport.localInflationTriangle (hsInflationChainMap I M) ≅
      hsTriangle I M :=
  (exists_hsConeTriangleIso I M).choose

lemma hsConeTriangleIso_hom₂ :
    (hsConeTriangleIso I M).hom.hom₂ = (hsInflationModel I M).isoL.hom :=
  (exists_hsConeTriangleIso I M).choose_spec.2

/-- **`H²(Cone(infl)) ≅ H¹(D ⧸ I, H¹(I, M))`** when `H^q(I, M) = 0` for `q ≥ 2`. -/
def hsConeH2Iso (hI : ∀ q : ℤ, 2 ≤ q → IsZero (subgroupCoh I q M)) :
    (homologyFunctor AddCommGrpCat.{u} 2).obj
        (ZInQ.Manuscript.RC.KatoSupport.localInflationTriangle (hsInflationChainMap I M)).obj₃ ≅
      groupCoh (D ⧸ I) 1 (subgroupCoh I 1 M) :=
  (homologyFunctor AddCommGrpCat.{u} 2).mapIso (Triangle.π₃.mapIso (hsConeTriangleIso I M)) ≪≫
    hsIso₃ I M hI 2 1 (by lia)

variable (hQ : ∀ (N : DiscMod (D ⧸ I)) (q : ℤ), 2 ≤ q → IsZero (groupCoh (D ⧸ I) q N))

include hQ in
/-- `H²(A) = 0` when `D ⧸ I` has cohomological dimension `≤ 1`. -/
lemma hsInflationSource_H2_isZero :
    IsZero ((homologyFunctor AddCommGrpCat.{u} 2).obj (Q.obj (hsInflationModel I M).A)) :=
  IsZero.of_iso (hQ _ 2 le_rfl) (hsInflationSourceIso I M 2)

include hQ in
/-- `H³(A) = 0` when `D ⧸ I` has cohomological dimension `≤ 1`. -/
lemma hsInflationSource_H3_isZero :
    IsZero ((homologyFunctor AddCommGrpCat.{u} 3).obj (Q.obj (hsInflationModel I M).A)) :=
  IsZero.of_iso (hQ _ 3 (by lia)) (hsInflationSourceIso I M 3)

/-- **Compatibility with the integration interface.** Under the hypotheses of the
edge isomorphism, the canonical `H²(L) ≅ H²(Cone(infl))` of
`H2LocalInflationIso`, followed by `hsConeH2Iso`, is the edge isomorphism
`H²(D, M) ≅ H¹(D ⧸ I, H¹(I, M))` transported along `H²(L) ≅ H²(D, M)`. -/
theorem hsCone_H2_compat (hI : ∀ q : ℤ, 2 ≤ q → IsZero (subgroupCoh I q M)) :
    (ZInQ.Manuscript.RC.KatoSupport.H2LocalInflationIso (hsInflationChainMap I M)
        (hsInflationSource_H2_isZero I M hQ) (hsInflationSource_H3_isZero I M hQ)).hom ≫
        (hsConeH2Iso I M hI).hom =
      (hsInflationTargetIso I M 2).hom ≫ (h2EdgeIso I M hI hQ).hom := by
  rw [ZInQ.Manuscript.RC.KatoSupport.H2LocalInflationIso_hom, h2EdgeIso_hom]
  have h : Q.map (CochainComplex.mappingCone.inr (hsInflationChainMap I M)) ≫
      (hsConeTriangleIso I M).hom.hom₃ = (hsInflationModel I M).isoL.hom ≫ (hsTriangle I M).mor₂ := by
    have := (hsConeTriangleIso I M).hom.comm₂
    rw [hsConeTriangleIso_hom₂] at this
    exact this
  change (homologyFunctor AddCommGrpCat.{u} 2).map
      (Q.map (CochainComplex.mappingCone.inr (hsInflationChainMap I M))) ≫
      (homologyFunctor AddCommGrpCat.{u} 2).map (hsConeTriangleIso I M).hom.hom₃ ≫
        (hsIso₃ I M hI 2 1 (by lia)).hom =
    ((homologyFunctor AddCommGrpCat.{u} 2).map (hsInflationModel I M).isoL.hom ≫
      (hsIso₂ I M 2).hom) ≫ (hsIso₂ I M 2).inv ≫
        (homologyFunctor AddCommGrpCat.{u} 2).map (hsTriangle I M).mor₂ ≫
          (hsIso₃ I M hI 2 1 (by lia)).hom
  rw [Category.assoc, Iso.hom_inv_id_assoc, ← Functor.map_comp_assoc, ← h]
  exact ((homologyFunctor AddCommGrpCat.{u} 2).map_comp_assoc _ _ _).symm

end ZInQ.Contrib.HochschildSerre
