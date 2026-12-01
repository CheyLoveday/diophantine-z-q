module

public import ZInQKernel.Contrib.OneProof.KatoEtaleBaseChange

/-! The base-change morphism of localization triangles along a commutative square
`jT ≫ t = tU ≫ j`, from `t^*` of the triangle of `j_* K ⟶ Rj_* K` to the
triangle of `jT_* (tU^* K) ⟶ RjT_* (tU^* K)`; its third component is an
isomorphism once the first two are isomorphisms on cohomology stalks at the
points outside the open. -/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Functor CategoryTheory.Limits
  CategoryTheory.Pretriangulated

namespace ZInQ.Manuscript.RC.KatoSupport

universe u

local instance etaleBCTriangleDerivedCategory (X : Scheme.{u}) :
    HasDerivedCategory.{u + 1} (EtaleAb X) :=
  HasDerivedCategory.standard _

local instance etaleBCTriangleDerivedAb : HasDerivedCategory.{u + 1} AddCommGrpCat.{u} :=
  HasDerivedCategory.standard _

/-- Five-lemma criterion, stalkwise: for a morphism of distinguished triangles of
étale sheaf complexes, if the third terms have zero cohomology stalks at the
points of `S` and the first two components are isomorphisms on cohomology stalks
at the points outside `S`, the third component is an isomorphism. -/
theorem etaleTriangleHom₃_isIso_of_allStalks {T : Scheme.{u}}
    {Δ Δ' : Triangle (DerivedCategory (EtaleAb T))} (hΔ : Δ ∈ distTriang _)
    (hΔ' : Δ' ∈ distTriang _) (φ : Δ ⟶ Δ') (S : Set T)
    (h₀ : ∀ (q : ℤ) (y : T), y ∈ S →
      IsZero ((etaleStalk T y).obj ((DerivedCategory.homologyFunctor (EtaleAb T) q).obj Δ.obj₃)))
    (h₀' : ∀ (q : ℤ) (y : T), y ∈ S →
      IsZero ((etaleStalk T y).obj ((DerivedCategory.homologyFunctor (EtaleAb T) q).obj Δ'.obj₃)))
    (h₁ : ∀ (q : ℤ) (y : T), y ∉ S →
      IsIso ((etaleStalk T y).map ((DerivedCategory.homologyFunctor (EtaleAb T) q).map φ.hom₁)))
    (h₂ : ∀ (q : ℤ) (y : T), y ∉ S →
      IsIso ((etaleStalk T y).map ((DerivedCategory.homologyFunctor (EtaleAb T) q).map φ.hom₂))) :
    IsIso φ.hom₃ := by
  rw [DerivedCategory.isIso_iff]
  intro q
  rw [((Scheme.isConservativeFamilyOfPoints_pointSmallEtale' T).jointlyReflectIsomorphisms
    AddCommGrpCat.{u}).isIso_iff]
  rintro ⟨Φ, ⟨y⟩⟩
  change IsIso ((etaleStalk T y).map ((DerivedCategory.homologyFunctor (EtaleAb T) q).map φ.hom₃))
  by_cases hy : y ∈ S
  · exact (h₀ q y hy).isIso (h₀' q y hy) _
  · let P := etaleStalk T y
    have key : ∀ {X X' : DerivedCategory (EtaleAb T)} (f : X ⟶ X'),
        (∀ n : ℤ, IsIso (P.map ((DerivedCategory.homologyFunctor (EtaleAb T) n).map f))) →
          IsIso (P.mapDerivedCategory.map f) := by
      intro X X' f hf
      rw [DerivedCategory.isIso_iff]
      intro n
      exact (NatIso.isIso_map_iff (mapDerivedCategoryHomologyIso P n) f).mpr (hf n)
    let ψ := P.mapDerivedCategory.mapTriangle.map φ
    have i₁ : IsIso ψ.hom₁ := key φ.hom₁ (fun n => h₁ n y hy)
    have i₂ : IsIso ψ.hom₂ := key φ.hom₂ (fun n => h₂ n y hy)
    have i₃ : IsIso ψ.hom₃ := Pretriangulated.isIso₃_of_isIso₁₂ ψ
      (P.mapDerivedCategory.map_distinguished Δ hΔ)
      (P.mapDerivedCategory.map_distinguished Δ' hΔ') i₁ i₂
    have : IsIso ((DerivedCategory.homologyFunctor AddCommGrpCat.{u} q).map
        (P.mapDerivedCategory.map φ.hom₃)) := by
      change IsIso ((DerivedCategory.homologyFunctor AddCommGrpCat.{u} q).map ψ.hom₃)
      infer_instance
    exact (NatIso.isIso_map_iff (mapDerivedCategoryHomologyIso P q) φ.hom₃).mp this

/-- The cofiber of the comparison `j_* K ⟶ Rj_* K` restricts to zero on the open. -/
theorem etaleUnitCofiber_zero_on_open {X Y : Scheme.{u}} (j : X ⟶ Y) [IsOpenImmersion j]
    (K : CochainComplex.Plus (EtaleAb X)) {B : DerivedCategory.Plus (EtaleAb Y)}
    (g : _ ⟶ B) (h : B ⟶ _)
    (hT : Triangle.mk ((etaleDirectImage j AddCommGrpCat.{u}).rightDerivedFunctorPlusUnit.app K)
      g h ∈ distTriang _) :
    IsZero ((etaleRestrictDerived j).obj B) := by
  obtain ⟨n, hn⟩ := K.2
  have : K.obj.IsStrictlyGE n := hn
  let R := etaleRestrictDerived j
  let T := Triangle.mk ((etaleDirectImage j AddCommGrpCat.{u}).rightDerivedFunctorPlusUnit.app K) g h
  let _ : R.CommShift ℤ := by dsimp [R, etaleRestrictDerived]; infer_instance
  let _ : R.IsTriangulated := by dsimp [R, etaleRestrictDerived]; infer_instance
  exact (R.mapTriangle.obj T).isZero₃_of_isIso₁ (R.map_distinguished T hT)
    (etaleRestrictDerived_unit_isIso j K n)

/-- Cohomology stalks of such a cofiber vanish at every point of the open. -/
theorem etaleUnitCofiber_stalk_zero {X Y : Scheme.{u}} (j : X ⟶ Y) [IsOpenImmersion j]
    (K : CochainComplex.Plus (EtaleAb X)) {B : DerivedCategory.Plus (EtaleAb Y)}
    (g : _ ⟶ B) (h : B ⟶ _)
    (hT : Triangle.mk ((etaleDirectImage j AddCommGrpCat.{u}).rightDerivedFunctorPlusUnit.app K)
      g h ∈ distTriang _) (q : ℤ) (y : Y) (hy : y ∈ Set.range j) :
    IsZero ((etaleStalk Y y).obj ((DerivedCategory.homologyFunctor (EtaleAb Y) q).obj
      (DerivedCategory.Plus.ι.obj B))) := by
  have hs : Set.range (etaleResiduePoint Y y) ⊆ Set.range j := by
    rintro _ ⟨s, rfl⟩
    rwa [etaleResiduePoint_apply]
  have hz := pointSmallEtale_sheafFiber_isZero j (IsOpenImmersion.lift j _ hs) _
    (etaleOrdinaryRestriction_homology_isZero j (etaleUnitCofiber_zero_on_open j K g h hT) q)
  rwa [IsOpenImmersion.lift_fac] at hz

variable {TU U T Y : Scheme.{u}} (j : U ⟶ Y) [IsOpenImmersion j] (t : T ⟶ Y)
  (jT : TU ⟶ T) [IsOpenImmersion jT] (tU : TU ⟶ U) (hsq : jT ≫ t = tU ≫ j)

/-- First component of the base-change triangle morphism. -/
def etaleBaseChangeHom₁ (K : CochainComplex.Plus (EtaleAb U)) :
    (etaleInverseImage t).rightDerivedFunctorPlus.obj (DerivedCategory.Plus.Q.obj
        ((etaleDirectImage j AddCommGrpCat.{u}).mapCochainComplexPlus.obj K)) ⟶
      DerivedCategory.Plus.Q.obj ((etaleDirectImage jT AddCommGrpCat.{u}).mapCochainComplexPlus.obj
        ((etaleInverseImage tU).mapCochainComplexPlus.obj K)) :=
  inv ((etaleInverseImage t).rightDerivedFunctorPlusUnit.app
      ((etaleDirectImage j AddCommGrpCat.{u}).mapCochainComplexPlus.obj K)) ≫
    DerivedCategory.Plus.Q.map
      ((etaleRestrictionMapCochainComplexPlusCompIso (etaleDirectImage j AddCommGrpCat.{u})
          (etaleInverseImage t)).hom.app K ≫
        (NatTrans.mapCochainComplexPlus (etaleBaseChangeMap j t jT tU hsq)).app K ≫
        (etaleRestrictionMapCochainComplexPlusCompIso (etaleInverseImage tU)
          (etaleDirectImage jT AddCommGrpCat.{u})).inv.app K)

/-- Second component of the base-change triangle morphism. -/
def etaleBaseChangeHom₂ (K : CochainComplex.Plus (EtaleAb U)) :
    (etaleInverseImage t).rightDerivedFunctorPlus.obj
        ((etaleDirectImage j AddCommGrpCat.{u}).rightDerivedFunctorPlus.obj
          (DerivedCategory.Plus.Q.obj K)) ⟶
      (etaleDirectImage jT AddCommGrpCat.{u}).rightDerivedFunctorPlus.obj
        (DerivedCategory.Plus.Q.obj ((etaleInverseImage tU).mapCochainComplexPlus.obj K)) :=
  (etaleDerivedBaseChange j t jT tU hsq).app (DerivedCategory.Plus.Q.obj K) ≫
    (etaleDirectImage jT AddCommGrpCat.{u}).rightDerivedFunctorPlus.map
      (inv ((etaleInverseImage tU).rightDerivedFunctorPlusUnit.app K))

omit [IsOpenImmersion j] [IsOpenImmersion jT] in
theorem etaleBaseChangeHom_comm (K : CochainComplex.Plus (EtaleAb U)) :
    (etaleInverseImage t).rightDerivedFunctorPlus.map
        ((etaleDirectImage j AddCommGrpCat.{u}).rightDerivedFunctorPlusUnit.app K) ≫
      etaleBaseChangeHom₂ j t jT tU hsq K =
    etaleBaseChangeHom₁ j t jT tU hsq K ≫
      (etaleDirectImage jT AddCommGrpCat.{u}).rightDerivedFunctorPlusUnit.app
        ((etaleInverseImage tU).mapCochainComplexPlus.obj K) := by
  simpa only [etaleBaseChangeHom₁, etaleBaseChangeHom₂, Category.assoc] using
    etaleDerivedBaseChange_square j t jT tU hsq K

/-- The base-change morphism of localization triangles, completed from its
first two components. -/
def etaleBaseChangeTriangleHom (K : CochainComplex.Plus (EtaleAb U))
    {B : DerivedCategory.Plus (EtaleAb Y)} (g : _ ⟶ B) (h : B ⟶ _)
    (hΔ : Triangle.mk ((etaleDirectImage j AddCommGrpCat.{u}).rightDerivedFunctorPlusUnit.app K)
      g h ∈ distTriang _)
    {BT : DerivedCategory.Plus (EtaleAb T)} (gT : _ ⟶ BT) (hT : BT ⟶ _)
    (hΔT : Triangle.mk ((etaleDirectImage jT AddCommGrpCat.{u}).rightDerivedFunctorPlusUnit.app
      ((etaleInverseImage tU).mapCochainComplexPlus.obj K)) gT hT ∈ distTriang _) :
    (etaleInverseImage t).rightDerivedFunctorPlus.mapTriangle.obj
        (Triangle.mk ((etaleDirectImage j AddCommGrpCat.{u}).rightDerivedFunctorPlusUnit.app K) g h) ⟶
      Triangle.mk ((etaleDirectImage jT AddCommGrpCat.{u}).rightDerivedFunctorPlusUnit.app
        ((etaleInverseImage tU).mapCochainComplexPlus.obj K)) gT hT :=
  completeDistinguishedTriangleMorphism _ _
    ((etaleInverseImage t).rightDerivedFunctorPlus.map_distinguished _ hΔ) hΔT
    (etaleBaseChangeHom₁ j t jT tU hsq K) (etaleBaseChangeHom₂ j t jT tU hsq K)
    (etaleBaseChangeHom_comm j t jT tU hsq K)

include hsq in
/-- Cohomology stalks of `t^*` of the cofiber on `Y` vanish at the points of the
open `TU`. -/
theorem etalePulledCofiber_stalk_zero (K : CochainComplex.Plus (EtaleAb U))
    {B : DerivedCategory.Plus (EtaleAb Y)} (g : _ ⟶ B) (h : B ⟶ _)
    (hΔ : Triangle.mk ((etaleDirectImage j AddCommGrpCat.{u}).rightDerivedFunctorPlusUnit.app K)
      g h ∈ distTriang _) (q : ℤ) (y : T) (hy : y ∈ Set.range jT) :
    IsZero ((etaleStalk T y).obj ((DerivedCategory.homologyFunctor (EtaleAb T) q).obj
      (DerivedCategory.Plus.ι.obj ((etaleInverseImage t).rightDerivedFunctorPlus.obj B)))) := by
  have hs : Set.range (etaleResiduePoint T y) ⊆ Set.range jT := by
    rintro _ ⟨s, rfl⟩
    rwa [etaleResiduePoint_apply]
  let l := IsOpenImmersion.lift jT _ hs
  have hl : etaleResiduePoint T y ≫ t = (l ≫ tU) ≫ j := by
    rw [← IsOpenImmersion.lift_fac jT _ hs, Category.assoc, hsq, Category.assoc]
  let G := (DerivedCategory.homologyFunctor (EtaleAb Y) q).obj (DerivedCategory.Plus.ι.obj B)
  have hz : IsZero ((Scheme.pointSmallEtale (etaleResiduePoint T y ≫ t)).sheafFiber.obj G) := by
    rw [hl]
    exact pointSmallEtale_sheafFiber_isZero j _ G
      (etaleOrdinaryRestriction_homology_isZero j (etaleUnitCofiber_zero_on_open j K g h hΔ) q)
  refine hz.of_iso ?_
  exact (etaleStalk T y).mapIso ((DerivedCategory.homologyFunctor (EtaleAb T) q).mapIso
      (iotaRightDerivedIsoOfExact (etaleInverseImage t) B) ≪≫
      (mapDerivedCategoryHomologyIso (etaleInverseImage t) q).app _) ≪≫
    (etaleInverseImageStalkIso t (etaleResiduePoint T y)).app G

/-- The third component of the base-change triangle morphism is an isomorphism once
the first two components are isomorphisms on cohomology stalks at the points of `T`
outside the open. -/
theorem etaleBaseChangeTriangleHom_hom₃_isIso (K : CochainComplex.Plus (EtaleAb U))
    {B : DerivedCategory.Plus (EtaleAb Y)} (g : _ ⟶ B) (h : B ⟶ _)
    (hΔ : Triangle.mk ((etaleDirectImage j AddCommGrpCat.{u}).rightDerivedFunctorPlusUnit.app K)
      g h ∈ distTriang _)
    {BT : DerivedCategory.Plus (EtaleAb T)} (gT : _ ⟶ BT) (hT : BT ⟶ _)
    (hΔT : Triangle.mk ((etaleDirectImage jT AddCommGrpCat.{u}).rightDerivedFunctorPlusUnit.app
      ((etaleInverseImage tU).mapCochainComplexPlus.obj K)) gT hT ∈ distTriang _)
    (hb₁ : ∀ (q : ℤ) (y : T), y ∉ Set.range jT →
      IsIso ((etaleStalk T y).map ((DerivedCategory.homologyFunctor (EtaleAb T) q).map
        (DerivedCategory.Plus.ι.map (etaleBaseChangeHom₁ j t jT tU hsq K)))))
    (hb₂ : ∀ (q : ℤ) (y : T), y ∉ Set.range jT →
      IsIso ((etaleStalk T y).map ((DerivedCategory.homologyFunctor (EtaleAb T) q).map
        (DerivedCategory.Plus.ι.map (etaleBaseChangeHom₂ j t jT tU hsq K))))) :
    IsIso (etaleBaseChangeTriangleHom j t jT tU hsq K g h hΔ gT hT hΔT).hom₃ := by
  let φ := etaleBaseChangeTriangleHom j t jT tU hsq K g h hΔ gT hT hΔT
  have h3 : IsIso (DerivedCategory.Plus.ι.map φ.hom₃) := by
    have := etaleTriangleHom₃_isIso_of_allStalks
      (DerivedCategory.Plus.ι.map_distinguished _
        ((etaleInverseImage t).rightDerivedFunctorPlus.map_distinguished _ hΔ))
      (DerivedCategory.Plus.ι.map_distinguished _ hΔT)
      (DerivedCategory.Plus.ι.mapTriangle.map φ) (Set.range jT)
      (fun q y hy => etalePulledCofiber_stalk_zero j t jT tU hsq K g h hΔ q y hy)
      (fun q y hy => etaleUnitCofiber_stalk_zero jT _ gT hT hΔT q y hy)
      (fun q y hy => by
        change IsIso ((etaleStalk T y).map ((DerivedCategory.homologyFunctor (EtaleAb T) q).map
          (DerivedCategory.Plus.ι.map φ.hom₁)))
        simpa [φ, etaleBaseChangeTriangleHom] using hb₁ q y hy)
      (fun q y hy => by
        change IsIso ((etaleStalk T y).map ((DerivedCategory.homologyFunctor (EtaleAb T) q).map
          (DerivedCategory.Plus.ι.map φ.hom₂)))
        simpa [φ, etaleBaseChangeTriangleHom] using hb₂ q y hy)
    exact this
  exact isIso_of_fully_faithful DerivedCategory.Plus.ι φ.hom₃

end ZInQ.Manuscript.RC.KatoSupport
