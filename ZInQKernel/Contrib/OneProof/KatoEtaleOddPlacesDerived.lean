module

public import ZInQKernel.Contrib.OneProof.KatoEtaleOddPlaces
public import Mathlib.Algebra.Homology.HomologicalComplexAbelian
public import Mathlib.Algebra.Homology.HomologicalComplexBiprod

/-! Derived support recovery over the odd places and the resulting splitting of
derived global sections as a finite direct sum over those places. -/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace ZInQ.Manuscript.RC.KatoSupport

universe u

local instance etaleOddPlacesDerivedCategory (X : Scheme.{u}) :
    HasDerivedCategory.{u + 1} (EtaleAb X) :=
  HasDerivedCategory.standard _

local instance etaleOddPlacesDerivedAb : HasDerivedCategory.{u + 1} AddCommGrpCat.{u} :=
  HasDerivedCategory.standard _

local instance etaleAbHasFiniteBiproducts (X : Scheme.{u}) : HasFiniteBiproducts (EtaleAb X) :=
  Abelian.hasFiniteBiproducts

local instance etaleComplexHasFiniteBiproducts (X : Scheme.{u}) :
    HasFiniteBiproducts (CochainComplex (EtaleAb X) ℤ) :=
  Abelian.hasFiniteBiproducts

set_option backward.isDefEq.respectTransparency false in
/-- Additive functors preserve finite biproducts of any universe level. -/
theorem preservesBiproduct_of_additive {C D : Type*} [Category C] [Category D] [Preadditive C]
    [Preadditive D] (F : C ⥤ D) [F.Additive] {J : Type*} [Fintype J] (f : J → C) :
    PreservesBiproduct f F where
  preserves hb := ⟨isBilimitOfTotal _ (by
    simp_rw [F.mapBicone_π, F.mapBicone_ι, ← F.map_comp]
    erw [← F.map_sum, ← F.map_id, IsBilimit.total hb])⟩

instance etaleDerivedGamma_additive (X : Scheme.{u}) : (etaleDerivedGamma X).Additive := by
  dsimp only [etaleDerivedGamma]
  infer_instance

section Family

variable {U Y : Scheme.{u}} (j : U ⟶ Y) [IsOpenImmersion j]
  {ι : Type u} {Z : ι → Scheme.{u}} (i : ∀ v, Z v ⟶ Y)
  (hclosed : ∀ v, IsClosed (Set.range (i v)))
  (hcover : Set.range j ∪ ⋃ v, Set.range (i v) = Set.univ)
  (hdisj : Pairwise fun v w => Disjoint (Set.range (i v)) (Set.range (i w)))
  (hU : ∀ v, Disjoint (Set.range j) (Set.range (i v)))

include hclosed hcover hdisj hU in
/-- With the cited full faithfulness at each point, each direct image in the
family preserves epimorphisms; this is checked on stalks. -/
theorem etaleDirectImage_preservesEpimorphisms_of_family (v : ι)
    [(etaleDirectImage (i v) AddCommGrpCat.{u}).Full]
    [(etaleDirectImage (i v) AddCommGrpCat.{u}).Faithful] :
    (etaleDirectImage (i v) AddCommGrpCat.{u}).PreservesEpimorphisms where
  preserves {H H'} φ _ := by
    let Ω : U ⊕ (Σ v, Z v) → Type u := Sum.elim (fun x => SeparableClosure (U.residueField x))
      (fun p => SeparableClosure ((Z p.1).residueField p.2))
    let _ : ∀ p, Field (Ω p) := fun p => match p with
      | .inl x => (inferInstance : Field (SeparableClosure (U.residueField x)))
      | .inr p => (inferInstance : Field (SeparableClosure ((Z p.1).residueField p.2)))
    let _ : ∀ p, IsSepClosed (Ω p) := fun p => match p with
      | .inl x => (inferInstance : IsSepClosed (SeparableClosure (U.residueField x)))
      | .inr p => (inferInstance : IsSepClosed (SeparableClosure ((Z p.1).residueField p.2)))
    let s : ∀ p, Spec (.of (Ω p)) ⟶ Y := fun p => match p with
      | .inl x => etaleResiduePoint U x ≫ j
      | .inr p => etaleResiduePoint (Z p.1) p.2 ≫ i p.1
    have hs : ⋃ p, Set.range (s p) = Set.univ := by
      apply Set.eq_univ_of_forall
      intro y
      rw [Set.mem_iUnion]
      have hy : y ∈ Set.range j ∪ ⋃ v, Set.range (i v) := by rw [hcover]; trivial
      rcases hy with ⟨x, rfl⟩ | hy
      · refine ⟨.inl x, default, ?_⟩
        change j (etaleResiduePoint U x default) = j x
        rw [etaleResiduePoint_apply]
      · obtain ⟨v, z, rfl⟩ := Set.mem_iUnion.mp hy
        refine ⟨.inr ⟨v, z⟩, default, ?_⟩
        change i v (etaleResiduePoint (Z v) z default) = i v z
        rw [etaleResiduePoint_apply]
    rw [((Scheme.isConservative_pointSmallEtale s hs).jointlyReflectEpimorphisms
      AddCommGrpCat.{u}).epi_iff]
    rintro ⟨Φ, ⟨p⟩⟩
    cases p with
    | inl x =>
      change Epi ((Scheme.pointSmallEtale (etaleResiduePoint U x ≫ j)).sheafFiber.map
        ((etaleDirectImage (i v) AddCommGrpCat.{u}).map φ))
      exact (pointSmallEtale_sheafFiber_isZero j _ _
        (etaleDirectImage_zero_on_disjoint j (i v) (hU v) H')).epi _
    | inr p =>
      obtain ⟨w, z⟩ := p
      change Epi ((Scheme.pointSmallEtale (etaleResiduePoint (Z w) z ≫ i w)).sheafFiber.map
        ((etaleDirectImage (i v) AddCommGrpCat.{u}).map φ))
      by_cases hw : w = v
      · subst hw
        let adj := etaleInverseImageAdjunction (i w)
        let e := etaleInverseImageStalkIso (i w) (etaleResiduePoint (Z w) z)
        let Φz := (Scheme.pointSmallEtale (etaleResiduePoint (Z w) z)).sheafFiber
          (A := AddCommGrpCat.{u})
        have hε : adj.counit.app H ≫ φ = (etaleInverseImage (i w)).map
            ((etaleDirectImage (i w) AddCommGrpCat.{u}).map φ) ≫ adj.counit.app H' :=
          (adj.counit.naturality φ).symm
        have h1 : Φz.map (adj.counit.app H) ≫ Φz.map φ ≫ inv (Φz.map (adj.counit.app H')) =
            Φz.map ((etaleInverseImage (i w)).map
              ((etaleDirectImage (i w) AddCommGrpCat.{u}).map φ)) := by
          rw [← Φz.map_comp_assoc, hε, Φz.map_comp_assoc, IsIso.hom_inv_id, Category.comp_id]
        have h : (Scheme.pointSmallEtale (etaleResiduePoint (Z w) z ≫ i w)).sheafFiber.map
            ((etaleDirectImage (i w) AddCommGrpCat.{u}).map φ) =
            e.inv.app _ ≫ (Φz.map (adj.counit.app H) ≫ Φz.map φ ≫
              inv (Φz.map (adj.counit.app H'))) ≫ e.hom.app _ := by
          rw [h1]
          change _ = e.inv.app _ ≫ (etaleInverseImage (i w) ⋙ Φz).map
            ((etaleDirectImage (i w) AddCommGrpCat.{u}).map φ) ≫ e.hom.app _
          rw [e.hom.naturality, Iso.inv_hom_id_app_assoc]
        have : Epi (Φz.map φ) := by
          dsimp only [Φz]
          infer_instance
        rw [h]
        infer_instance
      · apply IsZero.epi
        apply pointSmallEtale_directImage_isZero_of_not_mem (i v) (hclosed v)
        intro t ht
        have h1 : (etaleResiduePoint (Z w) z ≫ i w) t ∈ Set.range (i w) := ⟨_, rfl⟩
        exact Set.disjoint_left.mp (hdisj hw) h1 ht

variable [Fintype ι] [DecidableEq ι]
  [∀ v, (etaleDirectImage (i v) AddCommGrpCat.{u}).Full]
  [∀ v, (etaleDirectImage (i v) AddCommGrpCat.{u}).Faithful]
  [∀ v, (etaleDirectImage (i v) AddCommGrpCat.{u}).PreservesEpimorphisms]

include hclosed hcover hdisj hU in
/-- Derived support recovery over the family: for a complex whose cohomology
sheaves vanish on `U`, the sum of the derived units is an isomorphism. -/
theorem etaleDerived_biproductUnit_isIso (B : DerivedCategory (EtaleAb Y))
    (hB : ∀ q : ℤ, IsZero ((etaleOrdinaryRestriction j AddCommGrpCat.{u}).obj
      ((DerivedCategory.homologyFunctor (EtaleAb Y) q).obj B))) :
    IsIso (biproduct.lift (fun v =>
      (NatTrans.mapDerivedCategory (etaleInverseImageAdjunction (i v)).unit).app B)) := by
  let T : ι → EtaleAb Y ⥤ EtaleAb Y := fun v =>
    etaleInverseImage (i v) ⋙ etaleDirectImage (i v) AddCommGrpCat.{u}
  let η : ∀ v, 𝟭 _ ⟶ T v := fun v => (etaleInverseImageAdjunction (i v)).unit
  let K := DerivedCategory.Q.objPreimage B
  let e : DerivedCategory.Q.obj K ≅ B := DerivedCategory.Q.objObjPreimageIso B
  have hsheaf : ∀ q : ℤ, IsIso (biproduct.lift (fun v => (η v).app (K.homology q))) := by
    intro q
    have hK : IsZero ((etaleOrdinaryRestriction j AddCommGrpCat.{u}).obj (K.homology q)) := by
      refine (hB q).of_iso ((etaleOrdinaryRestriction j AddCommGrpCat.{u}).mapIso ?_)
      exact ((DerivedCategory.homologyFunctorFactors _ q).app K).symm ≪≫
        (DerivedCategory.homologyFunctor _ q).mapIso e
    have hp := etale_piUnit_isIso_of_restriction_zero j i hclosed hcover hdisj hU _ hK
    have hc : biproduct.lift (fun v => (η v).app (K.homology q)) ≫
        (biproduct.isoProduct _).hom = Pi.lift (fun v => (η v).app (K.homology q)) := by
      apply Pi.hom_ext
      intro v
      simp [biproduct.isoProduct_hom]
    have : IsIso (biproduct.lift (fun v => (η v).app (K.homology q)) ≫
        (biproduct.isoProduct _).hom) := by rw [hc]; exact hp
    exact IsIso.of_isIso_comp_right _ (biproduct.isoProduct _).hom
  let g : ∀ v, ((𝟭 (EtaleAb Y)).mapHomologicalComplex (ComplexShape.up ℤ)).obj K ⟶
      ((T v).mapHomologicalComplex (ComplexShape.up ℤ)).obj K :=
    fun v => (NatTrans.mapHomologicalComplex (η v) (ComplexShape.up ℤ)).app K
  have hq : QuasiIso (biproduct.lift g) := by
    rw [quasiIso_iff]
    intro q
    rw [quasiIsoAt_iff_isIso_homologyMap]
    let Hq := HomologicalComplex.homologyFunctor (EtaleAb Y) (ComplexShape.up ℤ) q
    have : PreservesBiproduct (fun v => ((T v).mapHomologicalComplex (ComplexShape.up ℤ)).obj K)
        (HomologicalComplex.homologyFunctor (EtaleAb Y) (ComplexShape.up ℤ) q) :=
      preservesBiproduct_of_additive _ _
    have h1 := biproduct.map_lift_mapBiprod Hq _ g
    let α : Hq.obj (((𝟭 (EtaleAb Y)).mapHomologicalComplex (ComplexShape.up ℤ)).obj K) ⟶
        K.homology q := ((K.sc q).mapHomologyIso (𝟭 _)).hom
    let β : ∀ v, (T v).obj (K.homology q) ⟶
        Hq.obj (((T v).mapHomologicalComplex (ComplexShape.up ℤ)).obj K) :=
      fun v => ((K.sc q).mapHomologyIso (T v)).inv
    have hα : IsIso α := ((K.sc q).mapHomologyIso (𝟭 _)).isIso_hom
    have hβ : ∀ v, IsIso (β v) := fun v => ((K.sc q).mapHomologyIso (T v)).isIso_inv
    have h2 : (biproduct.lift fun v => Hq.map (g v)) =
        α ≫ biproduct.lift (fun v => (η v).app (K.homology q)) ≫ biproduct.map β := by
      apply biproduct.hom_ext
      intro v
      rw [biproduct.lift_π, Category.assoc, Category.assoc, biproduct.map_π,
        biproduct.lift_π_assoc]
      exact ShortComplex.homologyMap_mapNatTrans (K.sc q) (η v)
    have : IsIso (biproduct.lift fun v => Hq.map (g v)) := by
      rw [h2]
      have := hsheaf q
      have : IsIso (biproduct.map β) := (biproduct.mapIso (fun v => asIso (β v))).isIso_hom
      infer_instance
    have : IsIso (Hq.map (biproduct.lift g) ≫ (Hq.mapBiproduct _).hom) := by rw [h1]; infer_instance
    exact IsIso.of_isIso_comp_right (Hq.map (biproduct.lift g)) (Hq.mapBiproduct _).hom
  have hQ : IsIso (DerivedCategory.Q.map (biproduct.lift g)) :=
    (DerivedCategory.isIso_Q_map_iff_quasiIso _ _).mpr hq
  let u : ∀ v, (𝟭 (EtaleAb Y)).mapDerivedCategory ⟶ (T v).mapDerivedCategory :=
    fun v => NatTrans.mapDerivedCategory (η v)
  have hK : IsIso (biproduct.lift (fun v => (u v).app (DerivedCategory.Q.obj K))) := by
    let F0 : (𝟭 (EtaleAb Y)).mapDerivedCategory.obj (DerivedCategory.Q.obj K) ⟶
        DerivedCategory.Q.obj (((𝟭 (EtaleAb Y)).mapHomologicalComplex (ComplexShape.up ℤ)).obj K) :=
      (𝟭 (EtaleAb Y)).mapDerivedCategoryFactors.hom.app K
    let Fv : ∀ v, DerivedCategory.Q.obj (((T v).mapHomologicalComplex (ComplexShape.up ℤ)).obj K) ⟶
        (T v).mapDerivedCategory.obj (DerivedCategory.Q.obj K) :=
      fun v => (T v).mapDerivedCategoryFactors.inv.app K
    have hF0 : IsIso F0 := by dsimp only [F0]; infer_instance
    have hFv : ∀ v, IsIso (Fv v) := fun v => by dsimp only [Fv]; infer_instance
    have h3 : biproduct.lift (fun v => (u v).app (DerivedCategory.Q.obj K)) =
        F0 ≫ biproduct.lift (fun v => DerivedCategory.Q.map (g v)) ≫ biproduct.map Fv := by
      apply biproduct.hom_ext
      intro v
      rw [biproduct.lift_π, Category.assoc, Category.assoc, biproduct.map_π,
        biproduct.lift_π_assoc]
      exact NatTrans.mapDerivedCategory_app_Q_obj (η v) K
    have : PreservesBiproduct (fun v => ((T v).mapHomologicalComplex (ComplexShape.up ℤ)).obj K)
        (DerivedCategory.Q (C := EtaleAb Y)) := preservesBiproduct_of_additive _ _
    have h4 := biproduct.map_lift_mapBiprod DerivedCategory.Q _ g
    have : IsIso (biproduct.lift fun v => DerivedCategory.Q.map (g v)) := by
      rw [← h4]; infer_instance
    rw [h3]
    have : IsIso (biproduct.map Fv) := (biproduct.mapIso (fun v => asIso (Fv v))).isIso_hom
    infer_instance
  have h5 : biproduct.lift (fun v => (u v).app B) =
      (𝟭 (EtaleAb Y)).mapDerivedCategory.map e.inv ≫
        biproduct.lift (fun v => (u v).app (DerivedCategory.Q.obj K)) ≫
          biproduct.map (fun v => (T v).mapDerivedCategory.map e.hom) := by
    apply biproduct.hom_ext
    intro v
    rw [biproduct.lift_π, Category.assoc, Category.assoc, biproduct.map_π, biproduct.lift_π_assoc,
      ← (u v).naturality e.hom, ← Functor.map_comp_assoc, Iso.inv_hom_id,
      CategoryTheory.Functor.map_id, Category.id_comp]
  change IsIso (biproduct.lift (fun v => (u v).app B))
  rw [h5]
  have : IsIso (biproduct.map fun v => (T v).mapDerivedCategory.map e.hom) :=
    (biproduct.mapIso (fun v => (T v).mapDerivedCategory.mapIso e)).isIso_hom
  infer_instance

include hclosed hcover hdisj hU in
/-- A complex whose cohomology sheaves vanish on `U` is the finite direct sum over
the family of the derived direct images of its derived inverse images. -/
def etaleCofiberSplitIso (B : DerivedCategory.Plus (EtaleAb Y))
    (hB : ∀ q : ℤ, IsZero ((etaleOrdinaryRestriction j AddCommGrpCat.{u}).obj
      ((DerivedCategory.homologyFunctor (EtaleAb Y) q).obj (DerivedCategory.Plus.ι.obj B)))) :
    B ≅ ⨁ (fun v => (etaleDerivedDirectImage (i v)).obj
      ((etaleInverseImage (i v)).rightDerivedFunctorPlus.obj B)) := by
  let W : ι → DerivedCategory.Plus (EtaleAb Y) := fun v =>
    (etaleDerivedDirectImage (i v)).obj ((etaleInverseImage (i v)).rightDerivedFunctorPlus.obj B)
  let c : ∀ v, DerivedCategory.Plus.ι.obj (W v) ≅
      (etaleInverseImage (i v) ⋙ etaleDirectImage (i v) AddCommGrpCat.{u}).mapDerivedCategory.obj
        (DerivedCategory.Plus.ι.obj B) := fun v =>
    iotaRightDerivedIsoOfExact (etaleDirectImage (i v) AddCommGrpCat.{u}) _ ≪≫
      (etaleDirectImage (i v) AddCommGrpCat.{u}).mapDerivedCategory.mapIso
        (iotaRightDerivedIsoOfExact (etaleInverseImage (i v)) B) ≪≫
      (Functor.mapDerivedCategoryCompIso (etaleInverseImage (i v))
        (etaleDirectImage (i v) AddCommGrpCat.{u})).app _
  have hu := etaleDerived_biproductUnit_isIso j i hclosed hcover hdisj hU
    (DerivedCategory.Plus.ι.obj B) hB
  have : PreservesBiproduct W (DerivedCategory.Plus.ι (C := EtaleAb Y)) :=
    preservesBiproduct_of_additive _ _
  exact DerivedCategory.Plus.ι.preimageIso
    (((Functor.mapDerivedCategoryIdIso _).app _).symm ≪≫
      @asIso _ _ _ _ _ hu ≪≫
      biproduct.mapIso (fun v => (c v).symm) ≪≫
      (DerivedCategory.Plus.ι.mapBiproduct W).symm)

include hclosed hcover hdisj hU in
/-- Derived global sections over `Y` of a complex whose cohomology sheaves vanish
on `U` split as the finite direct sum over the family of derived sections of its
derived inverse images. -/
def etaleGammaBiproductOfFamily (B : DerivedCategory.Plus (EtaleAb Y))
    (hB : ∀ q : ℤ, IsZero ((etaleOrdinaryRestriction j AddCommGrpCat.{u}).obj
      ((DerivedCategory.homologyFunctor (EtaleAb Y) q).obj (DerivedCategory.Plus.ι.obj B)))) :
    (etaleDerivedGamma Y).obj B ≅ ⨁ (fun v => (etaleDerivedGamma (Z v)).obj
      ((etaleInverseImage (i v)).rightDerivedFunctorPlus.obj B)) := by
  let W : ι → DerivedCategory.Plus (EtaleAb Y) := fun v =>
    (etaleDerivedDirectImage (i v)).obj ((etaleInverseImage (i v)).rightDerivedFunctorPlus.obj B)
  let c : ∀ v, DerivedCategory.Plus.ι.obj (W v) ≅
      (etaleInverseImage (i v) ⋙ etaleDirectImage (i v) AddCommGrpCat.{u}).mapDerivedCategory.obj
        (DerivedCategory.Plus.ι.obj B) := fun v =>
    iotaRightDerivedIsoOfExact (etaleDirectImage (i v) AddCommGrpCat.{u}) _ ≪≫
      (etaleDirectImage (i v) AddCommGrpCat.{u}).mapDerivedCategory.mapIso
        (iotaRightDerivedIsoOfExact (etaleInverseImage (i v)) B) ≪≫
      (Functor.mapDerivedCategoryCompIso (etaleInverseImage (i v))
        (etaleDirectImage (i v) AddCommGrpCat.{u})).app _
  have hu := etaleDerived_biproductUnit_isIso j i hclosed hcover hdisj hU
    (DerivedCategory.Plus.ι.obj B) hB
  have : PreservesBiproduct W (DerivedCategory.Plus.ι (C := EtaleAb Y)) :=
    preservesBiproduct_of_additive _ _
  have : PreservesBiproduct W (etaleDerivedGamma Y) := preservesBiproduct_of_additive _ _
  let eB : B ≅ ⨁ W := DerivedCategory.Plus.ι.preimageIso
    (((Functor.mapDerivedCategoryIdIso _).app _).symm ≪≫
      @asIso _ _ _ _ _ hu ≪≫
      biproduct.mapIso (fun v => (c v).symm) ≪≫
      (DerivedCategory.Plus.ι.mapBiproduct W).symm)
  exact (etaleDerivedGamma Y).mapIso eB ≪≫ (etaleDerivedGamma Y).mapBiproduct W ≪≫
    biproduct.mapIso (fun v => (etaleDerivedDirectImageGammaIsoGeneral (i v)).app _)

end Family

section OddPlacesDerived

open NumberField CategoryTheory.Pretriangulated

variable (K : Type u) [Field K] [NumberField K] (M : ℕ) [NeZero M]

/-- K16 third term, place by place (Stacks Tag 04CA at each odd place):
derived global sections on `Spec 𝓞_K[1/2]` of the actual cofiber of
`j_* F[0] ⟶ Rj_* F` are the direct sum over the odd deleted places of derived
sections at those points. -/
def katoLocalizationCofiberSectionsSplit
    [∀ v, (etaleDirectImage (oddPlaceImmersion K M v) AddCommGrpCat.{u}).Full]
    [∀ v, (etaleDirectImage (oddPlaceImmersion K M v) AddCommGrpCat.{u}).Faithful]
    (F : EtaleAb (Spec (CommRingCat.of (Localization.Away ((2 : 𝓞 K) * (M : 𝓞 K))))))
    {B : DerivedCategory.Plus
      (EtaleAb (Spec (CommRingCat.of (Localization.Away (2 : 𝓞 K)))))}
    (g : _ ⟶ B) (h : B ⟶ _)
    (hT : Triangle.mk (katoFullLocalizationArrow K M F) g h ∈ distTriang _) :
    (etaleDerivedGamma _).obj B ≅ ⨁ (fun v : oddClosedSupport K M =>
      (etaleDerivedGamma _).obj ((etaleInverseImage (oddPlaceImmersion K M v)).rightDerivedFunctorPlus.obj B)) := by
  classical
  let _ := Fintype.ofFinite (oddClosedSupport K M)
  have := fun v => etaleDirectImage_preservesEpimorphisms_of_family (katoFullOpen K M)
    (oddPlaceImmersion K M) (oddPlaceImmersion_isClosed_range K M)
    (katoFullOpen_union_oddPlaces K M) (oddPlaceImmersion_pairwise_disjoint K M)
    (katoFullOpen_disjoint_oddPlace K M) v
  exact etaleGammaBiproductOfFamily (katoFullOpen K M) (oddPlaceImmersion K M)
    (oddPlaceImmersion_isClosed_range K M) (katoFullOpen_union_oddPlaces K M)
    (oddPlaceImmersion_pairwise_disjoint K M) (katoFullOpen_disjoint_oddPlace K M) B
    (fun q => etaleOrdinaryRestriction_homology_isZero _
      (katoFullLocalizationCofiber_zero_on_open K M F g h hT) q)

end OddPlacesDerived

end ZInQ.Manuscript.RC.KatoSupport
