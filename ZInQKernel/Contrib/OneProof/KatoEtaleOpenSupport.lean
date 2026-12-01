module

public import ZInQKernel.Contrib.OneProof.KatoEtaleOrdinaryRestriction
public import Mathlib.Algebra.Homology.DerivedCategory.ExactFunctor

/-! The ordinary-to-derived comparison for the arithmetic open is an
isomorphism after restricting back to that open. Thus its actual cofiber
has zero restriction to the open. -/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Functor CategoryTheory.Limits CategoryTheory.Pretriangulated

namespace ZInQ.Manuscript.RC.KatoSupport

universe u

abbrev EtaleAb (X : Scheme.{u}) := Sheaf X.smallEtaleTopology AddCommGrpCat.{u}

local instance (X : Scheme.{u}) : HasDerivedCategory.{u + 1} (EtaleAb X) :=
  HasDerivedCategory.standard _

instance openRestriction_additive {X Y : Scheme.{u}} (j : X ⟶ Y) [IsOpenImmersion j] :
    (etaleOrdinaryRestriction j AddCommGrpCat.{u}).Additive where
  map_add := by
    intro F G a b
    ext V x
    rfl

instance openRestriction_preservesFiniteColimits {X Y : Scheme.{u}} (j : X ⟶ Y)
    [IsOpenImmersion j] : PreservesFiniteColimits (etaleOrdinaryRestriction j AddCommGrpCat.{u}) := by
  let _ := (etaleOrdinaryRestrictionAdjunction j AddCommGrpCat.{u}).isLeftAdjoint
  infer_instance

/-- Restriction of a bounded-below derived étale sheaf to the open,
viewed in the derived category there. -/
def etaleRestrictDerived {X Y : Scheme.{u}} (j : X ⟶ Y) [IsOpenImmersion j] :
    DerivedCategory.Plus (EtaleAb Y) ⥤ DerivedCategory (EtaleAb X) :=
  DerivedCategory.Plus.ι ⋙ (etaleOrdinaryRestriction j AddCommGrpCat.{u}).mapDerivedCategory

local notation "SComplex" => CochainComplex.Plus
local notation "Qp" => DerivedCategory.Plus.Q
local notation "Qd" => DerivedCategory.Q

/-- The comparison on the actual canonical right-derived unit. Naturality
with an injective replacement reduces the localized map to the image of
its augmentation under `j^* j_* ≅ Id`. -/
theorem etaleRestrictDerived_unit_isIso {X Y : Scheme.{u}} (j : X ⟶ Y) [IsOpenImmersion j]
    (K : SComplex (EtaleAb X)) (n : ℤ) [K.obj.IsStrictlyGE n] :
    IsIso ((etaleRestrictDerived j).map
      ((etaleDirectImage j AddCommGrpCat.{u}).rightDerivedFunctorPlusUnit.app K)) := by
  let J := etaleDirectImage j AddCommGrpCat.{u}
  let P := etaleOrdinaryRestriction j AddCommGrpCat.{u}
  let R := etaleRestrictDerived j
  obtain ⟨I, _, a, ha⟩ := CochainComplex.Plus.exists_quasiIso_injective K n
  let L := (InjectiveObject.ι (EtaleAb X)).mapCochainComplexPlus.obj I
  let _ : QuasiIso a.hom := ha
  let _ : IsIso ((Qp).map a) := Localization.inverts _ (CochainComplex.Plus.quasiIso (EtaleAb X)) a ha
  let _ : IsIso (J.rightDerivedFunctorPlusUnit.app L) := by dsimp [L, J]; infer_instance
  let e : J.mapHomologicalComplex (.up ℤ) ⋙ P.mapHomologicalComplex (.up ℤ) ≅
      𝟭 (CochainComplex (EtaleAb X) ℤ) :=
    Functor.mapHomologicalComplexCompIso (etaleDirectImageThenRestrict j AddCommGrpCat.{u}) _ ≪≫
      Functor.mapHomologicalComplexIdIso _ _
  have he := e.hom.naturality a.hom
  have hq : QuasiIso ((P.mapHomologicalComplex (.up ℤ)).map
      (J.mapHomologicalComplex (.up ℤ) |>.map a.hom)) := by
    rw [← quasiIso_iff_comp_right _ (e.hom.app L.obj)]
    rw [show (P.mapHomologicalComplex (.up ℤ)).map
      ((J.mapHomologicalComplex (.up ℤ)).map a.hom) ≫ e.hom.app L.obj =
        e.hom.app K.obj ≫ a.hom from he]
    infer_instance
  let b := J.mapCochainComplexPlus.map a
  have hb : IsIso (R.map ((Qp).map b)) := by
    let e' : Qp ⋙ R ≅ CochainComplex.Plus.ι (EtaleAb Y) ⋙
        (P.mapHomologicalComplex (.up ℤ) ⋙ Qd) := by
      exact (Functor.associator _ _ _).symm ≪≫
        isoWhiskerRight (DerivedCategory.Plus.QCompιIso _) _ ≪≫
        Functor.associator _ _ _ ≪≫ isoWhiskerLeft _ P.mapDerivedCategoryFactors
    have hi : IsIso ((Qd).map ((P.mapHomologicalComplex (.up ℤ)).map b.hom)) :=
      (DerivedCategory.isIso_Q_map_iff_quasiIso _ _).mpr hq
    let _ : IsIso ((CochainComplex.Plus.ι (EtaleAb Y) ⋙
        (P.mapHomologicalComplex (.up ℤ) ⋙ Qd)).map b) := hi
    exact IsIso.of_isIso_fac_right (e'.hom.naturality b)
  have hnat := congrArg R.map (J.rightDerivedFunctorPlusUnit.naturality a)
  simp only [Functor.comp_map, Functor.map_comp] at hnat
  exact IsIso.of_isIso_fac_right hnat.symm

/-- The comparison used in the arithmetic localization triangle becomes an
isomorphism upon restricting to the original full-support open. -/
theorem etaleRestrictDerived_localizationArrow_isIso {X Y : Scheme.{u}} (j : X ⟶ Y)
    [IsOpenImmersion j] (F : EtaleAb X) :
    IsIso ((etaleRestrictDerived j).map (etaleLocalizationArrow j F)) := by
  have h : IsIso ((etaleRestrictDerived j).map (etaleDirectImageToDerived j F)) := by
    let _ : (etaleSheafInDegreeZero X F).obj.IsStrictlyGE (0 : ℤ) := by
      unfold etaleSheafInDegreeZero
      infer_instance
    exact etaleRestrictDerived_unit_isIso j (etaleSheafInDegreeZero X F) 0
  rw [etaleLocalizationArrow, Functor.map_comp]
  infer_instance

/-- Exact open restriction preserves the localization triangle. Its
actual cofiber, not an independently supplied boundary, restricts to zero. -/
theorem etaleLocalizationCofiber_zero_on_open {X Y : Scheme.{u}} (j : X ⟶ Y)
    [IsOpenImmersion j] (F : EtaleAb X)
    {B : DerivedCategory.Plus (EtaleAb Y)}
    (g : _ ⟶ B) (h : B ⟶ _)
    (hT : Triangle.mk (etaleLocalizationArrow j F) g h ∈ distTriang _) :
    IsZero ((etaleRestrictDerived j).obj B) := by
  let R := etaleRestrictDerived j
  let T := Triangle.mk (etaleLocalizationArrow j F) g h
  let _ : R.CommShift ℤ := by dsimp [R, etaleRestrictDerived]; infer_instance
  let _ : R.IsTriangulated := by dsimp [R, etaleRestrictDerived]; infer_instance
  exact (R.mapTriangle.obj T).isZero₃_of_isIso₁ (R.map_distinguished T hT)
    (etaleRestrictDerived_localizationArrow_isIso j F)

open NumberField in
/-- In K16 take `M = N*d`: the boundary of the literal arrow from
`j_* F[0]` to `Rj_* F` has zero restriction to `Spec 𝓞_K[1/(2M)]`. -/
theorem katoFullLocalizationCofiber_zero_on_open (K : Type u) [Field K] (M : ℕ)
    (F : EtaleAb (Spec (CommRingCat.of (Localization.Away ((2 : 𝓞 K) * (M : 𝓞 K))))))
    {B : DerivedCategory.Plus
      (EtaleAb (Spec (CommRingCat.of (Localization.Away (2 : 𝓞 K)))))}
    (g : _ ⟶ B) (h : B ⟶ _)
    (hT : Triangle.mk (katoFullLocalizationArrow K M F) g h ∈ distTriang _) :
    IsZero ((etaleRestrictDerived (katoFullOpen K M)).obj B) :=
  etaleLocalizationCofiber_zero_on_open (katoFullOpen K M) F g h hT

open NumberField in
/-- The closed complement and the full-support open have disjoint images
in the dyadic open. This is about the actual arithmetic scheme maps. -/
theorem katoFullOpen_disjoint_oddClosed (K : Type u) [Field K] [NumberField K]
    (M : ℕ) [NeZero M] : Disjoint (Set.range (katoFullOpen K M))
      (Set.range (oddClosedImmersion K M)) := by
  rw [Set.disjoint_left]
  rintro _ ⟨x, rfl⟩ ⟨z, hz⟩
  let d := Spec.map (CommRingCat.ofHom (algebraMap (𝓞 K) (Localization.Away (2 : 𝓞 K))))
  have hx : (katoFullOpen K M ≫ d) x ∈
      (PrimeSpectrum.basicOpen ((2 : 𝓞 K) * (M : 𝓞 K)) : Set (PrimeSpectrum (𝓞 K))) := by
    change (katoFullOpen K M ≫ Spec.map (CommRingCat.ofHom
      (algebraMap (𝓞 K) (Localization.Away (2 : 𝓞 K))))) x ∈ _
    rw [katoFullOpen_comp]
    have hr := PrimeSpectrum.localization_away_comap_range
      (Localization.Away ((2 : 𝓞 K) * (M : 𝓞 K))) ((2 : 𝓞 K) * (M : 𝓞 K))
    exact hr ▸ (show (Spec.map (CommRingCat.ofHom (algebraMap (𝓞 K)
      (Localization.Away ((2 : 𝓞 K) * (M : 𝓞 K)))))) x ∈ _ from ⟨x, rfl⟩)
  have hz' : (oddClosedImmersion K M ≫ d) z ∈ oddClosedSupport K M := by
    change (Spec.map (CommRingCat.ofHom (oddClosedQuotientMap K M)) ≫
      Spec.map (CommRingCat.ofHom (algebraMap (𝓞 K) (Localization.Away (2 : 𝓞 K))))) z ∈ _
    rw [← Spec.map_comp, ← oddClosedQuotientMap_range]
    exact ⟨z, rfl⟩
  rw [oddClosedSupport_eq_sdiff] at hz'
  have he : d ((oddClosedImmersion K M) z) = d ((katoFullOpen K M) x) := congrArg (fun p => d p) hz
  have hs := congrArg (fun p : PrimeSpectrum (𝓞 K) =>
    p ∈ (PrimeSpectrum.basicOpen ((2 : 𝓞 K) * (M : 𝓞 K)) : Set (PrimeSpectrum (𝓞 K)))) he
  exact hz'.2 (hs.mpr hx)

/-- A sheaf of abelian groups has zero sections on an empty étale scheme:
the empty family of maps covers it. -/
theorem etaleSectionsZeroOfEmpty {X : Scheme.{u}} (F : EtaleAb X) (V : X.Etale)
    (hV : IsEmpty V.left) : IsZero (F.obj.obj (Opposite.op V)) := by
  let f : ∀ i : PEmpty.{1}, (fun _ : PEmpty.{1} => V) i ⟶ V := fun i => i.elim
  have hc : Sieve.ofArrows _ f ∈ X.smallEtaleTopology V :=
    (Scheme.ofArrows_mem_smallEtaleTopology_iff f).mpr (Set.eq_univ_of_forall (fun x => (hV.false x).elim))
  have hS : (⊥ : Sieve V) ∈ X.smallEtaleTopology V := by
    have hs : Sieve.ofArrows _ f = ⊥ := by
      apply le_antisymm _ bot_le
      intro W g hg
      rw [Sieve.mem_ofArrows_iff] at hg
      obtain ⟨i, _, _⟩ := hg
      exact i.elim
    exact hs ▸ hc
  let A := F.obj.obj (Opposite.op V)
  let P := F.obj ⋙ coyoneda.obj (Opposite.op A)
  let e : Presieve.FamilyOfElements P ((⊥ : Sieve V) : Presieve V) := fun _ _ h => False.elim h
  have he : e.Compatible := by intro _ _ _ _ _ _ _ h; exact h.elim
  obtain ⟨a, _, ha⟩ := F.property A _ hS e he
  have hv (t : A ⟶ A) : e.IsAmalgamation t := by intro _ _ h; exact h.elim
  exact (IsZero.iff_id_eq_zero _).mpr ((ha _ (hv (𝟙 A))).trans (ha _ (hv 0)).symm)

open NumberField in
/-- The direct image from the actual closed complement has zero restriction
on the full-support open, checked on each of its étale neighborhoods. -/
theorem katoOddDirectImage_zero_on_fullOpen (K : Type u) [Field K] [NumberField K]
    (M : ℕ) [NeZero M]
    (F : EtaleAb (Spec (CommRingCat.of (𝓞 K ⧸ oddClosedIdeal K M)))) :
    IsZero ((etaleOrdinaryRestriction (katoFullOpen K M) AddCommGrpCat.{u}).obj
      ((katoOddDirectImage K M).obj F)) := by
  let j := katoFullOpen K M
  let i := oddClosedImmersion K M
  let G := (etaleOrdinaryRestriction j AddCommGrpCat.{u}).obj ((etaleDirectImage i AddCommGrpCat.{u}).obj F)
  change IsZero G
  apply (IsZero.iff_id_eq_zero _).mpr
  ext : 2
  funext V
  let W := (etalePostcompose j).obj V.unop
  let W' := (etaleBaseChange i).obj W
  have hw : IsEmpty W'.left := by
    change IsEmpty ↑(pullback (V.unop.hom ≫ j) i)
    apply Scheme.isEmpty_pullback_iff.mpr
    apply Disjoint.mono_left _ (katoFullOpen_disjoint_oddClosed K M)
    rintro _ ⟨x, rfl⟩
    exact ⟨V.unop.hom x, rfl⟩
  have hz := etaleSectionsZeroOfEmpty F W' hw
  exact hz.eq_of_src _ _

end ZInQ.Manuscript.RC.KatoSupport
