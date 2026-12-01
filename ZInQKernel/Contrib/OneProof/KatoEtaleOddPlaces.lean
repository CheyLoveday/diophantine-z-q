module

public import ZInQKernel.Contrib.OneProof.KatoEtaleClosedSections

/-! Support recovery over a finite family of closed points. A sheaf whose
restriction to the full-support open vanishes is the product of its pieces
at the individual closed points; the only cited input is Stacks Tag 04CA for
each point. -/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace ZInQ.Manuscript.RC.KatoSupport

universe u

/-- A map to a product is an isomorphism when one component is and all other
factors are zero. -/
theorem isIso_pi_lift_of_single {C : Type*} [Category C] [HasZeroMorphisms C] {ι : Type*}
    {X : C} {Y : ι → C} [HasProduct Y] (f : ∀ w, X ⟶ Y w) (v : ι) [IsIso (f v)]
    (hz : ∀ w, w ≠ v → IsZero (Y w)) : IsIso (Pi.lift f) := by
  classical
  refine ⟨⟨Pi.π Y v ≫ inv (f v), ?_, ?_⟩⟩
  · simp
  · apply Pi.hom_ext
    intro w
    by_cases h : w = v
    · subst h
      simp
    · exact (hz w h).eq_of_tgt _ _

theorem isZero_pi_of_isZero {C : Type*} [Category C] [HasZeroMorphisms C] {ι : Type*}
    {Y : ι → C} [HasProduct Y] (h : ∀ w, IsZero (Y w)) : IsZero (∏ᶜ Y) := by
  rw [IsZero.iff_id_eq_zero]
  apply Pi.hom_ext
  intro w
  exact (h w).eq_of_tgt _ _

/-- Direct image along `i` restricts to zero on any étale map whose image is
disjoint from the image of `i`. -/
theorem etaleDirectImage_zero_on_disjoint {U Z Y : Scheme.{u}} (j : U ⟶ Y) [Etale j]
    (i : Z ⟶ Y) (h : Disjoint (Set.range j) (Set.range i)) (H : EtaleAb Z) :
    IsZero ((etaleOrdinaryRestriction j AddCommGrpCat.{u}).obj
      ((etaleDirectImage i AddCommGrpCat.{u}).obj H)) := by
  apply (IsZero.iff_id_eq_zero _).mpr
  ext : 2
  funext V
  let W := (etalePostcompose j).obj V.unop
  let W' := (etaleBaseChange i).obj W
  have hw : IsEmpty W'.left := by
    change IsEmpty ↑(pullback (V.unop.hom ≫ j) i)
    apply Scheme.isEmpty_pullback_iff.mpr
    apply Disjoint.mono_left _ h
    rintro _ ⟨x, rfl⟩
    exact ⟨V.unop.hom x, rfl⟩
  exact (etaleSectionsZeroOfEmpty H W' hw).eq_of_src _ _

/-- Stalks of a direct image vanish at geometric points outside its closed image. -/
theorem pointSmallEtale_directImage_isZero_of_not_mem {Z Y : Scheme.{u}} (i : Z ⟶ Y)
    (hc : IsClosed (Set.range i)) {Ω : Type u} [Field Ω] [IsSepClosed Ω]
    (s : Spec (.of Ω) ⟶ Y) (hs : ∀ t, s t ∉ Set.range i) (H : EtaleAb Z) :
    IsZero ((Scheme.pointSmallEtale s).sheafFiber.obj
      ((etaleDirectImage i AddCommGrpCat.{u}).obj H)) := by
  let O : Y.Opens := ⟨(Set.range i)ᶜ, hc.isOpen_compl⟩
  have hO : Set.range O.ι = (Set.range i)ᶜ := Scheme.Opens.range_ι O
  have hsr : Set.range s ⊆ Set.range O.ι := by
    rintro _ ⟨t, rfl⟩
    rw [hO]
    exact hs t
  rw [← IsOpenImmersion.lift_fac O.ι s hsr]
  apply pointSmallEtale_sheafFiber_isZero O.ι
  apply etaleDirectImage_zero_on_disjoint
  rw [hO]
  exact disjoint_compl_left

/-- Support recovery over a finite family of closed maps with disjoint closed
images which, together with an open `U`, cover `Y`: a sheaf with zero
restriction to `U` is the product of the direct images of its inverse images. -/
theorem etale_piUnit_isIso_of_restriction_zero {U Y : Scheme.{u}} (j : U ⟶ Y)
    [IsOpenImmersion j] {ι : Type u} [Fintype ι] [DecidableEq ι] {Z : ι → Scheme.{u}}
    (i : ∀ v, Z v ⟶ Y) (hclosed : ∀ v, IsClosed (Set.range (i v)))
    (hcover : Set.range j ∪ ⋃ v, Set.range (i v) = Set.univ)
    (hdisj : Pairwise fun v w => Disjoint (Set.range (i v)) (Set.range (i w)))
    (hU : ∀ v, Disjoint (Set.range j) (Set.range (i v)))
    [∀ v, (etaleDirectImage (i v) AddCommGrpCat.{u}).Full]
    [∀ v, (etaleDirectImage (i v) AddCommGrpCat.{u}).Faithful]
    (G : EtaleAb Y) (hG : IsZero ((etaleOrdinaryRestriction j AddCommGrpCat.{u}).obj G)) :
    IsIso (Pi.lift (fun v => (etaleInverseImageAdjunction (i v)).unit.app G)) := by
  let T : ι → EtaleAb Y := fun v =>
    (etaleDirectImage (i v) AddCommGrpCat.{u}).obj ((etaleInverseImage (i v)).obj G)
  let η : ∀ v, G ⟶ T v := fun v => (etaleInverseImageAdjunction (i v)).unit.app G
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
  rw [((Scheme.isConservative_pointSmallEtale s hs).jointlyReflectIsomorphisms
    AddCommGrpCat.{u}).isIso_iff]
  rintro ⟨Φ, ⟨p⟩⟩
  cases p with
  | inl x =>
    change IsIso ((Scheme.pointSmallEtale (etaleResiduePoint U x ≫ j)).sheafFiber.map
      (Pi.lift η))
    let P := (Scheme.pointSmallEtale (etaleResiduePoint U x ≫ j)).sheafFiber (A := AddCommGrpCat.{u})
    have h0 : IsZero (P.obj (∏ᶜ T)) := by
      refine (isZero_pi_of_isZero (fun w => ?_)).of_iso (asIso (piComparison P T))
      exact pointSmallEtale_sheafFiber_isZero j _ _
        (etaleDirectImage_zero_on_disjoint j (i w) (hU w) _)
    exact (pointSmallEtale_sheafFiber_isZero j _ G hG).isIso h0 _
  | inr p =>
    obtain ⟨v, z⟩ := p
    change IsIso ((Scheme.pointSmallEtale (etaleResiduePoint (Z v) z ≫ i v)).sheafFiber.map
      (Pi.lift η))
    let P := (Scheme.pointSmallEtale (etaleResiduePoint (Z v) z ≫ i v)).sheafFiber
      (A := AddCommGrpCat.{u})
    have hv : IsIso (P.map (η v)) := by
      let adj := etaleInverseImageAdjunction (i v)
      let e := etaleInverseImageStalkIso (i v) (etaleResiduePoint (Z v) z)
      have hη : IsIso ((etaleInverseImage (i v)).map (adj.unit.app G)) := by
        have : IsIso (adj.counit.app ((etaleInverseImage (i v)).obj G)) := inferInstance
        have : IsIso (𝟙 ((etaleInverseImage (i v)).obj G)) := IsIso.id _
        exact IsIso.of_isIso_fac_right (adj.left_triangle_components G)
      have : IsIso ((etaleInverseImage (i v) ⋙
          (Scheme.pointSmallEtale (etaleResiduePoint (Z v) z)).sheafFiber).map
            (adj.unit.app G)) := by
        rw [Functor.comp_map]
        infer_instance
      have h : P.map (adj.unit.app G) = e.inv.app G ≫
          (etaleInverseImage (i v) ⋙
            (Scheme.pointSmallEtale (etaleResiduePoint (Z v) z)).sheafFiber).map (adj.unit.app G) ≫
          e.hom.app ((etaleInverseImage (i v) ⋙ etaleDirectImage (i v) AddCommGrpCat.{u}).obj G) := by
        rw [e.hom.naturality, Iso.inv_hom_id_app_assoc]
      change IsIso (P.map (adj.unit.app G))
      rw [h]
      infer_instance
    have hz : ∀ w, w ≠ v → IsZero (P.obj (T w)) := by
      intro w hw
      apply pointSmallEtale_directImage_isZero_of_not_mem (i w) (hclosed w)
      intro t ht
      have h1 : (etaleResiduePoint (Z v) z ≫ i v) t ∈ Set.range (i v) := ⟨_, rfl⟩
      exact Set.disjoint_left.mp (hdisj hw.symm) h1 ht
    have hp : IsIso (Pi.lift (fun w => P.map (η w))) := isIso_pi_lift_of_single _ v hz
    have hc := map_lift_piComparison P T G η
    have : IsIso (P.map (Pi.lift η) ≫ piComparison P T) := by rw [hc]; exact hp
    exact IsIso.of_isIso_comp_right _ (piComparison P T)

section OddPlaces

open NumberField

variable (K : Type u) [Field K] [NumberField K] (M : ℕ) [NeZero M]

theorem oddPlace_two_isUnit (v : oddClosedSupport K M) :
    IsUnit (Ideal.Quotient.mk v.1.asIdeal (2 : 𝓞 K)) := by
  let _ := Ideal.Quotient.field v.1.asIdeal
  exact isUnit_iff_ne_zero.mpr (fun h0 => v.2.2 (Ideal.Quotient.eq_zero_iff_mem.mp h0))

/-- The residue map at one odd deleted place, from the dyadic localization. -/
def oddPlaceQuotientMap (v : oddClosedSupport K M) :
    Localization.Away (2 : 𝓞 K) →+* (𝓞 K ⧸ v.1.asIdeal) :=
  IsLocalization.Away.lift (2 : 𝓞 K) (oddPlace_two_isUnit K M v)

@[simp] theorem oddPlaceQuotientMap_algebraMap (v : oddClosedSupport K M) (a : 𝓞 K) :
    oddPlaceQuotientMap K M v (algebraMap (𝓞 K) (Localization.Away (2 : 𝓞 K)) a) =
      Ideal.Quotient.mk v.1.asIdeal a :=
  IsLocalization.Away.lift_eq _ _ _

theorem oddPlaceQuotientMap_comp (v : oddClosedSupport K M) :
    (oddPlaceQuotientMap K M v).comp (algebraMap (𝓞 K) (Localization.Away (2 : 𝓞 K))) =
      Ideal.Quotient.mk v.1.asIdeal := by
  ext a
  exact oddPlaceQuotientMap_algebraMap K M v a

theorem oddPlaceQuotientMap_surjective (v : oddClosedSupport K M) :
    Function.Surjective (oddPlaceQuotientMap K M v) := by
  intro y
  obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective y
  exact ⟨algebraMap _ _ a, (oddPlaceQuotientMap_algebraMap K M v a).trans ha⟩

/-- The closed point of `Spec 𝓞_K[1/2]` at one odd deleted place. -/
def oddPlaceImmersion (v : oddClosedSupport K M) :
    Spec (CommRingCat.of (𝓞 K ⧸ v.1.asIdeal)) ⟶
      Spec (CommRingCat.of (Localization.Away (2 : 𝓞 K))) :=
  Spec.map (CommRingCat.ofHom (oddPlaceQuotientMap K M v))

instance oddPlaceImmersion_isClosedImmersion (v : oddClosedSupport K M) :
    IsClosedImmersion (oddPlaceImmersion K M v) :=
  IsClosedImmersion.spec_of_surjective _ (oddPlaceQuotientMap_surjective K M v)

/-- The map from the dyadic open to the spectrum of the ring of integers. -/
abbrev dyadicToIntegers : Spec (CommRingCat.of (Localization.Away (2 : 𝓞 K))) ⟶
    Spec (CommRingCat.of (𝓞 K)) :=
  Spec.map (CommRingCat.ofHom (algebraMap (𝓞 K) (Localization.Away (2 : 𝓞 K))))

omit [NumberField K] in
theorem dyadicToIntegers_injective : Function.Injective (dyadicToIntegers K) := fun _ _ h =>
  PrimeSpectrum.localization_comap_injective (Localization.Away (2 : 𝓞 K))
    (Submonoid.powers (2 : 𝓞 K)) h

/-- A point of the dyadic open lies at the odd place `v` exactly when its prime is `v`. -/
theorem mem_range_oddPlaceImmersion_iff (v : oddClosedSupport K M)
    (y : Spec (CommRingCat.of (Localization.Away (2 : 𝓞 K)))) :
    y ∈ Set.range (oddPlaceImmersion K M v) ↔ dyadicToIntegers K y = v.1 := by
  have hr : Set.range (PrimeSpectrum.comap (Ideal.Quotient.mk v.1.asIdeal)) = {v.1} := by
    rw [range_comap_of_surjective _ _ Ideal.Quotient.mk_surjective, Ideal.mk_ker]
    ext w
    simp only [Set.mem_singleton_iff, PrimeSpectrum.mem_zeroLocus, SetLike.coe_subset_coe]
    constructor
    · intro h
      exact PrimeSpectrum.ext ((oddClosedSupport_isMaximal K v).eq_of_le
        w.isPrime.ne_top h).symm
    · rintro rfl
      exact le_rfl
  have hcomp : ∀ z, dyadicToIntegers K (oddPlaceImmersion K M v z) =
      PrimeSpectrum.comap (Ideal.Quotient.mk v.1.asIdeal) z := by
    intro z
    have h1 : oddPlaceImmersion K M v ≫ dyadicToIntegers K =
        Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk v.1.asIdeal)) := by
      unfold oddPlaceImmersion dyadicToIntegers
      rw [← Spec.map_comp, ← CommRingCat.ofHom_comp, oddPlaceQuotientMap_comp]
    exact congrArg (fun φ => φ z) h1
  constructor
  · rintro ⟨z, rfl⟩
    rw [hcomp]
    exact (Set.mem_singleton_iff.mp (hr ▸ ⟨z, rfl⟩ : _ ∈ ({v.1} : Set _)))
  · intro hy
    have : v.1 ∈ Set.range (PrimeSpectrum.comap (Ideal.Quotient.mk v.1.asIdeal)) := by
      rw [hr]; rfl
    obtain ⟨z, hz⟩ := this
    exact ⟨z, dyadicToIntegers_injective K ((hcomp z).trans (hz.trans hy.symm))⟩

theorem oddPlaceImmersion_isClosed_range (v : oddClosedSupport K M) :
    IsClosed (Set.range (oddPlaceImmersion K M v)) :=
  (oddPlaceImmersion K M v).isClosedEmbedding.isClosed_range

theorem oddPlaceImmersion_pairwise_disjoint :
    Pairwise fun v w : oddClosedSupport K M =>
      Disjoint (Set.range (oddPlaceImmersion K M v)) (Set.range (oddPlaceImmersion K M w)) := by
  intro v w hvw
  rw [Set.disjoint_left]
  intro y hv hw
  rw [mem_range_oddPlaceImmersion_iff] at hv hw
  exact hvw (Subtype.ext (hv.symm.trans hw))

omit [NumberField K] [NeZero M] in
theorem katoFullOpen_image_basicOpen (x : Spec (CommRingCat.of
    (Localization.Away ((2 : 𝓞 K) * (M : 𝓞 K))))) :
    dyadicToIntegers K (katoFullOpen K M x) ∈
      (PrimeSpectrum.basicOpen ((2 : 𝓞 K) * (M : 𝓞 K)) : Set (PrimeSpectrum (𝓞 K))) := by
  change (katoFullOpen K M ≫ dyadicToIntegers K) x ∈ _
  rw [katoFullOpen_comp]
  have hr := PrimeSpectrum.localization_away_comap_range
    (Localization.Away ((2 : 𝓞 K) * (M : 𝓞 K))) ((2 : 𝓞 K) * (M : 𝓞 K))
  exact hr ▸ (show (Spec.map (CommRingCat.ofHom (algebraMap (𝓞 K)
    (Localization.Away ((2 : 𝓞 K) * (M : 𝓞 K)))))) x ∈ _ from ⟨x, rfl⟩)

theorem katoFullOpen_disjoint_oddPlace (v : oddClosedSupport K M) :
    Disjoint (Set.range (katoFullOpen K M)) (Set.range (oddPlaceImmersion K M v)) := by
  rw [Set.disjoint_left]
  rintro _ ⟨x, rfl⟩ hv
  rw [mem_range_oddPlaceImmersion_iff] at hv
  have hx := katoFullOpen_image_basicOpen K M x
  rw [hv] at hx
  exact (PrimeSpectrum.mem_basicOpen _ _).mp hx (v.1.asIdeal.mul_mem_left _ v.2.1)

theorem katoFullOpen_union_oddPlaces :
    Set.range (katoFullOpen K M) ∪ ⋃ v : oddClosedSupport K M,
      Set.range (oddPlaceImmersion K M v) = Set.univ := by
  apply Set.eq_univ_of_forall
  intro y
  have h2 : (2 : 𝓞 K) ∉ (dyadicToIntegers K y).asIdeal := by
    intro h
    exact y.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ h
      (IsLocalization.Away.algebraMap_isUnit (2 : 𝓞 K)))
  by_cases hM : (M : 𝓞 K) ∈ (dyadicToIntegers K y).asIdeal
  · right
    exact Set.mem_iUnion.mpr ⟨⟨_, hM, h2⟩, (mem_range_oddPlaceImmersion_iff K M _ y).mpr rfl⟩
  · left
    have h2M : (2 : 𝓞 K) * (M : 𝓞 K) ∉ (dyadicToIntegers K y).asIdeal := fun h =>
      ((dyadicToIntegers K y).isPrime.mem_or_mem h).elim h2 hM
    have hp : dyadicToIntegers K y ∈ Set.range (PrimeSpectrum.comap
        (algebraMap (𝓞 K) (Localization.Away ((2 : 𝓞 K) * (M : 𝓞 K))))) := by
      rw [PrimeSpectrum.localization_away_comap_range
        (Localization.Away ((2 : 𝓞 K) * (M : 𝓞 K))) ((2 : 𝓞 K) * (M : 𝓞 K))]
      exact h2M
    obtain ⟨x, hx⟩ := hp
    refine ⟨x, dyadicToIntegers_injective K ?_⟩
    have hc := congrArg (fun φ => φ x) (katoFullOpen_comp K M)
    exact hc.trans hx

/-- K16 support recovery place by place (Stacks Tag 04CA at each odd place): a
sheaf on `Spec 𝓞_K[1/2]` with zero restriction to `Spec 𝓞_K[1/(2M)]` is the
product over the odd deleted places of its pieces at those points. -/
theorem katoOddPlaces_piUnit_isIso
    [∀ v, (etaleDirectImage (oddPlaceImmersion K M v) AddCommGrpCat.{u}).Full]
    [∀ v, (etaleDirectImage (oddPlaceImmersion K M v) AddCommGrpCat.{u}).Faithful]
    (G : EtaleAb (Spec (CommRingCat.of (Localization.Away (2 : 𝓞 K)))))
    (hG : IsZero ((etaleOrdinaryRestriction (katoFullOpen K M) AddCommGrpCat.{u}).obj G)) :
    IsIso (Pi.lift (fun v : oddClosedSupport K M =>
      (etaleInverseImageAdjunction (oddPlaceImmersion K M v)).unit.app G)) := by
  classical
  let _ := Fintype.ofFinite (oddClosedSupport K M)
  exact etale_piUnit_isIso_of_restriction_zero (katoFullOpen K M) (oddPlaceImmersion K M)
    (oddPlaceImmersion_isClosed_range K M) (katoFullOpen_union_oddPlaces K M)
    (oddPlaceImmersion_pairwise_disjoint K M) (katoFullOpen_disjoint_oddPlace K M) G hG

end OddPlaces

end ZInQ.Manuscript.RC.KatoSupport
