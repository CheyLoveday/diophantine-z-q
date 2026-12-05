import ZInQKernel.Contrib.OneProof.HeightModelM.GenericFieldFibre
import ZInQKernel.Contrib.OneProof.HeightModelM.AffineFibreIntegrality

/-!
# Spreading connectedness of the nonempty generic fibre

Every member of a finite affine cover meets the generic fibre. The generic
point of that fibre is therefore in every chart. Keep its common chart
intersection nonempty in the fibres, and apply the affine 0559 argument on
each chart. On every field-valued fibre the resulting preconnected opens
still cover and have nonempty intersection.
-/

noncomputable section

open AlgebraicGeometry CategoryTheory Limits TopologicalSpace Topology
open scoped TensorProduct

namespace ZInQ.HeightModelM

private theorem bot_mem_nonempty_open {A : Type} [CommRing A] [IsDomain A]
    {U : Set (Spec (CommRingCat.of A))} (hU : IsOpen U) (hne : U.Nonempty) :
    (⊥ : PrimeSpectrum A) ∈ U := by
  let η : Spec (CommRingCat.of A) := (⊥ : PrimeSpectrum A)
  have hη : IsGenericPoint η Set.univ := by
    simpa [η] using genericPoint_spec (Spec (CommRingCat.of A))
  exact (hη.mem_open_set_iff hU).2 (by simpa only [Set.univ_inter] using hne)

private theorem integral_geometric_generic_fibre {A : Type} [CommRing A] [IsDomain A]
    {X : Scheme.{0}} (f : X ⟶ Spec (CommRingCat.of A))
    (hf : GeometricallyIntegral (f.fiberToSpecResidueField (⊥ : PrimeSpectrum A))) :
    IsIntegral (pullback f (Spec.map (CommRingCat.ofHom
      (algebraMap A (AlgebraicClosure (FractionRing A))))) : Scheme.{0}) := by
  let K := FractionRing A
  let E := AlgebraicClosure K
  let t := Spec.map (CommRingCat.ofHom (algebraMap A K))
  let v := Spec.map (CommRingCat.ofHom (algebraMap K E))
  let u := Spec.map (CommRingCat.ofHom (algebraMap A E))
  have eq : v ≫ t = u := by
    dsimp [v, t, u]
    rw [← Spec.map_comp]
    apply congrArg Spec.map
    ext a
    exact (IsScalarTower.algebraMap_apply A K E a).symm
  obtain ⟨e⟩ := fractionFieldFibre_arrowIso (K := K) f
  have : GeometricallyIntegral (pullback.snd f t) :=
    ⟨MorphismProperty.IsStableUnderBaseChange.of_isPullback (P := geometrically IsIntegral)
      (IsPullback.of_horiz_isIso (CommSq.mk e.hom.w)) hf.geometrically_isIntegral⟩
  have : IsIntegral (pullback (pullback.snd f t) v : Scheme.{0}) :=
    GeometricallyIntegral.geometrically_isIntegral v _ _ (IsPullback.of_hasPullback _ _)
  let e' := pullbackLeftPullbackSndIso f t v ≪≫ pullback.congrHom rfl eq
  exact IsIntegral.of_isIso e'.hom

private theorem exists_good_affine_chart {A : Type} [CommRing A] [IsDomain A] [CharZero A]
    [IsNoetherianRing A] {X : Scheme.{0}} (f : X ⟶ Spec (CommRingCat.of A)) [Smooth f]
    (U : X.Opens) (hU : IsAffineOpen U)
    (hf : IsIntegral (pullback f (Spec.map (CommRingCat.ofHom
      (algebraMap A (AlgebraicClosure (FractionRing A))))) : Scheme.{0}))
    (x : X) (hx : x ∈ U) (hfx : f x = (⊥ : PrimeSpectrum A)) :
    ∃ a : A, a ≠ 0 ∧ ∀ (E : Type) [Field E] [Algebra A E], algebraMap A E a ≠ 0 →
      _root_.IsPreconnected ((pullback.fst f (Spec.map (CommRingCat.ofHom (algebraMap A E)))) ⁻¹'
        (U : Set X)) := by
  let B := Γ(X, U)
  let φ := Spec.preimage (hU.fromSpec ≫ f)
  letI : Algebra A B := φ.hom.toAlgebra
  have hφ : hU.fromSpec ≫ f = Spec.map (CommRingCat.ofHom (algebraMap A B)) := by
    simpa only [RingHom.algebraMap_toAlgebra, CommRingCat.ofHom_hom] using
      (Spec.map_preimage (hU.fromSpec ≫ f)).symm
  have hflat : Flat (Spec.map (CommRingCat.ofHom (algebraMap A B))) := by
    rw [← hφ]
    infer_instance
  have : Module.Flat A B := RingHom.flat_algebraMap_iff.mp (Flat.SpecMap_iff.mp hflat)
  have hft : LocallyOfFiniteType (Spec.map (CommRingCat.ofHom (algebraMap A B))) := by
    rw [← hφ]
    infer_instance
  have : Algebra.FiniteType A B := RingHom.finiteType_algebraMap.mp
    ((HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)).mp hft)
  let e (E : Type) [Field E] [Algebra A E] :
      Spec (CommRingCat.of (E ⊗[A] B)) ≅
        pullback hU.fromSpec (pullback.fst f (Spec.map (CommRingCat.ofHom (algebraMap A E)))) :=
    (pullbackSpecIso A E B).symm ≪≫ pullbackSymmetry _ _ ≪≫
      pullback.congrHom hφ.symm rfl ≪≫ (pullbackRightPullbackFstIso _ _ _).symm
  let K := FractionRing A
  let Kbar := AlgebraicClosure K
  let u := Spec.map (CommRingCat.ofHom (algebraMap A Kbar))
  have hu : u (⊥ : PrimeSpectrum Kbar) = (⊥ : PrimeSpectrum A) := by
    apply PrimeSpectrum.ext
    exact Ideal.comap_bot_of_injective _ (by
      rw [IsScalarTower.algebraMap_eq A K Kbar]
      exact (algebraMap K Kbar).injective.comp (IsFractionRing.injective A K))
  obtain ⟨z, hz, _⟩ := Scheme.Pullback.exists_preimage_pullback (f := f) (g := u)
    x (⊥ : PrimeSpectrum Kbar) (hfx.trans hu.symm)
  have hzRange : z ∈ Set.range (pullback.snd hU.fromSpec (pullback.fst f u)) := by
    rw [Scheme.Pullback.range_snd, hU.range_fromSpec]
    change pullback.fst f u z ∈ U
    rwa [hz]
  obtain ⟨z', _⟩ := hzRange
  have : Nonempty (Spec (CommRingCat.of (Kbar ⊗[A] B))) := ⟨(e Kbar).inv z'⟩
  letI := hf
  have hgen : IsDomain (Kbar ⊗[A] B) := (affine_isIntegral_iff _).mp
    (isIntegral_of_isOpenImmersion ((e Kbar).hom ≫ pullback.snd hU.fromSpec (pullback.fst f u)))
  obtain ⟨a, ha, hgood⟩ := exists_good_affine_fibres A B hgen
  refine ⟨a, ha, fun E _ _ haE => ?_⟩
  have : IsDomain (E ⊗[A] B) := hgood E haE
  let p := pullback.fst f (Spec.map (CommRingCat.ofHom (algebraMap A E)))
  have heq : Set.range ((e E).hom ≫ pullback.snd hU.fromSpec p) = p ⁻¹' (U : Set X) := by
    change Set.range (pullback.snd hU.fromSpec p ∘ (e E).hom) = _
    rw [Set.range_comp, (e E).hom.surjective.range_eq, Set.image_univ,
      Scheme.Pullback.range_snd, hU.range_fromSpec]
  rw [← heq]
  exact isPreconnected_range (((e E).hom ≫ pullback.snd hU.fromSpec p).continuous)

/-- The 0559 argument for a smooth, quasi-compact family over a
characteristic-zero Noetherian domain with nonempty good generic fibre. -/
theorem exists_open_good_of_isGeomConnFibre_generic {A : Type} [CommRing A] [IsDomain A]
    [CharZero A] [IsNoetherianRing A] {X : Scheme.{0}} (f : X ⟶ Spec (CommRingCat.of A))
    [Smooth f] [QuasiCompact f] (hne : Nonempty (f.fiber (⊥ : PrimeSpectrum A)))
    (h : IsGeomConnFibre f (⊥ : PrimeSpectrum A)) :
    ∃ V : Set (Spec (CommRingCat.of A)), IsOpen V ∧ (⊥ : PrimeSpectrum A) ∈ V ∧
      ∀ y ∈ V, IsGeomConnFibre f y := by
  classical
  let η : Spec (CommRingCat.of A) := (⊥ : PrimeSpectrum A)
  have hI : GeometricallyIntegral (f.fiberToSpecResidueField η) :=
    geometricallyIntegral_fiber_of_isGeomConnFibre f η hne h
  have hInt : IsIntegral (f.fiber η) :=
    hI.geometrically_isIntegral (K := (Spec (CommRingCat.of A)).residueField η)
      (𝟙 _) (𝟙 _) (f.fiberToSpecResidueField η) IsPullback.of_id_fst
  have hIrr : IrreducibleSpace (f.fiber η) := inferInstance
  let ξ := genericPoint (f.fiber η)
  let x := f.fiberι η ξ
  have hfx : f x = η := by
    have hx : x ∈ Set.range (f.fiberι η) := ⟨ξ, rfl⟩
    rw [f.range_fiberι] at hx
    exact Set.mem_singleton_iff.mp hx
  letI : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace f
  have hChart (z : X) : ∃ U : X.Opens, IsAffineOpen U ∧ z ∈ U := by
    obtain ⟨U, hU, hz, _⟩ := exists_isAffineOpen_mem_and_subset (U := ⊤) (Opens.mem_top z)
    exact ⟨U, hU, hz⟩
  choose U hU hz using hChart
  obtain ⟨s, hs⟩ := CompactSpace.elim_nhds_subcover (fun z => (U z : Set X))
    (fun z => (U z).2.mem_nhds (hz z))
  have hxU (i : s) : x ∈ U i := by
    have hOpen : IsOpen (f '' (U i : Set X)) := f.isOpenMap _ (U i).2
    have hη : η ∈ f '' (U i : Set X) :=
      bot_mem_nonempty_open hOpen ⟨f i, i, hz i, rfl⟩
    obtain ⟨v, hv, hvf⟩ := hη
    have hr : v ∈ Set.range (f.fiberι η) := by
      rw [f.range_fiberι]
      exact hvf
    obtain ⟨w, hw⟩ := hr
    have hξ := genericPoint_spec (f.fiber η)
    exact (hξ.mem_open_set_iff ((U i).2.preimage (f.fiberι η).continuous)).2
      ⟨w, Set.mem_univ _, by
        change f.fiberι η w ∈ U i
        rw [hw]
        exact hv⟩
  have hCover : (⋃ i : s, (U i : Set X)) = Set.univ := by
    change _ = (⊤ : Set X)
    simpa only [Set.iUnion_subtype] using hs
  have hf := integral_geometric_generic_fibre f hI
  choose a ha hGood using fun i : s => exists_good_affine_chart f (U i) (hU i) hf x (hxU i) hfx
  let W := ⋂ i : s, (U i : Set X)
  let V := (f '' W) ∩ ⋂ i : s, (PrimeSpectrum.basicOpen (a i) : Set (PrimeSpectrum A))
  have hxW : x ∈ W := Set.mem_iInter.2 hxU
  have hW : IsOpen W := isOpen_iInter_of_finite fun i => (U i).2
  refine ⟨V, (f.isOpenMap W hW).inter (isOpen_iInter_of_finite fun _ =>
    PrimeSpectrum.isOpen_basicOpen), ⟨⟨x, hxW, hfx⟩, Set.mem_iInter.2 fun i => ?_⟩, ?_⟩
  · exact (PrimeSpectrum.mem_basicOpen _ _).2 (by simpa [η] using ha i)
  intro y hy E _ v Z fst snd hpb
  let t := v ≫ (Spec (CommRingCat.of A)).fromSpecResidueField y
  letI : Algebra A E := (Spec.preimage t).hom.toAlgebra
  let u := Spec.map (CommRingCat.ofHom (algebraMap A E))
  have hu : u = t := by simpa [u, RingHom.algebraMap_toAlgebra] using Spec.map_preimage t
  have huy : u (⊥ : PrimeSpectrum E) = y := by
    rw [hu]
    change (Spec (CommRingCat.of A)).fromSpecResidueField y (v (⊥ : PrimeSpectrum E)) = y
    exact Scheme.fromSpecResidueField_apply y _
  let T : Scheme.{0} := pullback f u
  let p : T ⟶ X := pullback.fst f u
  have hne' : (⋂ i : s, p ⁻¹' (U i : Set X)).Nonempty := by
    obtain ⟨q, hqW, hq⟩ := hy.1
    obtain ⟨z, hz, _⟩ := Scheme.Pullback.exists_preimage_pullback (f := f) (g := u)
      q (⊥ : PrimeSpectrum E) (hq.trans huy.symm)
    exact ⟨z, Set.mem_iInter.2 fun i => by simpa only [Set.mem_preimage, p, hz] using
      (Set.mem_iInter.1 hqW i)⟩
  have hEach (i : s) : _root_.IsPreconnected (p ⁻¹' (U i : Set X)) := by
    apply hGood i E
    have hi := (PrimeSpectrum.mem_basicOpen (a i) y).1 (Set.mem_iInter.1 hy.2 i)
    rw [← huy] at hi
    exact hi
  have hUnion : (⋃ i : s, p ⁻¹' (U i : Set X)) = Set.univ := by
    rw [← Set.preimage_iUnion, hCover, Set.preimage_univ]
  have : PreconnectedSpace T :=
    ⟨by rw [← hUnion]; exact isPreconnected_iUnion hne' hEach⟩
  have htotal : IsPullback (fst ≫ f.fiberι y) snd f u := by
    rw [hu]
    exact hpb.paste_horiz (IsPullback.of_hasPullback f
      ((Spec (CommRingCat.of A)).fromSpecResidueField y))
  refine ⟨?_⟩
  simpa only [htotal.isoPullback.inv.surjective.range_eq] using
    (isPreconnected_range htotal.isoPullback.inv.continuous)

end ZInQ.HeightModelM
