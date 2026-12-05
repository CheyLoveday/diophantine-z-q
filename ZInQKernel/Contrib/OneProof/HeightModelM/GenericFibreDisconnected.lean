import ZInQKernel.Contrib.OneProof.HeightModelM.GenericFieldFibre
import ZInQKernel.Contrib.CloudR2Poincare.L3.Vendor.StacksFrontier.AlgebraicGeometry.Variety.Geometrically.ConnectedFiniteSeparable

/-!
# Spreading geometric disconnectedness over a ring of integers

A finite separable extension detects failure of geometric connectedness on the
nonempty generic fibre. Its ring of integers gives a finite change of base.
On this new base the generic fibre already has at least two ordinary
components, so 0554 and Chevalley give the required neighbourhood on the
original base.
-/

noncomputable section

open AlgebraicGeometry CategoryTheory Limits TopologicalSpace Topology
open scoped NumberField

namespace ZInQ.HeightModelM

private theorem two_le_ncard_components_of_not_connected {T : Type*} [TopologicalSpace T]
    [NoetherianSpace T] (hne : Nonempty T) (hbad : ¬ ConnectedSpace T) :
    2 ≤ (irreducibleComponents T).ncard := by
  classical
  by_contra h
  have hle : (irreducibleComponents T).ncard ≤ 1 := by omega
  obtain ⟨x⟩ := hne
  have hx : irreducibleComponent x ∈ irreducibleComponents T :=
    irreducibleComponent_mem_irreducibleComponents x
  have heq : irreducibleComponents T = {irreducibleComponent x} := by
    ext C
    exact ⟨fun hC => Set.mem_singleton_iff.mpr
      ((Set.ncard_le_one_iff NoetherianSpace.finite_irreducibleComponents).mp hle hC hx),
      fun hC => (Set.mem_singleton_iff.mp hC).symm ▸ hx⟩
  apply hbad
  have : IrreducibleSpace T := by
    apply (irreducibleSpace_def T).2
    change IsIrreducible (Set.univ : Set T)
    rw [← sUnion_irreducibleComponents, heq, Set.sUnion_singleton]
    exact isIrreducible_irreducibleComponent
  infer_instance

private def extensionFibre (L M : Type) [Field L] [NumberField L] [Field M] [Algebra L M]
    {X : Scheme.{0}} (f : X ⟶ Spec (CommRingCat.of (𝓞 L))) : Scheme.{0} :=
  pullback (pullback.snd f (Spec.map (CommRingCat.ofHom (algebraMap (𝓞 L) L))))
    (Spec.map (CommRingCat.ofHom (algebraMap L M)))

private theorem exists_open_bad_of_extension
    (L M : Type) [Field L] [NumberField L] [Field M] [Algebra L M] [NumberField M]
    {X : Scheme.{0}} (f : X ⟶ Spec (CommRingCat.of (𝓞 L))) [Smooth f] [QuasiCompact f]
    (hne : Nonempty (extensionFibre L M f)) (hbad : ¬ ConnectedSpace (extensionFibre L M f)) :
    ∃ V : Set (Spec (CommRingCat.of (𝓞 L))), IsOpen V ∧ (⊥ : PrimeSpectrum (𝓞 L)) ∈ V ∧
      ∀ y ∈ V, ¬ IsGeomConnFibre f y := by
  let tL := Spec.map (CommRingCat.ofHom (algebraMap (𝓞 L) L))
  let tM := Spec.map (CommRingCat.ofHom (algebraMap (𝓞 M) M))
  let t := Spec.map (CommRingCat.ofHom (algebraMap L M))
  let g := Spec.map (CommRingCat.ofHom (algebraMap (𝓞 L) (𝓞 M)))
  let fM := pullback.snd f g
  have hmaps : t ≫ tL = tM ≫ g := by
    dsimp [t, tL, tM, g]
    rw [← Spec.map_comp, ← Spec.map_comp]
    apply congrArg Spec.map
    ext a
    exact (IsScalarTower.algebraMap_apply (𝓞 L) L M a).symm.trans
      (IsScalarTower.algebraMap_apply (𝓞 L) (𝓞 M) M a)
  let η : Spec (CommRingCat.of (𝓞 L)) := (⊥ : PrimeSpectrum (𝓞 L))
  let ξ : Spec (CommRingCat.of (𝓞 M)) := (⊥ : PrimeSpectrum (𝓞 M))
  have hη : IsGenericPoint η Set.univ := by simpa [η] using genericPoint_spec (Spec
    (CommRingCat.of (𝓞 L)))
  have hξ : IsGenericPoint ξ Set.univ := by simpa [ξ] using genericPoint_spec (Spec
    (CommRingCat.of (𝓞 M)))
  have hgξ : g ξ = η := by
    apply PrimeSpectrum.ext
    exact Ideal.comap_bot_of_injective _ (NumberField.RingOfIntegers.algebraMap.injective L M)
  obtain ⟨em⟩ := fractionFieldFibre_arrowIso (K := M) fM
  let e : extensionFibre L M f ≅ fM.fiber ξ :=
    pullbackLeftPullbackSndIso f tL t ≪≫ pullback.congrHom rfl hmaps ≪≫
      (pullbackLeftPullbackSndIso f g tM).symm ≪≫ Arrow.leftFunc.mapIso em
  have hnonempty : Nonempty (fM.fiber ξ) := hne.map e.hom
  have hdisconnected : ¬ ConnectedSpace (fM.fiber ξ) :=
    fun hc => hbad (e.hom.homeomorph.connectedSpace_iff.mpr hc)
  have : Smooth fM :=
    MorphismProperty.IsStableUnderBaseChange.of_isPullback (P := @Smooth)
      (IsPullback.of_hasPullback f g) ‹Smooth f›
  have : QuasiCompact fM :=
    MorphismProperty.IsStableUnderBaseChange.of_isPullback (P := @QuasiCompact)
      (IsPullback.of_hasPullback f g) ‹QuasiCompact f›
  have : LocallyOfFiniteType (fM.fiberToSpecResidueField ξ) :=
    MorphismProperty.IsStableUnderBaseChange.of_isPullback (P := @LocallyOfFiniteType)
      (IsPullback.of_hasPullback fM ((Spec (CommRingCat.of (𝓞 M))).fromSpecResidueField ξ))
      (show LocallyOfFiniteType fM from inferInstance)
  have : IsLocallyNoetherian (fM.fiber ξ) :=
    LocallyOfFiniteType.isLocallyNoetherian (fM.fiberToSpecResidueField ξ)
  have : AlgebraicGeometry.IsNoetherian (fM.fiber ξ) := .mk
  have hcount := two_le_ncard_components_of_not_connected hnonempty hdisconnected
  obtain ⟨W, hW, hξW, hbadW⟩ :=
    exists_open_not_isGeomConnFibre_of_two_le_generic_ncard fM ξ hξ hcount
  have : Module.Finite (𝓞 L) (𝓞 M) := Module.Finite.of_restrictScalars_finite ℤ _ _
  have : IsFinite g := by
    dsimp [g]
    exact (IsFinite.SpecMap_iff _).2 (RingHom.finite_algebraMap.mpr inferInstance)
  have hWconstructible : IsConstructible W :=
    IsRetrocompact.isConstructible hW (fun _ _ _ => NoetherianSpace.isCompact _)
  have hηimage : η ∈ g '' W := ⟨ξ, hξW, hgξ⟩
  obtain ⟨V, hV, hηV, hsub⟩ :=
    (isConstructible_generic (fun U hU hne => (hη.mem_open_set_iff hU).2
      (by simpa only [Set.univ_inter] using hne)) (g.isConstructible_image hWconstructible)).1 hηimage
  refine ⟨V, hV, hηV, fun y hy h => ?_⟩
  obtain ⟨z, hz, rfl⟩ := hsub hy
  exact hbadW z hz (isGeomConnFibre_of_isPullback (IsPullback.of_hasPullback f g) z h)

/-- If the generic fibre fails the EGA predicate, so do all fibres on some
open neighbourhood of the generic point. -/
theorem exists_open_bad_of_not_isGeomConnFibre_generic
    (L : Type) [Field L] [NumberField L] {X : Scheme.{0}}
    (f : X ⟶ Spec (CommRingCat.of (𝓞 L))) [Smooth f] [QuasiCompact f]
    (h : ¬ IsGeomConnFibre f (⊥ : PrimeSpectrum (𝓞 L))) :
    ∃ V : Set (Spec (CommRingCat.of (𝓞 L))), IsOpen V ∧ (⊥ : PrimeSpectrum (𝓞 L)) ∈ V ∧
      ∀ y ∈ V, ¬ IsGeomConnFibre f y := by
  classical
  let tL := Spec.map (CommRingCat.ofHom (algebraMap (𝓞 L) L))
  let fL := pullback.snd f tL
  let η : PrimeSpectrum (𝓞 L) := ⊥
  obtain ⟨e⟩ := fractionFieldFibre_arrowIso (K := L) f
  have hne : Nonempty (f.fiber η) := by
    rcases isEmpty_or_nonempty (f.fiber η) with he | he
    · exact False.elim (h (isGeomConnFibre_of_isEmpty f η he))
    · exact he
  let XL : Scheme.{0} := pullback f tL
  have hneL : Nonempty XL := hne.map fun x => e.inv.left x
  have hgc : ¬ GeometricallyConnected fL := by
    intro h'
    apply h (isGeomConnFibre_of_geometricallyConnected f η ⟨?_⟩)
    exact MorphismProperty.IsStableUnderBaseChange.of_isPullback
      (P := geometrically (fun Z : Scheme.{0} => ConnectedSpace Z))
      (IsPullback.of_horiz_isIso (CommSq.mk e.inv.w)) h'.geometrically_connectedSpace
  by_contra hNone
  apply hgc
  apply (AlgebraicGeometry.geometricallyConnected_iff_forall_finite_separable fL).2
  intro M _ _ _ _
  have : NumberField M := NumberField.of_module_finite L M
  let t := Spec.map (CommRingCat.ofHom (algebraMap L M))
  have : Surjective t := inferInstance
  obtain ⟨x⟩ := hneL
  obtain ⟨z, _⟩ := (pullback.fst fL t).surjective x
  by_contra hbad
  exact hNone (exists_open_bad_of_extension L M f ⟨z⟩ hbad)

end ZInQ.HeightModelM
