import ZInQKernel.Contrib.OneProof.HeightModelM.GeometricConnectedness

/-!
# Comparing the generic fibre with base change to a fraction field

The comparison uses the algebra map from the base domain on both sides. The
pullback argument follows AxiomMath/Stacks, c496df0d9beea9deaeabcea8492605f9a0a2313b,
StacksFrontier/AlgebraicGeometry/MoreMorphisms/GenericFibre/FractionFieldFibre.lean
(Apache-2.0).
-/

noncomputable section

open AlgebraicGeometry CategoryTheory Limits TopologicalSpace
open scoped nonZeroDivisors

namespace ZInQ.HeightModelM

private theorem exists_fractionSpec_to_residueSpec {A K : Type} [CommRing A] [IsDomain A]
    [Field K] [Algebra A K] [IsFractionRing A K] :
    ∃ i : Spec (CommRingCat.of K) ⟶
        Spec ((Spec (CommRingCat.of A)).residueField (⊥ : PrimeSpectrum A)),
      IsIso i ∧
        i ≫ (Spec (CommRingCat.of A)).fromSpecResidueField (⊥ : PrimeSpectrum A) =
          Spec.map (CommRingCat.ofHom (algebraMap A K)) := by
  let R := CommRingCat.of A
  let η : PrimeSpectrum A := ⊥
  have : η.asIdeal.IsPrime := η.isPrime
  have : IsFractionRing A η.asIdeal.ResidueField := inferInstanceAs
    (IsFractionRing A (⊥ : Ideal A).ResidueField)
  let r := Scheme.Spec.residueFieldIso R η
  let ψ : η.asIdeal.ResidueField ≃ₐ[A] K :=
    IsLocalization.algEquiv (nonZeroDivisors A) η.asIdeal.ResidueField K
  let e := ψ.toRingEquiv.toCommRingCatIso
  let a := CommRingCat.ofHom (algebraMap A η.asIdeal.ResidueField)
  have ha : a ≫ e.hom = CommRingCat.ofHom (algebraMap A K) := by
    ext x
    exact ψ.commutes x
  have hres : Spec.map r.inv ≫ Spec.map a = (Spec R).fromSpecResidueField η :=
    Scheme.Spec.map_residueFieldIso_inv_eq_fromSpecResidueField R η
  refine ⟨Spec.map (r.hom ≫ e.hom), inferInstance, ?_⟩
  change Spec.map (r.hom ≫ e.hom) ≫ (Spec R).fromSpecResidueField η = _
  rw [← hres, ← Spec.map_comp, ← Spec.map_comp]
  simp only [Category.assoc, Iso.inv_hom_id_assoc, ha]

/-- Over the generic point of an affine domain, base change to any fraction
field gives the actual scheme-theoretic fibre, including its structure map. -/
theorem fractionFieldFibre_arrowIso {A K : Type} [CommRing A] [IsDomain A]
    [Field K] [Algebra A K] [IsFractionRing A K] {X : Scheme.{0}}
    (f : X ⟶ Spec (CommRingCat.of A)) :
    Nonempty (Arrow.mk (pullback.snd f (Spec.map (CommRingCat.ofHom (algebraMap A K)))) ≅
      Arrow.mk (f.fiberToSpecResidueField (⊥ : PrimeSpectrum A))) := by
  obtain ⟨i, hi, hiFac⟩ := exists_fractionSpec_to_residueSpec (A := A) (K := K)
  let t := Spec.map (CommRingCat.ofHom (algebraMap A K))
  let u := (Spec (CommRingCat.of A)).fromSpecResidueField (⊥ : PrimeSpectrum A)
  have sq : IsPullback (pullback.fst f t) (pullback.snd f t) f (i ≫ u) := by
    rw [hiFac]
    exact IsPullback.of_hasPullback f t
  have sqIso : IsPullback i (i ≫ u) u (𝟙 _) := IsPullback.of_horiz_isIso ⟨by simp⟩
  have h : IsPullback (pullback.fst f t) (pullback.snd f t ≫ i) f u := by
    simpa only [Category.comp_id] using (sq.flip.paste_horiz sqIso).flip
  exact ⟨Arrow.isoMk h.isoPullback (asIso i) h.isoPullback_hom_snd⟩

end ZInQ.HeightModelM
