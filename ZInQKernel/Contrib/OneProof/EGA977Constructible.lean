import ZInQKernel.Contrib.OneProof.HeightModelM.GenericFibreConnected
import ZInQKernel.Contrib.OneProof.HeightModelM.GenericFibreDisconnected

/-!
# Constructibility of geometric connectedness over a ring of integers

The relevant predicate is constant near the generic point in each of the
empty, nonempty connected and disconnected cases. All points outside this
neighbourhood form a finite set of closed points.
-/

open AlgebraicGeometry CategoryTheory Topology
open scoped NumberField

namespace ZInQ.HeightModelM

private theorem empty_of_empty_generic_fibre {A : Type} [CommRing A] [IsDomain A]
    {X : Scheme.{0}} (f : X ⟶ Spec (CommRingCat.of A)) [Smooth f]
    (h : IsEmpty (f.fiber (⊥ : PrimeSpectrum A))) : IsEmpty X := by
  refine ⟨fun x => ?_⟩
  have hr : IsOpen (Set.range f) := by
    simpa only [Set.image_univ] using f.isOpenMap Set.univ isOpen_univ
  let η : Spec (CommRingCat.of A) := (⊥ : PrimeSpectrum A)
  have hη : IsGenericPoint η Set.univ := by
    simpa [η] using genericPoint_spec (Spec (CommRingCat.of A))
  obtain ⟨z, hz⟩ := (hη.mem_open_set_iff hr).2 ⟨f x, Set.mem_univ _, ⟨x, rfl⟩⟩
  exact h.false ((f.fiberHomeo (⊥ : PrimeSpectrum A)).symm ⟨z, hz⟩)

/-- EGA IV₃ (9.7.7)(ii) over the ring of integers of a number field. -/
theorem egaIV_9_7_7_OL : EGAIV_9_7_7_OL := by
  intro L _ _ X f _ _ _
  let η : PrimeSpectrum (𝓞 L) := ⊥
  have hNear : ∃ V : Set (Spec (CommRingCat.of (𝓞 L))), IsOpen V ∧ η ∈ V ∧
      ∀ y ∈ V, IsGeomConnFibre f y ↔ IsGeomConnFibre f η := by
    by_cases h : IsGeomConnFibre f η
    · rcases isEmpty_or_nonempty (f.fiber η) with he | hne
      · have hX := empty_of_empty_generic_fibre f he
        refine ⟨Set.univ, isOpen_univ, Set.mem_univ _, fun y _ => iff_of_true ?_ h⟩
        exact isGeomConnFibre_of_isEmpty f y ⟨fun z => hX.false (f.fiberι y z)⟩
      · obtain ⟨V, hV, hηV, hgood⟩ := exists_open_good_of_isGeomConnFibre_generic f hne h
        exact ⟨V, hV, hηV, fun y hy => iff_of_true (hgood y hy) h⟩
    · obtain ⟨V, hV, hηV, hbad⟩ := exists_open_bad_of_not_isGeomConnFibre_generic L f h
      exact ⟨V, hV, hηV, fun y hy => iff_of_false (hbad y hy) h⟩
  obtain ⟨V, hV, hηV, hconst⟩ := hNear
  exact (isConstructible_of_constant_near_bot (s := {s | IsGeomConnFibre f s})
    hV hηV hconst).isLocallyConstructible

end ZInQ.HeightModelM
