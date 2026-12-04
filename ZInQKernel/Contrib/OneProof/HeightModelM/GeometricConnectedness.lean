import ZInQKernel.Contrib.OneProof.HeightModelM.NoetherianFibreComponents
import ZInQKernel.Contrib.TauCeti.AlgebraicGeometry.Morphisms.Smooth.GeometricallyIntegral

/-!
# Generic neighbourhoods and the geometric connectedness locus

The EGA predicate treats empty fibres as geometrically connected. For a smooth
nonempty fibre it agrees with geometric integrality. On a Noetherian base,
the 0554 lower bound therefore spreads the failure of the EGA predicate when
the ordinary generic fibre already has at least two irreducible components.
-/

open AlgebraicGeometry CategoryTheory Limits TopologicalSpace Topology

namespace ZInQ.HeightModelM

/-- Every field base change of an empty fibre is empty. -/
theorem isGeomConnFibre_of_isEmpty {X S : Scheme.{0}} (f : X ⟶ S) (s : S)
    (hempty : IsEmpty (f.fiber s)) : IsGeomConnFibre f s := by
  intro K _ y Z fst snd h
  have huniv : (Set.univ : Set Z) = ∅ :=
    Set.eq_empty_iff_forall_notMem.mpr fun z _ => hempty.false (fst z)
  exact ⟨by rw [huniv]; exact isPreconnected_empty⟩

/-- A nonempty fibre satisfying the EGA predicate is geometrically connected
in the sense that every field base change is a connected space. -/
theorem geometricallyConnected_fiber_of_nonempty {X S : Scheme.{0}} (f : X ⟶ S) (s : S)
    (hne : Nonempty (f.fiber s)) (h : IsGeomConnFibre f s) :
    GeometricallyConnected (f.fiberToSpecResidueField s) := by
  constructor
  intro K _ y Z fst snd hpb
  have hsurj : Surjective y := inferInstance
  have : Surjective fst := MorphismProperty.of_isPullback hpb.flip hsurj
  obtain ⟨x⟩ := hne
  obtain ⟨z, _⟩ := fst.surjective x
  exact { toPreconnectedSpace := h y fst snd hpb, toNonempty := ⟨z⟩ }

/-- The fibrewise EGA predicate is stable under any base change of the family. -/
theorem isGeomConnFibre_of_isPullback {P X Y S : Scheme.{0}}
    {p : P ⟶ X} {q : P ⟶ Y} {f : X ⟶ S} {g : Y ⟶ S}
    (hpb : IsPullback p q f g) (y : Y) (h : IsGeomConnFibre f (g y)) :
    IsGeomConnFibre q y :=
  MorphismProperty.of_isPullback
    (P := geometrically fun T : Scheme.{0} => PreconnectedSpace T)
    (isPullback_fiberToSpecResidueField_of_isPullback hpb y) h

/-- A smooth nonempty fibre satisfying the EGA predicate is geometrically integral. -/
theorem geometricallyIntegral_fiber_of_isGeomConnFibre {X S : Scheme.{0}}
    (f : X ⟶ S) [Smooth f] (s : S) (hne : Nonempty (f.fiber s)) (h : IsGeomConnFibre f s) :
    GeometricallyIntegral (f.fiberToSpecResidueField s) := by
  have : Smooth (f.fiberToSpecResidueField s) := by
    exact MorphismProperty.IsStableUnderBaseChange.of_isPullback (P := @Smooth)
      (IsPullback.of_hasPullback f (S.fromSpecResidueField s)) ‹Smooth f›
  have : GeometricallyConnected (f.fiberToSpecResidueField s) :=
    geometricallyConnected_fiber_of_nonempty f s hne h
  exact TauCeti.AlgebraicGeometry.Smooth.geometricallyIntegral _

/-- A smooth fibre with at least two ordinary irreducible components fails the EGA predicate. -/
theorem not_isGeomConnFibre_of_two_le_ncard {X S : Scheme.{0}} (f : X ⟶ S)
    [Smooth f] (s : S) (hcount : 2 ≤ (irreducibleComponents (f.fiber s)).ncard) :
    ¬ IsGeomConnFibre f s := by
  intro h
  obtain ⟨C, hC⟩ := Set.nonempty_of_ncard_ne_zero (Nat.ne_of_gt (by omega :
    0 < (irreducibleComponents (f.fiber s)).ncard))
  obtain ⟨z, _⟩ := hC.1.nonempty
  have : GeometricallyIntegral (f.fiberToSpecResidueField s) :=
    geometricallyIntegral_fiber_of_isGeomConnFibre f s ⟨z⟩ h
  have : IrreducibleSpace (f.fiber s) :=
    GeometricallyIrreducible.irreducibleSpace_of_subsingleton
      (f := f.fiberToSpecResidueField s)
  rw [irreducibleComponents_eq_singleton, Set.ncard_singleton] at hcount
  omega

/-- The Noetherian case of 0554 spreads ordinary disconnectedness in a smooth family. -/
theorem exists_open_not_isGeomConnFibre_of_two_le_generic_ncard
    {X S : Scheme.{0}} [AlgebraicGeometry.IsNoetherian S] (f : X ⟶ S)
    [Smooth f] [QuasiCompact f] (η : S) (hη : IsGenericPoint η Set.univ)
    (hcount : 2 ≤ (irreducibleComponents (f.fiber η)).ncard) :
    ∃ V : Set S, IsOpen V ∧ η ∈ V ∧ ∀ s ∈ V, ¬ IsGeomConnFibre f s := by
  obtain ⟨V, hV, ⟨x, hx⟩, hLower⟩ :=
    exists_open_ncard_irreducibleComponents_fiber_ge_of_isNoetherian f η hη _ rfl
  refine ⟨V, hV, (hη.mem_open_set_iff hV).2 ⟨x, Set.mem_univ x, hx⟩, ?_⟩
  exact fun s hs => not_isGeomConnFibre_of_two_le_ncard f s (hcount.trans (hLower s hs))

/-- On a Noetherian domain of dimension at most one, a set constant near the
generic point is constructible. -/
theorem isConstructible_of_constant_near_bot {A : Type*} [CommRing A] [IsDomain A]
    [IsNoetherianRing A] [Ring.DimensionLEOne A] {s V : Set (PrimeSpectrum A)}
    (hV : IsOpen V) (hbot : (⊥ : PrimeSpectrum A) ∈ V)
    (hconstant : ∀ y ∈ V, y ∈ s ↔ (⊥ : PrimeSpectrum A) ∈ s) :
    IsConstructible s := by
  classical
  have hfinite : (s \ V).Finite :=
    (finite_compl_of_isOpen hV hbot).subset fun _ h => h.2
  have hclosed : IsClosed (s \ V) := by
    rw [← Set.biUnion_of_singleton (s \ V)]
    apply hfinite.isClosed_biUnion
    intro y hy
    have hy0 : y.asIdeal ≠ ⊥ := by
      intro heq
      have : y = (⊥ : PrimeSpectrum A) := PrimeSpectrum.ext heq
      exact hy.2 (this ▸ hbot)
    exact (PrimeSpectrum.isClosed_singleton_iff_isMaximal y).2
      (Ring.DimensionLEOne.maximalOfPrime hy0 y.isPrime)
  have hopenConstructible {U : Set (PrimeSpectrum A)} (hU : IsOpen U) : IsConstructible U :=
    IsRetrocompact.isConstructible hU (fun _ _ _ => NoetherianSpace.isCompact _)
  have hrest : IsConstructible (s \ V) :=
    (hopenConstructible hclosed.isOpen_compl).of_compl
  by_cases hη : (⊥ : PrimeSpectrum A) ∈ s
  · have hsub : V ⊆ s := fun y hy => (hconstant y hy).2 hη
    have heq : V ∪ (s \ V) = s := by
      ext y
      constructor
      · rintro (hy | hy)
        · exact hsub hy
        · exact hy.1
      · intro hy
        exact if h : y ∈ V then Or.inl h else Or.inr ⟨hy, h⟩
    rw [← heq]
    exact (hopenConstructible hV).union hrest
  · have heq : s \ V = s := by
      ext y
      exact ⟨fun hy => hy.1, fun hy => ⟨hy, fun hyV => hη ((hconstant y hyV).1 hy)⟩⟩
    simpa only [heq] using hrest

end ZInQ.HeightModelM
