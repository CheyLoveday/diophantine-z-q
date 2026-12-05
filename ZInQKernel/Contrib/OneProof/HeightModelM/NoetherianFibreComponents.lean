import ZInQKernel.Contrib.OneProof.HeightModelM.EGA977

/-!
# A lower bound for the number of irreducible components of ordinary fibres

This is the Noetherian-base case of Stacks Project, Tag 0554. The shrinking
argument uses Chevalley's theorem and the scheme-theoretic fibre inclusion.
The private closed-cover counting lemma is adapted from AxiomMath/Stacks,
commit c496df0d9beea9deaeabcea8492605f9a0a2313b, file
StacksFrontier/AlgebraicGeometry/MoreMorphisms/NowhereDenseFibres/Topology.lean
(Apache-2.0).
-/

noncomputable section

open CategoryTheory AlgebraicGeometry TopologicalSpace Topology

universe u

namespace ZInQ.HeightModelM

/-- A finite closed cover with an exclusive point in each member gives a lower
bound on the number of irreducible components of a Noetherian space. -/
private theorem le_ncard_irreducibleComponents_of_isClosed_cover
    {T : Type*} [TopologicalSpace T] [NoetherianSpace T] (n : ℕ) (S : Fin n → Set T)
    (hclosed : ∀ i, IsClosed (S i)) (hcover : ∀ x, ∃ i, x ∈ S i)
    (hexclusive : ∀ i, ∃ x, x ∈ S i ∧ ∀ j, j ≠ i → x ∉ S j) :
    n ≤ (irreducibleComponents T).ncard := by
  classical
  choose p hp using hexclusive
  let C (i : Fin n) : irreducibleComponents T :=
    ⟨irreducibleComponent (p i), irreducibleComponent_mem_irreducibleComponents _⟩
  have hpC (i : Fin n) : p i ∈ (C i).1 := mem_irreducibleComponent
  have hCsub (i : Fin n) : (C i).1 ⊆ S i := by
    obtain ⟨s, hs, hsub⟩ :=
      isIrreducible_iff_sUnion_isClosed.mp (C i).2.1 (Finset.univ.image S)
        (by
          intro s hs
          obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hs
          exact hclosed j)
        (by
          intro x _
          obtain ⟨j, hx⟩ := hcover x
          exact Set.mem_sUnion.mpr
            ⟨S j, Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩, hx⟩)
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hs
    by_cases hji : j = i
    · simpa only [hji] using hsub
    · exact False.elim ((hp i).2 j hji (hsub (hpC i)))
  have hinj : Function.Injective C := by
    intro i j hij
    by_contra hne
    exact (hp i).2 j (Ne.symm hne) (hCsub j (hij ▸ hpC i))
  letI : Fintype (irreducibleComponents T) :=
    NoetherianSpace.finite_irreducibleComponents.fintype
  simpa only [Fintype.card_fin, Set.fintypeCard_eq_ncard] using Fintype.card_le_of_injective C hinj

/-- Membership in an image can be tested on the actual scheme-theoretic fibre. -/
private theorem mem_image_iff_exists_mem_fiber {X Y : Scheme.{u}} (f : X ⟶ Y)
    (A : Set X) (y : Y) :
    y ∈ f '' A ↔ ∃ z : f.fiber y, f.fiberι y z ∈ A := by
  constructor
  · rintro ⟨x, hx, hxy⟩
    have hxrange : x ∈ Set.range (f.fiberι y) := (f.range_fiberι y).ge hxy
    obtain ⟨z, rfl⟩ := hxrange
    exact ⟨z, hx⟩
  · rintro ⟨z, hz⟩
    exact ⟨f.fiberι y z, hz, (f.range_fiberι y).le ⟨z, rfl⟩⟩

/-- Points of the base where the traces cover the fibre and each trace has a
point in none of the other traces. -/
private def coverLocus {X Y : Scheme.{u}} (f : X ⟶ Y) {n : ℕ} (F : Fin n → Set X) : Set Y :=
  {y | (∀ z : f.fiber y, ∃ i, f.fiberι y z ∈ F i) ∧
    ∀ i, ∃ z : f.fiber y, f.fiberι y z ∈ F i ∧ ∀ j, j ≠ i → f.fiberι y z ∉ F j}

private theorem isConstructible_coverLocus {X Y : Scheme.{u}} [AlgebraicGeometry.IsNoetherian Y]
    (f : X ⟶ Y) [LocallyOfFiniteType f] [QuasiCompact f] {n : ℕ}
    (F : Fin n → Set X) (hF : ∀ i, IsConstructible (F i)) :
    IsConstructible (coverLocus f F) := by
  classical
  let part (i : Fin n) : Set X := F i \ ⋃ j : {j : Fin n // j ≠ i}, F j.1
  have mem_part (i : Fin n) (x : X) :
      x ∈ part i ↔ x ∈ F i ∧ ∀ j, j ≠ i → x ∉ F j := by
    change (x ∈ F i ∧ x ∉ ⋃ j : {j : Fin n // j ≠ i}, F j.1) ↔ _
    simp only [Set.mem_iUnion, not_exists, Subtype.forall]
  -- A fibre misses the uncovered set, and meets every exclusive part.
  have heq : coverLocus f F =
      (f '' (⋃ i, F i)ᶜ)ᶜ ∩ ⋂ i, f '' part i := by
    ext y
    change ((∀ z : f.fiber y, ∃ i, f.fiberι y z ∈ F i) ∧ _) ↔
      (y ∉ f '' (⋃ i, F i)ᶜ ∧ y ∈ ⋂ i, f '' part i)
    rw [Set.mem_iInter]
    apply and_congr
    · rw [mem_image_iff_exists_mem_fiber]
      constructor
      · rintro h ⟨z, hz⟩
        exact hz (Set.mem_iUnion.mpr (h z))
      · intro h z
        by_contra hnone
        exact h ⟨z, fun hz => hnone (Set.mem_iUnion.mp hz)⟩
    · apply forall_congr'
      intro i
      rw [mem_image_iff_exists_mem_fiber]
      exact exists_congr fun z => (mem_part i (f.fiberι y z)).symm
  rw [heq]
  apply (f.isConstructible_image (IsConstructible.iUnion hF).compl).compl.inter
  apply IsConstructible.iInter
  intro i
  exact f.isConstructible_image
    ((hF i).sdiff (IsConstructible.iUnion fun j : {j : Fin n // j ≠ i} => hF j.1))

/-- Stacks 0554 over a Noetherian base. If the ordinary generic fibre has n
irreducible components, every ordinary fibre on a nonempty open has at least n. -/
theorem exists_open_ncard_irreducibleComponents_fiber_ge_of_isNoetherian
    {X Y : Scheme.{u}} [AlgebraicGeometry.IsNoetherian Y]
    (f : X ⟶ Y) [LocallyOfFiniteType f] [QuasiCompact f]
    (η : Y) (hη : IsGenericPoint η Set.univ) (n : ℕ)
    (hcomp : (irreducibleComponents (f.fiber η)).ncard = n) :
    ∃ V : Set Y, IsOpen V ∧ V.Nonempty ∧
      ∀ y ∈ V, n ≤ (irreducibleComponents (f.fiber y)).ncard := by
  classical
  by_cases hn : n = 0
  · refine ⟨Set.univ, isOpen_univ, ⟨η, Set.mem_univ _⟩, fun y _ => ?_⟩
    simpa only [hn] using Nat.zero_le (irreducibleComponents (f.fiber y)).ncard
  letI : AlgebraicGeometry.IsNoetherian X :=
    { toIsLocallyNoetherian := LocallyOfFiniteType.isLocallyNoetherian f
      toCompactSpace := QuasiCompact.compactSpace_of_compactSpace f }
  have fiberNoetherian (y : Y) : NoetherianSpace (f.fiber y) :=
    (f.fiberι y).isEmbedding.isInducing.noetherianSpace
  letI : NoetherianSpace (f.fiber η) := fiberNoetherian η
  letI : Fintype (irreducibleComponents (f.fiber η)) :=
    NoetherianSpace.finite_irreducibleComponents.fintype
  have hcard : Fintype.card (irreducibleComponents (f.fiber η)) = n :=
    (Set.fintypeCard_eq_ncard _).trans hcomp
  let e : Fin n ≃ irreducibleComponents (f.fiber η) := (Fintype.equivFinOfCardEq hcard).symm
  let C (i : Fin n) : Set (f.fiber η) := (e i).1
  let F (i : Fin n) : Set X := closure (f.fiberι η '' C i)
  have hCclosed (i : Fin n) : IsClosed (C i) := isClosed_of_mem_irreducibleComponents _ (e i).2
  have hFclosed (i : Fin n) : IsClosed (F i) := isClosed_closure
  have htrace (i : Fin n) (z : f.fiber η) : f.fiberι η z ∈ F i ↔ z ∈ C i := by
    have h : (f.fiberι η) ⁻¹' closure (f.fiberι η '' C i) = C i := by
      rw [← (f.fiberι η).isEmbedding.closure_eq_preimage_closure_image, (hCclosed i).closure_eq]
    exact Set.ext_iff.mp h z
  have hηgood : η ∈ coverLocus f F := by
    constructor
    · intro z
      let D : irreducibleComponents (f.fiber η) :=
        ⟨irreducibleComponent z, irreducibleComponent_mem_irreducibleComponents z⟩
      obtain ⟨i, hi⟩ := e.surjective D
      refine ⟨i, (htrace i z).2 ?_⟩
      change z ∈ (e i).1
      rw [hi]
      exact mem_irreducibleComponent
    · intro i
      let p := (genericPoints.ofComponent (e i)).1
      have hp : IsGenericPoint p (C i) := genericPoints.isGenericPoint_ofComponent (e i)
      refine ⟨p, (htrace i p).2 hp.mem, ?_⟩
      intro j hji hpFj
      have hsub : C i ⊆ C j := (hp.mem_closed_set_iff (hCclosed j)).mp ((htrace j p).1 hpFj)
      have hrev : C j ⊆ C i := (e i).2.2 (e j).2.1 hsub
      exact hji (e.injective (Subtype.ext (Set.Subset.antisymm hrev hsub)))
  have hF (i : Fin n) : IsConstructible (F i) := by
    apply IsConstructible.of_compl
    apply IsRetrocompact.isConstructible (hFclosed i).isOpen_compl
    intro U _ _
    exact NoetherianSpace.isCompact _
  have hηopen : ∀ W : Set Y, IsOpen W → W.Nonempty → η ∈ W := by
    rintro W hW ⟨y, hy⟩
    exact (hη.mem_open_set_iff hW).2 ⟨y, Set.mem_univ _, hy⟩
  obtain ⟨V, hVopen, hηV, hV⟩ :=
    (isConstructible_generic hηopen (isConstructible_coverLocus f F hF)).1 hηgood
  refine ⟨V, hVopen, ⟨η, hηV⟩, ?_⟩
  intro y hy
  letI : NoetherianSpace (f.fiber y) := fiberNoetherian y
  obtain ⟨hcover, hexclusive⟩ := hV hy
  exact le_ncard_irreducibleComponents_of_isClosed_cover n (fun i => (f.fiberι y) ⁻¹' F i)
    (fun i => (hFclosed i).preimage (f.fiberι y).continuous) hcover hexclusive

end ZInQ.HeightModelM
