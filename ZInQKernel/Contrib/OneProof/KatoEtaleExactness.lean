module

public import ZInQKernel.Contrib.OneProof.KatoEtaleClosedSupport

/-! Exactness of the étale inverse image, and of the direct image along the
odd closed immersion given the cited full faithfulness (Stacks Tag 04CA). -/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace ZInQ.Manuscript.RC.KatoSupport

universe u

instance etaleInverseImage_isLeftAdjoint {X Y : Scheme.{u}} (f : X ⟶ Y) :
    (etaleInverseImage f).IsLeftAdjoint :=
  (etaleInverseImageAdjunction f).isLeftAdjoint

instance etaleInverseImage_additive {X Y : Scheme.{u}} (f : X ⟶ Y) :
    (etaleInverseImage f).Additive := by
  have : PreservesBinaryBiproducts (etaleInverseImage f) :=
    preservesBinaryBiproducts_of_preservesBinaryCoproducts _
  exact Functor.additive_of_preservesBinaryBiproducts _

/-- The étale inverse image is exact: it is right exact as a left adjoint and
preserves monomorphisms by the stalk computation. -/
instance etaleInverseImage_preservesFiniteLimits {X Y : Scheme.{u}} (f : X ⟶ Y) :
    PreservesFiniteLimits (etaleInverseImage f) := by
  rw [Functor.preservesFiniteLimits_iff_forall_exact_map_and_mono]
  intro S hS
  have hr := (Functor.preservesFiniteColimits_iff_forall_exact_map_and_epi
    (etaleInverseImage f)).mp inferInstance S hS
  have := hS.mono_f
  exact ⟨hr.1, inferInstance⟩

/-- With the cited full faithfulness, the direct image along a map `i` whose
image together with an open `U` covers `Y`, and which vanishes over `U`,
preserves epimorphisms; it is checked on stalks. -/
theorem etaleDirectImage_preservesEpimorphisms_of_closedSupport {U Z Y : Scheme.{u}}
    (j : U ⟶ Y) [IsOpenImmersion j] (i : Z ⟶ Y)
    (hcover : Set.range j ∪ Set.range i = Set.univ)
    (hi : ∀ H : EtaleAb Z, IsZero ((etaleOrdinaryRestriction j AddCommGrpCat.{u}).obj
      ((etaleDirectImage i AddCommGrpCat.{u}).obj H)))
    [(etaleDirectImage i AddCommGrpCat.{u}).Full] [(etaleDirectImage i AddCommGrpCat.{u}).Faithful] :
    (etaleDirectImage i AddCommGrpCat.{u}).PreservesEpimorphisms where
  preserves {H H'} φ _ := by
    let adj := etaleInverseImageAdjunction i
    let Ω : U ⊕ Z → Type u := Sum.elim (fun x => SeparableClosure (U.residueField x))
      (fun z => SeparableClosure (Z.residueField z))
    let _ : ∀ p, Field (Ω p) := fun p => match p with
      | .inl x => (inferInstance : Field (SeparableClosure (U.residueField x)))
      | .inr z => (inferInstance : Field (SeparableClosure (Z.residueField z)))
    let _ : ∀ p, IsSepClosed (Ω p) := fun p => match p with
      | .inl x => (inferInstance : IsSepClosed (SeparableClosure (U.residueField x)))
      | .inr z => (inferInstance : IsSepClosed (SeparableClosure (Z.residueField z)))
    let s : ∀ p, Spec (.of (Ω p)) ⟶ Y := fun p => match p with
      | .inl x => etaleResiduePoint U x ≫ j
      | .inr z => etaleResiduePoint Z z ≫ i
    have hs : ⋃ p, Set.range (s p) = Set.univ := by
      apply Set.eq_univ_of_forall
      intro y
      rw [Set.mem_iUnion]
      have hy : y ∈ Set.range j ∪ Set.range i := by rw [hcover]; trivial
      rcases hy with ⟨x, rfl⟩ | ⟨z, rfl⟩
      · refine ⟨.inl x, default, ?_⟩
        change j (etaleResiduePoint U x default) = j x
        rw [etaleResiduePoint_apply]
      · refine ⟨.inr z, default, ?_⟩
        change i (etaleResiduePoint Z z default) = i z
        rw [etaleResiduePoint_apply]
    rw [((Scheme.isConservative_pointSmallEtale s hs).jointlyReflectEpimorphisms
      AddCommGrpCat.{u}).epi_iff]
    rintro ⟨Φ, ⟨p⟩⟩
    cases p with
    | inl x =>
      change Epi ((Scheme.pointSmallEtale (etaleResiduePoint U x ≫ j)).sheafFiber.map
        ((etaleDirectImage i AddCommGrpCat.{u}).map φ))
      exact (pointSmallEtale_sheafFiber_isZero j _ _ (hi H')).epi _
    | inr z =>
      change Epi ((Scheme.pointSmallEtale (etaleResiduePoint Z z ≫ i)).sheafFiber.map
        ((etaleDirectImage i AddCommGrpCat.{u}).map φ))
      let e := etaleInverseImageStalkIso i (etaleResiduePoint Z z)
      let Φz := (Scheme.pointSmallEtale (etaleResiduePoint Z z)).sheafFiber (A := AddCommGrpCat.{u})
      have hε : adj.counit.app H ≫ φ = (etaleInverseImage i).map
          ((etaleDirectImage i AddCommGrpCat.{u}).map φ) ≫ adj.counit.app H' :=
        (adj.counit.naturality φ).symm
      have h1 : Φz.map (adj.counit.app H) ≫ Φz.map φ ≫ inv (Φz.map (adj.counit.app H')) =
          Φz.map ((etaleInverseImage i).map ((etaleDirectImage i AddCommGrpCat.{u}).map φ)) := by
        rw [← Φz.map_comp_assoc, hε, Φz.map_comp_assoc, IsIso.hom_inv_id, Category.comp_id]
      have h : (Scheme.pointSmallEtale (etaleResiduePoint Z z ≫ i)).sheafFiber.map
          ((etaleDirectImage i AddCommGrpCat.{u}).map φ) =
          e.inv.app _ ≫ (Φz.map (adj.counit.app H) ≫ Φz.map φ ≫
            inv (Φz.map (adj.counit.app H'))) ≫ e.hom.app _ := by
        rw [h1]
        change _ = e.inv.app _ ≫ (etaleInverseImage i ⋙ Φz).map
          ((etaleDirectImage i AddCommGrpCat.{u}).map φ) ≫ e.hom.app _
        rw [e.hom.naturality, Iso.inv_hom_id_app_assoc]
      have : Epi (Φz.map φ) := by
        dsimp only [Φz]
        infer_instance
      have : IsIso (adj.counit.app H) := inferInstance
      have : IsIso (adj.counit.app H') := inferInstance
      have : IsIso (Φz.map (adj.counit.app H)) := inferInstance
      rw [h]
      infer_instance

open NumberField in
/-- K16: the direct image along the odd closed immersion is exact, given
Stacks Tag 04CA. -/
theorem katoOddDirectImage_preservesEpimorphisms (K : Type u) [Field K] [NumberField K]
    (M : ℕ) [NeZero M]
    [(katoOddDirectImage K M).Full] [(katoOddDirectImage K M).Faithful] :
    (katoOddDirectImage K M).PreservesEpimorphisms :=
  etaleDirectImage_preservesEpimorphisms_of_closedSupport (katoFullOpen K M)
    (oddClosedImmersion K M) (katoFullOpen_union_oddClosed K M)
    (katoOddDirectImage_zero_on_fullOpen K M)

end ZInQ.Manuscript.RC.KatoSupport
