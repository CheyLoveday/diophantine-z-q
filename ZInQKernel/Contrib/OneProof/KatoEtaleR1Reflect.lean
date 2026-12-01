import ZInQKernel.Contrib.OneProof.KatoEtaleK16Trace

/-! # Epimorphisms of abelian étale sheaves descend along surjective maps

If `ρ : V ⟶ U` is surjective, a map `φ` of abelian étale sheaves on `U` is an epimorphism as
soon as `ρ^* φ` is one: every point of `U` is the image of a point of `V`, the geometric points
`Spec Ω_x ⟶ V ⟶ U` form a conservative family of points of the small étale site of `U`, and
the stalk of `ρ^* φ` at `Spec Ω_x ⟶ V` is the stalk of `φ` at its image. -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

noncomputable section

namespace ZInQ.Manuscript.RC.KatoSupport

universe u

/-- Epimorphisms are detected after inverse image along a surjective morphism. -/
theorem etaleR1_epi_of_inverseImage_epi {V U : Scheme.{u}} (ρ : V ⟶ U) [Surjective ρ]
    {G G' : EtaleAb U} (φ : G ⟶ G') (hφ : Epi ((etaleInverseImage ρ).map φ)) : Epi φ := by
  let s : ∀ x : V, Spec (.of (SeparableClosure (V.residueField x))) ⟶ U :=
    fun x => etaleResiduePoint V x ≫ ρ
  have hs : ⋃ x, Set.range (s x) = Set.univ := by
    apply Set.eq_univ_of_forall
    intro y
    obtain ⟨x, rfl⟩ := ρ.surjective y
    refine Set.mem_iUnion.mpr ⟨x, default, ?_⟩
    change ρ (etaleResiduePoint V x default) = ρ x
    rw [etaleResiduePoint_apply]
  rw [((Scheme.isConservative_pointSmallEtale s hs).jointlyReflectEpimorphisms
    AddCommGrpCat.{u}).epi_iff]
  rintro ⟨Φ, ⟨x⟩⟩
  change Epi ((Scheme.pointSmallEtale (etaleResiduePoint V x ≫ ρ)).sheafFiber.map φ)
  let e := etaleInverseImageStalkIso ρ (etaleResiduePoint V x)
  let Φx := (Scheme.pointSmallEtale (etaleResiduePoint V x)).sheafFiber (A := AddCommGrpCat.{u})
  have h : (Scheme.pointSmallEtale (etaleResiduePoint V x ≫ ρ)).sheafFiber.map φ =
      e.inv.app G ≫ Φx.map ((etaleInverseImage ρ).map φ) ≫ e.hom.app G' := by
    change _ = e.inv.app G ≫ (etaleInverseImage ρ ⋙ Φx).map φ ≫ e.hom.app G'
    rw [e.hom.naturality, Iso.inv_hom_id_app_assoc]
  have : Epi (Φx.map ((etaleInverseImage ρ).map φ)) := by
    dsimp only [Φx]
    infer_instance
  rw [h]
  infer_instance

end ZInQ.Manuscript.RC.KatoSupport
