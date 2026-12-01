module

public import ZInQKernel.Contrib.OneProof.KatoEtaleContinuityBase
public import Mathlib.AlgebraicGeometry.Morphisms.UniversallyOpen

/-! # The affine étale site: coverings and sheaves via finite jointly surjective families

The topology on the small affine étale site `Y.AffineEtale` is induced from the small étale site
by `Scheme.AffineEtale.Spec`. We show:

* `affineEtaleSpec_preservesPullbacks`: `Scheme.AffineEtale.Spec` preserves pullbacks;
* `affineEtale_ofArrows_mem_topology`: a jointly surjective family generates a covering sieve;
* `affineEtale_isSheaf_of_finite`: a type-valued presheaf satisfying the sheaf condition for all
  finite jointly surjective families is a sheaf (compare Stacks 022H: on the affine étale site it
  suffices to check finite coverings, since affine schemes are quasi-compact and étale morphisms
  are open). -/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite

namespace ZInQ.Manuscript.RC.KatoSupport

universe u

attribute [local instance] etaleContinuityHasPullbacksAlong etaleContinuityStableAlong

variable {X Y : Scheme.{u}} (p : Y ⟶ X)

/-! ## Pullbacks in the affine étale site -/

set_option backward.isDefEq.respectTransparency.types false in
/-- The affine étale site preserves pullbacks into the small étale site (needed to compare
fibre products computed in the two sites). -/
scoped instance affineEtaleSpec_preservesPullbacks (X : Scheme.{u}) {A B C : X.AffineEtale}
    (f : A ⟶ C) (g : B ⟶ C) : PreservesLimit (cospan f g) (Scheme.AffineEtale.Spec X) :=
  have : PreservesLimitsOfShape WalkingCospan (Scheme.AffineEtale.Spec X) :=
    inferInstanceAs (PreservesLimitsOfShape WalkingCospan
      (MorphismProperty.CostructuredArrow.toOver @Etale.{u} Scheme.Spec X))
  inferInstance

/-- Precomposing with an isomorphism does not change the set-theoretic range of a morphism
of schemes. -/
lemma scheme_range_iso_hom_comp {P Q R : Scheme.{u}} (e : P ≅ Q) (s : Q ⟶ R) :
    Set.range (e.hom ≫ s) = Set.range s := by
  ext x
  constructor
  · rintro ⟨a, rfl⟩
    exact ⟨e.hom a, (Scheme.Hom.comp_apply _ _ _).symm⟩
  · rintro ⟨b, rfl⟩
    exact ⟨e.inv b, by rw [← Scheme.Hom.comp_apply, Iso.inv_hom_id_assoc]⟩

/-- The range of the second projection of a pullback in the affine étale site is the preimage
of the range of the first map (computed on the underlying schemes). -/
lemma affineEtale_range_pullback_snd (X : Scheme.{u}) {A B C : X.AffineEtale}
    (f : A ⟶ C) (g : B ⟶ C) :
    Set.range ((Scheme.AffineEtale.Spec X).map (pullback.snd f g)).left =
      ((Scheme.AffineEtale.Spec X).map g).left ⁻¹'
        Set.range ((Scheme.AffineEtale.Spec X).map f).left := by
  let F : X.AffineEtale ⥤ Scheme.{u} :=
    Scheme.AffineEtale.Spec X ⋙ Scheme.Etale.forget X ⋙ Over.forget X
  have hF : ∀ {P Q : X.AffineEtale} (h : P ⟶ Q),
      F.map h = ((Scheme.AffineEtale.Spec X).map h).left := fun _ => rfl
  rw [← hF, ← hF, ← hF]
  calc Set.range (F.map (pullback.snd f g))
      = Set.range ((PreservesPullback.iso F f g).hom ≫ pullback.snd (F.map f) (F.map g)) := by
        rw [PreservesPullback.iso_hom_snd]
    _ = Set.range (pullback.snd (F.map f) (F.map g)) := scheme_range_iso_hom_comp _ _
    _ = _ := Scheme.Pullback.range_snd _ _

/-! ## Coverings of the affine étale site -/

/-- C5': a jointly surjective family in the affine étale site generates a covering sieve. -/
theorem affineEtale_ofArrows_mem_topology (X : Scheme.{u}) (V : X.AffineEtale) {ι : Type u}
    (W : ι → X.AffineEtale) (g : ∀ k, W k ⟶ V)
    (hg : ⋃ k, Set.range ((Scheme.AffineEtale.Spec X).map (g k)).left = Set.univ) :
    Sieve.ofArrows W g ∈ Scheme.AffineEtale.topology X V := by
  rw [Scheme.AffineEtale.topology, Functor.mem_inducedTopology_iff_of_isCoverDense,
    Sieve.functorPushforward_ofArrows, Scheme.ofArrows_mem_smallEtaleTopology_iff]
  exact hg

/-- Every covering sieve of the affine étale site contains a finite jointly surjective family:
the base is affine, hence quasi-compact, and étale morphisms are open. -/
lemma affineEtale_exists_finite_of_mem_topology (Y : Scheme.{u}) {V : Y.AffineEtale}
    {S : Sieve V} (hS : S ∈ Scheme.AffineEtale.topology Y V) :
    ∃ (ι : Type u) (_ : Finite ι) (W : ι → Y.AffineEtale) (g : ∀ k, W k ⟶ V),
      (∀ k, S (g k)) ∧
        ⋃ k, Set.range ((Scheme.AffineEtale.Spec Y).map (g k)).left = Set.univ := by
  rw [Scheme.AffineEtale.topology, Functor.mem_inducedTopology_iff_of_isCoverDense] at hS
  let J := Σ Z : Y.AffineEtale, {g : Z ⟶ V // S g}
  have hT : Sieve.ofArrows (fun i : J => (Scheme.AffineEtale.Spec Y).obj i.1)
      (fun i => (Scheme.AffineEtale.Spec Y).map i.2.1) ∈ Y.smallEtaleTopology _ := by
    refine GrothendieckTopology.superset_covering _ ?_ hS
    rintro _ _ ⟨Z, g, h, hg, rfl⟩
    exact (Sieve.ofArrows (fun i : J => (Scheme.AffineEtale.Spec Y).obj i.1)
      (fun i => (Scheme.AffineEtale.Spec Y).map i.2.1)).downward_closed
        (Sieve.ofArrows_mk _ _ (⟨Z, g, hg⟩ : J)) h
  rw [Scheme.ofArrows_mem_smallEtaleTopology_iff] at hT
  have hx (x : ((Scheme.AffineEtale.Spec Y).obj V).left) : ∃ i : J,
      x ∈ Set.range ((Scheme.AffineEtale.Spec Y).map i.2.1).left := by
    simpa [← hT] using Set.mem_univ x
  choose i hi using hx
  have : IsAffine ((Scheme.AffineEtale.Spec Y).obj V).left :=
    inferInstanceAs (IsAffine (Spec _))
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover
    (fun x => Set.range ((Scheme.AffineEtale.Spec Y).map (i x).2.1).left)
    (fun x => (Scheme.Hom.isOpenMap ((Scheme.AffineEtale.Spec Y).map (i x).2.1).left).isOpen_range)
    (fun x _ => Set.mem_iUnion.2 ⟨x, hi x⟩)
  refine ⟨t, inferInstance, fun k => (i k.1).1, fun k => (i k.1).2.1, fun k => (i k.1).2.2, ?_⟩
  refine Set.eq_univ_of_univ_subset (ht.trans ?_)
  simp only [Set.iUnion_subset_iff]
  intro x hxt
  exact Set.subset_iUnion
    (fun k : t => Set.range ((Scheme.AffineEtale.Spec Y).map (i k.1).2.1).left) ⟨x, hxt⟩

/-! ## Sheaves on the affine étale site from finite jointly surjective families -/

/-- C5: a type-valued presheaf on the affine étale site satisfying the sheaf condition for every
finite jointly surjective family is a sheaf (compare Stacks 022H). -/
theorem affineEtale_isSheaf_of_finite (Y : Scheme.{u}) (P : Y.AffineEtaleᵒᵖ ⥤ Type u)
    (h : ∀ (V : Y.AffineEtale) (ι : Type u) [Finite ι] (W : ι → Y.AffineEtale) (g : ∀ k, W k ⟶ V),
      ⋃ k, Set.range ((Scheme.AffineEtale.Spec Y).map (g k)).left = Set.univ →
        Presieve.IsSheafFor P (Presieve.ofArrows W g)) :
    Presieve.IsSheaf (Scheme.AffineEtale.topology Y) P := by
  intro V S hS
  obtain ⟨ι, _, W, g, hgS, hsurj⟩ := affineEtale_exists_finite_of_mem_topology Y hS
  refine Presieve.isSheafFor_subsieve P (S := Sieve.ofArrows W g) ?_ ?_
  · refine (Sieve.generate_le_iff _ S).2 ?_
    rintro _ _ ⟨k⟩
    exact hgS k
  · intro U f
    rw [Sieve.ofArrows, ← Sieve.pullbackArrows_comm, ← Presieve.ofArrows_pullback,
      ← Presieve.isSheafFor_iff_generate]
    refine h U ι _ _ (Set.eq_univ_of_forall fun u => ?_)
    obtain ⟨k, hk⟩ := Set.mem_iUnion.1 (hsurj ▸ Set.mem_univ
      (((Scheme.AffineEtale.Spec Y).map f).left u))
    exact Set.mem_iUnion.2 ⟨k, by rw [affineEtale_range_pullback_snd]; exact hk⟩

end ZInQ.Manuscript.RC.KatoSupport
