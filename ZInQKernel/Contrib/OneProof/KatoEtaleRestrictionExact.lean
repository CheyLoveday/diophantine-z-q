module

public import ZInQKernel.Contrib.OneProof.KatoEtaleOrdinaryRestriction
public import Mathlib.CategoryTheory.Sites.PreservesLocallyBijective
public import Mathlib.CategoryTheory.Sites.EpiMono

/-! Restriction of étale sheaves along an étale map is exact. The packet already
shows left exactness; here postcomposition with an étale map is cocontinuous,
so restriction also preserves epimorphisms (local surjectivity). -/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace ZInQ.Manuscript.RC.KatoSupport

universe u

local instance : MorphismProperty.IsStableUnderComposition (@Etale : MorphismProperty Scheme.{u}) where
  comp_mem f g hf hg := by
    let _ : Etale f := hf
    let _ : Etale g := hg
    exact Etale.etale_comp f g

set_option backward.isDefEq.respectTransparency false in
/-- A covering family of the image of a neighborhood consists of the same
étale schemes, now over `V` by composition, so its preimage sieve covers. -/
instance etalePostcompose_isCocontinuous {V X : Scheme.{u}} (h : V ⟶ X) [Etale h] :
    Functor.IsCocontinuous (etalePostcompose h) V.smallEtaleTopology X.smallEtaleTopology where
  cover_lift {W} {S} hS := by
    obtain ⟨ι, Z, f, rfl⟩ := S.exists_eq_ofArrows
    have hc := (Scheme.ofArrows_mem_smallEtaleTopology_iff f).mp hS
    let Z' : ι → V.Etale := fun i =>
      MorphismProperty.Over.mk ⊤ ((f i).left ≫ W.hom) (by infer_instance)
    let f' : ∀ i, Z' i ⟶ W := fun i => MorphismProperty.Over.homMk (f i).left rfl trivial
    apply V.smallEtaleTopology.superset_covering (S := Sieve.ofArrows Z' f')
    · rintro T a ⟨Y, b, _, ⟨i⟩, rfl⟩
      let e : (etalePostcompose h).obj (Z' i) ⟶ Z i :=
        MorphismProperty.Over.homMk (𝟙 _) (by
          simpa [Z'] using (CategoryTheory.Over.w (f i).toCommaMorphism).symm) trivial
      have hfe : e ≫ f i = (etalePostcompose h).map (f' i) := by
        apply MorphismProperty.Over.Hom.ext
        change 𝟙 _ ≫ (f i).left = (f i).left
        exact Category.id_comp _
      refine ⟨Z i, (etalePostcompose h).map b ≫ e, f i, ⟨i⟩, ?_⟩
      rw [Category.assoc, hfe, ← Functor.map_comp]
    · exact (Scheme.ofArrows_mem_smallEtaleTopology_iff f').mpr hc

/-- Restriction along an étale map preserves epimorphisms of abelian sheaves,
since epimorphisms of sheaves are the locally surjective maps. -/
instance etaleOrdinaryRestriction_preservesEpimorphisms {V X : Scheme.{u}} (h : V ⟶ X)
    [Etale h] : (etaleOrdinaryRestriction h AddCommGrpCat.{u}).PreservesEpimorphisms where
  preserves {F G} φ _ := by
    have : Sheaf.IsLocallySurjective φ :=
      (Sheaf.isLocallySurjective_iff_epi' (φ := φ)).mpr inferInstance
    have : Presheaf.IsLocallySurjective V.smallEtaleTopology
        (Functor.whiskerLeft (etalePostcompose h).op φ.hom) :=
      Presheaf.isLocallySurjective_whisker _ X.smallEtaleTopology (etalePostcompose h) φ.hom
    exact (Sheaf.isLocallySurjective_iff_epi'
      (φ := (etaleOrdinaryRestriction h AddCommGrpCat.{u}).map φ)).mp this

end ZInQ.Manuscript.RC.KatoSupport
