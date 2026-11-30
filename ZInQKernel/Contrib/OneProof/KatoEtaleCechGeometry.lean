module

public import ZInQKernel.Contrib.OneProof.KatoEtaleCechDefs

/-! Geometric inputs for the Čech computation on the small étale site:
finite products of affine étale schemes over an affine base are affine (they are wide fibre
products over the base), and covering sieves of an affine étale `W → Y` are refined by finite
families of affine étale `W`-schemes which jointly cover `W` (quasi-compactness of `W` and
openness of étale morphisms). -/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite

namespace ZInQ.Manuscript.RC.KatoSupport

universe u

/-- finite products in `Z.Etale` of objects with affine total space, over affine `Z`, are affine -/
theorem etale_isAffine_piObj {Z : Scheme.{u}} [IsAffine Z] {σ : Type} [Finite σ]
    (V : σ → Z.Etale) (hV : ∀ a, IsAffine (V a).left) : IsAffine (∏ᶜ V).left := by
  have := Fintype.ofFinite σ
  let G := Scheme.Etale.forget Z
  let F : Discrete σ ⥤ CategoryTheory.Over Z := Discrete.functor V ⋙ G
  have hc : IsLimit (G.mapCone (limit.cone (Discrete.functor V))) :=
    isLimitOfPreserves G (limit.isLimit _)
  have hc' := IsLimit.ofRightAdjoint
    (CategoryTheory.Over.ConstructProducts.conesEquiv Z F).toAdjunction hc
  have : ∀ i, IsAffine
      ((CategoryTheory.Over.ConstructProducts.widePullbackDiagramOfDiagramOver Z F).obj i) := by
    rintro (_ | a)
    · exact ‹IsAffine Z›
    · exact hV a
  exact Scheme.isAffine_of_isLimit _ hc'

set_option backward.isDefEq.respectTransparency false in
/-- The structure morphism of the terminal object of `X.Etale` is injective on points. -/
theorem cechGeom_terminal_hom_injective (X : Scheme.{u}) :
    Function.Injective (⊤_ X.Etale).hom := by
  let e : ⊤_ X.Etale ≅ MorphismProperty.Over.mk ⊤ (𝟙 X)
      (MorphismProperty.id_mem (@Etale : MorphismProperty Scheme.{u}) X) :=
    terminalIsTerminal.uniqueUpToIso
      (MorphismProperty.Over.mkIdTerminal (@Etale : MorphismProperty Scheme.{u}) X)
  let e' := (Scheme.Etale.forget X ⋙ CategoryTheory.Over.forget X).mapIso e
  have he : e'.hom = (⊤_ X.Etale).hom := by
    exact (Category.comp_id _).symm.trans (MorphismProperty.Over.w e.hom)
  rw [← he]
  exact e'.hom.isOpenEmbedding.injective

set_option backward.isDefEq.respectTransparency false in
/-- covering sieves of an affine étale `W → Y` are refined by finite families of affine étale
`W`-schemes which cover the terminal object of `W.left.Etale` -/
theorem etale_exists_finite_affine_refinement {Y : Scheme.{u}} (W : Y.Etale) [IsAffine W.left]
    (S : Sieve W) (hS : S ∈ Y.smallEtaleTopology W) :
    ∃ (ι : Type u) (_ : Finite ι) (U : ι → W.left.Etale),
      (∀ a, IsAffine (U a).left) ∧
      Sieve.ofArrows U (fun a => terminal.from (U a)) ∈ W.left.smallEtaleTopology (⊤_ W.left.Etale) ∧
      ∀ a, S.arrows (MorphismProperty.Over.homMk (U a).hom rfl trivial :
        (etalePostcompose W.hom).obj (U a) ⟶ W) := by
  let J := Σ Z : Y.Etale, {g : Z ⟶ W // S g}
  have hT : Sieve.ofArrows (fun i : J => i.1) (fun i => i.2.1) ∈ Y.smallEtaleTopology W := by
    refine GrothendieckTopology.superset_covering _ ?_ hS
    intro Z g hg
    exact Sieve.ofArrows_mk (fun i : J => i.1) (fun i => i.2.1) (⟨Z, g, hg⟩ : J)
  rw [Scheme.ofArrows_mem_smallEtaleTopology_iff] at hT
  have hx (x : W.left) : ∃ (i : J) (V : i.1.left.Opens), IsAffineOpen V ∧
      x ∈ i.2.1.left '' (V : Set i.1.left) := by
    have hxu : x ∈ ⋃ i : J, Set.range i.2.1.left := by rw [hT]; exact Set.mem_univ x
    obtain ⟨i, y, rfl⟩ := Set.mem_iUnion.1 hxu
    obtain ⟨V, hV, hyV, -⟩ := exists_isAffineOpen_mem_and_subset
      (TopologicalSpace.Opens.mem_top y)
    exact ⟨i, V, hV, y, hyV, rfl⟩
  choose i V hV hxV using hx
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover
    (fun x => i x |>.2.1.left '' (V x : Set (i x).1.left))
    (fun x => (i x).2.1.left.isOpenMap _ (V x).isOpen)
    (fun x _ => Set.mem_iUnion.2 ⟨x, hxV x⟩)
  let U : t → W.left.Etale := fun k => Scheme.Etale.mk ((V k.1).ι ≫ (i k.1).2.1.left)
  refine ⟨t, inferInstance, U, fun k => hV k.1, ?_, ?_⟩
  · rw [Scheme.ofArrows_mem_smallEtaleTopology_iff]
    refine Set.eq_univ_of_forall fun x0 => ?_
    obtain ⟨x, hxt, hx⟩ := Set.mem_iUnion₂.1 (ht (Set.mem_univ ((⊤_ W.left.Etale).hom x0)))
    obtain ⟨v, hv, hvx⟩ := hx
    have hv' : v ∈ Set.range (V x).ι := by rw [Scheme.Opens.range_ι]; exact hv
    obtain ⟨v', rfl⟩ := hv'
    refine Set.mem_iUnion.2 ⟨⟨x, hxt⟩, v', ?_⟩
    apply cechGeom_terminal_hom_injective
    have hw := congrArg (fun f => f v') (MorphismProperty.Over.w (terminal.from (U ⟨x, hxt⟩)))
    simp only [Scheme.Hom.comp_apply] at hw
    exact hw.trans ((Scheme.Hom.comp_apply _ _ _).trans hvx)
  · intro k
    let h : (etalePostcompose W.hom).obj (U k) ⟶ (i k.1).1 :=
      MorphismProperty.Over.homMk (V k.1).ι
        (by
          change _ = ((V k.1).ι ≫ (i k.1).2.1.left) ≫ W.hom
          rw [Category.assoc, MorphismProperty.Over.w]) trivial
    have : (MorphismProperty.Over.homMk (U k).hom rfl trivial :
        (etalePostcompose W.hom).obj (U k) ⟶ W) = h ≫ (i k.1).2.1 := by
      ext1
      rfl
    rw [this]
    exact S.downward_closed (i k.1).2.2 h

end ZInQ.Manuscript.RC.KatoSupport
