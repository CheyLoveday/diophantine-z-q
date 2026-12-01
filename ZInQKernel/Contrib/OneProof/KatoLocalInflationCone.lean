module

public import Mathlib.Algebra.Homology.DerivedCategory.HomologySequence

/-! The canonical degree-two arrow in the cone of local inflation.

For the odd-place comparison, the source of inflation is residue cohomology
with inertia-invariant coefficients; its degrees two and three vanish.
This file handles the canonical arrows, not the étale identification of
the geometric localization triangle. -/

public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated

namespace ZInQ.Manuscript.RC.KatoSupport

open DerivedCategory
open CochainComplex.mappingCone

universe u v w
variable {C : Type u} [Category.{v} C] [Abelian C] [HasDerivedCategory.{w} C]

/-- The map to the local cone is induced by the canonical inclusion, not
by an independently chosen isomorphism of degree-two objects. -/
noncomputable abbrev localInflationTriangle {A L : CochainComplex C ℤ} (infl : A ⟶ L) :
    Triangle (DerivedCategory C) := Q.mapTriangle.obj (triangle infl)

/-- If the unramified term has no cohomology in degrees two and three, the
canonical arrow from ordinary local cohomology to the cone is an isomorphism
in degree two. In the arithmetic application these are residue-field
vanishings, not vanishings of the ordinary local field cohomology. -/
theorem isIso_H2_localInflationCone {A L : CochainComplex C ℤ} (infl : A ⟶ L)
    (h₂ : IsZero ((homologyFunctor C 2).obj (Q.obj A)))
    (h₃ : IsZero ((homologyFunctor C 3).obj (Q.obj A))) :
    IsIso ((homologyFunctor C 2).map (Q.map (inr infl))) := by
  let T := localInflationTriangle infl
  have hT : T ∈ distTriang (DerivedCategory C) := mappingCone_triangle_distinguished infl
  change IsIso ((homologyFunctor C 2).map T.mor₂)
  have : Mono ((homologyFunctor C 2).map T.mor₂) :=
    (HomologySequence.mono_homologyMap_mor₂_iff T hT 2).2 (h₂.eq_of_src _ _)
  have : Epi ((homologyFunctor C 2).map T.mor₂) :=
    (HomologySequence.epi_homologyMap_mor₂_iff T hT 2 3).2 (h₃.eq_of_tgt _ _)
  exact isIso_of_mono_of_epi _

/-- The degree-two comparison with ordinary local cohomology, with the
canonical inclusion as its forward map. -/
noncomputable def H2LocalInflationIso {A L : CochainComplex C ℤ} (infl : A ⟶ L)
    (h₂ : IsZero ((homologyFunctor C 2).obj (Q.obj A)))
    (h₃ : IsZero ((homologyFunctor C 3).obj (Q.obj A))) :
    (homologyFunctor C 2).obj (localInflationTriangle infl).obj₂ ≅
      (homologyFunctor C 2).obj (localInflationTriangle infl).obj₃ :=
  @asIso _ _ _ _ ((homologyFunctor C 2).map (localInflationTriangle infl).mor₂)
    (isIso_H2_localInflationCone infl h₂ h₃)

@[simp] theorem H2LocalInflationIso_hom {A L : CochainComplex C ℤ} (infl : A ⟶ L)
    (h₂ : IsZero ((homologyFunctor C 2).obj (Q.obj A)))
    (h₃ : IsZero ((homologyFunctor C 3).obj (Q.obj A))) :
    (H2LocalInflationIso infl h₂ h₃).hom = (homologyFunctor C 2).map (Q.map (inr infl)) := by
  unfold H2LocalInflationIso
  rfl

/-- The inclusion of ordinary local cochains into the cone of inflation is
natural for a commuting square. For the arithmetic application, that square
comes from coefficient reduction or from summed trace on the exact local
and residue cochains. -/
theorem H2_localInflationCone_naturality
    {A L A' L' : CochainComplex C ℤ} (infl : A ⟶ L) (infl' : A' ⟶ L')
    (a : A ⟶ A') (l : L ⟶ L') (h : infl ≫ l = a ≫ infl') :
    (homologyFunctor C 2).map (Q.map (inr infl)) ≫
          (homologyFunctor C 2).map (Q.map (map infl infl' a l h)) =
      (homologyFunctor C 2).map (Q.map l) ≫
          (homologyFunctor C 2).map (Q.map (inr infl')) := by
  rw [← Functor.map_comp, ← Functor.map_comp, ← Functor.map_comp, ← Functor.map_comp]
  congr 2
  exact (triangleMap infl infl' a l h).comm₂

/-- On the specified global-to-local square, transport the actual map into
the geometric cone by the comparison over ordinary local restriction.
No sign or change of representative is inserted on the restriction map. -/
theorem H2_boundary_then_inv_inclusion
    {G : Triangle (DerivedCategory C)} {A L : CochainComplex C ℤ} (infl : A ⟶ L)
    (c : G ⟶ localInflationTriangle infl)
    (h₂ : IsZero ((homologyFunctor C 2).obj (Q.obj A)))
    (h₃ : IsZero ((homologyFunctor C 3).obj (Q.obj A))) :
    (homologyFunctor C 2).map G.mor₂ ≫ (homologyFunctor C 2).map c.hom₃ ≫
      (H2LocalInflationIso infl h₂ h₃).inv = (homologyFunctor C 2).map c.hom₂ := by
  have hc : (homologyFunctor C 2).map G.mor₂ ≫ (homologyFunctor C 2).map c.hom₃ =
      (homologyFunctor C 2).map c.hom₂ ≫ (H2LocalInflationIso infl h₂ h₃).hom := by
    change (homologyFunctor C 2).map G.mor₂ ≫ (homologyFunctor C 2).map c.hom₃ =
      (homologyFunctor C 2).map c.hom₂ ≫ (homologyFunctor C 2).map (localInflationTriangle infl).mor₂
    rw [← Functor.map_comp, ← Functor.map_comp, c.comm₂]
  rw [← Category.assoc, hc, Category.assoc, Iso.hom_inv_id, Category.comp_id]

/-- A comparison which is an isomorphism on the boundary term identifies the
image of degree-two cohomology of the smaller open's ordinary pushforward
with the kernel of the ordinary local restriction. The proof does not need
vanishing of degree-one cohomology of the boundary; that vanishing is needed
separately for injectivity of the first map. -/
theorem H2_exact_at_ordinaryRestriction
    {G : Triangle (DerivedCategory C)} (hG : G ∈ distTriang (DerivedCategory C))
    {A L : CochainComplex C ℤ} (infl : A ⟶ L) (c : G ⟶ localInflationTriangle infl)
    [IsIso c.hom₃]
    (h₂ : IsZero ((homologyFunctor C 2).obj (Q.obj A)))
    (h₃ : IsZero ((homologyFunctor C 3).obj (Q.obj A))) :
    ∃ hzero : (homologyFunctor C 2).map G.mor₁ ≫ (homologyFunctor C 2).map c.hom₂ = 0,
      (ShortComplex.mk _ _ hzero).Exact := by
  let S := ShortComplex.mk ((homologyFunctor C 2).map G.mor₁)
    ((homologyFunctor C 2).map G.mor₂)
    (by simp only [← Functor.map_comp, comp_distTriang_mor_zero₁₂ _ hG, Functor.map_zero])
  let e := asIso ((homologyFunctor C 2).map c.hom₃) ≪≫ (H2LocalInflationIso infl h₂ h₃).symm
  have he : S.g ≫ e.hom = (homologyFunctor C 2).map c.hom₂ :=
    H2_boundary_then_inv_inclusion infl c h₂ h₃
  have hz : S.f ≫ (homologyFunctor C 2).map c.hom₂ = 0 := by
    rw [← he, ← Category.assoc, S.zero, Limits.zero_comp]
  refine ⟨hz, ShortComplex.exact_of_iso ?_ (HomologySequence.exact₂ G hG 2)⟩
  refine ShortComplex.isoMk (Iso.refl _) (Iso.refl _) e ?_ ?_
  · simp
  · change 𝟙 _ ≫ (homologyFunctor C 2).map c.hom₂ = S.g ≫ e.hom
    rw [Category.id_comp, he]

end ZInQ.Manuscript.RC.KatoSupport
