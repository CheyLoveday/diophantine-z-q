module

public import Mathlib.Algebra.Homology.DerivedCategory.HomologySequence
public import Mathlib.Algebra.Homology.DerivedCategory.Plus
public import Mathlib.Algebra.Homology.DerivedCategory.FullyFaithful
public import Mathlib.CategoryTheory.Triangulated.TStructure.ETrunc

/-! # Complexes with cohomology in degrees `0` and `1`

This is the formal core of the degenerate Hochschild–Serre spectral sequence.
Let `X` be an object of the bounded-below derived category with cohomology
only in degrees `0` and `1`. The canonical truncation triangle
`τ_{<1} X ⟶ X ⟶ τ_{≥1} X ⟶ (τ_{<1} X)[1]` has outer terms isomorphic to
`H⁰(X)[0]` and `H¹(X)[-1]`. For a triangulated functor `F` (in the application
a right derived functor), the long exact cohomology sequence of `F` applied to
this triangle gives:

* `H²(F X) ≅ H²(F(τ_{≥1}X))` when `H²` and `H³` of `F(τ_{<1}X)` vanish;
* `H^{n+1}(F(H¹(X)[-1])) ≅ H^n(F(H¹(X)[0]))` (shift);
* the exact sequence
  `0 → H¹(F τ_{<1}X) → H¹(F X) → H¹(F τ_{≥1}X) → H²(F τ_{<1}X)` when
  `H⁰(F τ_{≥1} X) = 0`.

This is the argument of Neukirch–Schmidt–Wingberg, *Cohomology of Number
Fields*, (2.1.5)/(2.4.1) (spectral sequence of a composite functor) in the case
of a two-column `E₂`-page, and of Serre, *Galois Cohomology*, I.2.6(b). -/

@[expose] public noncomputable section

open CategoryTheory Limits Pretriangulated DerivedCategory

namespace ZInQ.Contrib.HochschildSerre

section TwoTerm

variable {𝒜 ℬ : Type*} [Category* 𝒜] [Category* ℬ] [Abelian 𝒜] [Abelian ℬ]
  [HasDerivedCategory 𝒜] [HasDerivedCategory ℬ]

/-- An object of `D⁺` concentrated in degree `n` is the single complex on its
`n`-th cohomology. -/
lemma nonempty_iso_single_homology (Y : Plus 𝒜) (n : ℤ) [Y.IsGE n] [Y.IsLE n] :
    Nonempty (Y ≅ (Plus.singleFunctor 𝒜 n).obj ((Plus.homologyFunctor 𝒜 n).obj Y)) := by
  obtain ⟨A, ⟨e⟩⟩ := DerivedCategory.exists_iso_singleFunctor_obj_of_isGE_of_isLE (Plus.ι.obj Y) n
  let eA : A ≅ (Plus.homologyFunctor 𝒜 n).obj Y :=
    ((singleFunctorCompHomologyFunctorIso 𝒜 n).app A).symm ≪≫ (homologyFunctor 𝒜 n).mapIso e.symm
  exact ⟨Plus.ι.preimageIso (e ≪≫ (DerivedCategory.singleFunctor 𝒜 n).mapIso eA)⟩

/-- A chosen isomorphism `Y ≅ Hⁿ(Y)[-n]` for `Y` concentrated in degree `n`. -/
def isoSingleHomology (Y : Plus 𝒜) (n : ℤ) [Y.IsGE n] [Y.IsLE n] :
    Y ≅ (Plus.singleFunctor 𝒜 n).obj ((Plus.homologyFunctor 𝒜 n).obj Y) :=
  (nonempty_iso_single_homology Y n).some

variable (X : Plus 𝒜)

/-- The canonical truncation triangle `τ_{<1} X ⟶ X ⟶ τ_{≥1} X ⟶ (τ_{<1} X)[1]`. -/
def lowTruncTriangle : Triangle (Plus 𝒜) := (Plus.TStructure.t.triangleLTGE 1).obj X

lemma lowTruncTriangle_distinguished : lowTruncTriangle X ∈ distTriang _ :=
  Plus.TStructure.t.triangleLTGE_distinguished 1 X

lemma lowTruncTriangle_obj₂ : (lowTruncTriangle X).obj₂ = X := rfl

instance lowTruncTriangle_obj₁_isLE : (lowTruncTriangle X).obj₁.IsLE 0 :=
  Plus.TStructure.t.isLE_truncLT_obj X 1 0

instance lowTruncTriangle_obj₃_isGE : (lowTruncTriangle X).obj₃.IsGE 1 :=
  Plus.TStructure.t.isGE_truncGE_obj X 1 1

instance lowTruncTriangle_obj₁_isGE [X.IsGE 0] : (lowTruncTriangle X).obj₁.IsGE 0 := by
  have : Plus.TStructure.t.IsGE ((Plus.TStructure.t.eTruncLT.obj ((1 : ℤ) : EInt)).obj X) 0 :=
    inferInstance
  exact this

instance lowTruncTriangle_obj₃_isLE [X.IsLE 1] : (lowTruncTriangle X).obj₃.IsLE 1 := by
  have : Plus.TStructure.t.IsLE ((Plus.TStructure.t.eTruncGE.obj ((1 : ℤ) : EInt)).obj X) 1 :=
    inferInstance
  exact this

/-- The truncation triangle in `D(𝒜)`. -/
abbrev lowTruncTriangleι : Triangle (DerivedCategory 𝒜) :=
  Plus.ι.mapTriangle.obj (lowTruncTriangle X)

lemma lowTruncTriangleι_distinguished : lowTruncTriangleι X ∈ distTriang _ :=
  Plus.ι.map_distinguished _ (lowTruncTriangle_distinguished X)

/-- `H⁰(τ_{<1} X) ≅ H⁰(X)` via the first map of the triangle. -/
lemma isIso_H0_lowTrunc_mor₁ :
    IsIso ((homologyFunctor 𝒜 0).map (Plus.ι.map (lowTruncTriangle X).mor₁)) := by
  let T := lowTruncTriangleι X
  have hT := lowTruncTriangleι_distinguished X
  have h₃ : ∀ i : ℤ, i < 1 → IsZero ((homologyFunctor 𝒜 i).obj T.obj₃) := fun i hi =>
    Plus.isZero_homology_of_isGE (lowTruncTriangle X).obj₃ 1 i hi
  have hm : Mono ((homologyFunctor 𝒜 0).map T.mor₁) :=
    (HomologySequence.mono_homologyMap_mor₁_iff T hT (-1) 0).2 ((h₃ (-1) (by lia)).eq_of_src _ _)
  have he : Epi ((homologyFunctor 𝒜 0).map T.mor₁) :=
    (HomologySequence.epi_homologyMap_mor₁_iff T hT 0).2 ((h₃ 0 (by lia)).eq_of_tgt _ _)
  exact isIso_of_mono_of_epi ((homologyFunctor 𝒜 0).map T.mor₁)

/-- `H¹(X) ≅ H¹(τ_{≥1} X)` via the second map of the triangle. -/
lemma isIso_H1_lowTrunc_mor₂ :
    IsIso ((homologyFunctor 𝒜 1).map (Plus.ι.map (lowTruncTriangle X).mor₂)) := by
  let T := lowTruncTriangleι X
  have hT := lowTruncTriangleι_distinguished X
  have h₁ : ∀ i : ℤ, 0 < i → IsZero ((homologyFunctor 𝒜 i).obj T.obj₁) := fun i hi =>
    Plus.isZero_homology_of_isLE (lowTruncTriangle X).obj₁ 0 i hi
  have hm : Mono ((homologyFunctor 𝒜 1).map T.mor₂) :=
    (HomologySequence.mono_homologyMap_mor₂_iff T hT 1).2 ((h₁ 1 (by lia)).eq_of_src _ _)
  have he : Epi ((homologyFunctor 𝒜 1).map T.mor₂) :=
    (HomologySequence.epi_homologyMap_mor₂_iff T hT 1 2).2 ((h₁ 2 (by lia)).eq_of_tgt _ _)
  exact isIso_of_mono_of_epi ((homologyFunctor 𝒜 1).map T.mor₂)

/-- `τ_{<1} X ≅ H⁰(X)[0]` for `X ≥ 0`. -/
def lowTruncObj₁Iso [X.IsGE 0] :
    (lowTruncTriangle X).obj₁ ≅ (Plus.singleFunctor 𝒜 0).obj ((Plus.homologyFunctor 𝒜 0).obj X) :=
  isoSingleHomology _ 0 ≪≫ (Plus.singleFunctor 𝒜 0).mapIso
    (@asIso _ _ _ _ _ (isIso_H0_lowTrunc_mor₁ X))

/-- `τ_{≥1} X ≅ H¹(X)[-1]` for `X ≤ 1`. -/
def lowTruncObj₃Iso [X.IsLE 1] :
    (lowTruncTriangle X).obj₃ ≅ (Plus.singleFunctor 𝒜 1).obj ((Plus.homologyFunctor 𝒜 1).obj X) :=
  isoSingleHomology _ 1 ≪≫ (Plus.singleFunctor 𝒜 1).mapIso
    (@asIso _ _ _ _ _ (isIso_H1_lowTrunc_mor₂ X)).symm

end TwoTerm

section Functor

variable {𝒜 ℬ : Type*} [Category* 𝒜] [Category* ℬ] [Abelian 𝒜] [Abelian ℬ]
  [HasDerivedCategory 𝒜] [HasDerivedCategory ℬ]
  (F : Plus 𝒜 ⥤ Plus ℬ) [F.CommShift ℤ] [F.IsTriangulated]

/-- The truncation triangle of `X`, after `F`, in `D(ℬ)`. -/
abbrev lowTruncTriangleF (X : Plus 𝒜) : Triangle (DerivedCategory ℬ) :=
  (F ⋙ Plus.ι).mapTriangle.obj (lowTruncTriangle X)

lemma lowTruncTriangleF_distinguished (X : Plus 𝒜) : lowTruncTriangleF F X ∈ distTriang _ :=
  (F ⋙ Plus.ι).map_distinguished _ (lowTruncTriangle_distinguished X)

/-- Shift for a single complex: `H^{n}(F(A[-1])) ≅ H^{m}(F(A[0]))` for `m + 1 = n`. -/
def homologySingleOneIso (A : 𝒜) (n m : ℤ) (h : m + 1 = n) :
    (homologyFunctor ℬ n).obj (Plus.ι.obj (F.obj ((Plus.singleFunctor 𝒜 1).obj A))) ≅
      (homologyFunctor ℬ m).obj (Plus.ι.obj (F.obj ((Plus.singleFunctor 𝒜 0).obj A))) :=
  (homologyFunctor ℬ n).mapIso (Plus.ι.mapIso (F.mapIso
      (((Plus.singleFunctors 𝒜).shiftIso (-1) 1 0 (by lia)).app A).symm) ≪≫
      Plus.ι.mapIso ((F.commShiftIso (-1 : ℤ)).app _) ≪≫
      (Plus.ι.commShiftIso (-1 : ℤ)).app _) ≪≫
    ((homologyFunctor ℬ 0).shiftIso (-1) n m (by lia)).app _

/-- **Degree-two edge isomorphism.** If `H²` and `H³` of `F(τ_{<1} X)` vanish, the
second map of the triangle is an isomorphism `H²(F X) ≅ H²(F(τ_{≥1} X))`. -/
lemma isIso_H2_lowTruncF_mor₂ (X : Plus 𝒜)
    (h₂ : IsZero ((homologyFunctor ℬ 2).obj (lowTruncTriangleF F X).obj₁))
    (h₃ : IsZero ((homologyFunctor ℬ 3).obj (lowTruncTriangleF F X).obj₁)) :
    IsIso ((homologyFunctor ℬ 2).map (lowTruncTriangleF F X).mor₂) := by
  let T := lowTruncTriangleF F X
  have hT := lowTruncTriangleF_distinguished F X
  have : Mono ((homologyFunctor ℬ 2).map T.mor₂) :=
    (HomologySequence.mono_homologyMap_mor₂_iff T hT 2).2 (h₂.eq_of_src _ _)
  have : Epi ((homologyFunctor ℬ 2).map T.mor₂) :=
    (HomologySequence.epi_homologyMap_mor₂_iff T hT 2 3).2 (h₃.eq_of_tgt _ _)
  exact isIso_of_mono_of_epi _

/-- Injectivity of the first map in degree one when `H⁰(F(τ_{≥1}X)) = 0`. -/
lemma mono_H1_lowTruncF_mor₁ (X : Plus 𝒜)
    (h : IsZero ((homologyFunctor ℬ 0).obj (lowTruncTriangleF F X).obj₃)) :
    Mono ((homologyFunctor ℬ 1).map (lowTruncTriangleF F X).mor₁) :=
  (HomologySequence.mono_homologyMap_mor₁_iff _ (lowTruncTriangleF_distinguished F X) 0 1).2
    (h.eq_of_src _ _)

lemma exact_H1_lowTruncF (X : Plus 𝒜) :
    (ShortComplex.mk ((homologyFunctor ℬ 1).map (lowTruncTriangleF F X).mor₁)
      ((homologyFunctor ℬ 1).map (lowTruncTriangleF F X).mor₂)
      (by simp only [← Functor.map_comp,
        comp_distTriang_mor_zero₁₂ _ (lowTruncTriangleF_distinguished F X),
        Functor.map_zero])).Exact :=
  HomologySequence.exact₂ _ (lowTruncTriangleF_distinguished F X) 1

lemma exact_H1_lowTruncF_δ (X : Plus 𝒜) :
    (ShortComplex.mk ((homologyFunctor ℬ 1).map (lowTruncTriangleF F X).mor₂)
      (HomologySequence.δ (lowTruncTriangleF F X) 1 2)
      (HomologySequence.comp_δ _ (lowTruncTriangleF_distinguished F X) 1 2)).Exact :=
  HomologySequence.exact₃ _ (lowTruncTriangleF_distinguished F X) 1 2

end Functor

end ZInQ.Contrib.HochschildSerre
