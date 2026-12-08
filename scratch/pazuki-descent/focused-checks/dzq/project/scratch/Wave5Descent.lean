import ZInQKernel.Contrib.OneProof.PazukiGlobalDescent

open CategoryTheory AlgebraicGeometry Limits MonoidalCategory CartesianMonoidalCategory
open AlgebraicGeometry.Scheme
open ZInQ.PazukiGlobalDescent

namespace PazukiFocused

section Descent

variable {k R : Type} [Field k] [CharZero k] [IsAlgClosed k]
  [CommRing R] [IsDomain R] [Algebra k R] (A : PkgI3.AbVar k)

axiom chosen_trivialization (t₀ : R →ₐ[k] k)
    (N : (A.X ⊗ affineParameter k R).left.Modules) [N.IsInvertible]
    (e : (Modules.pullback (cover A (affineParameter k R)).left).obj N ≅
      (Modules.pullback (cover A (affineParameter k R)).left).obj
        (𝟙_ (A.X ⊗ affineParameter k R).left.Modules))
    (e₀ : (Modules.pullback (specialFiber A t₀).left).obj N ≅ 𝟙_ A.X.left.Modules) :
    ∃ E : N ≅ 𝟙_ (A.X ⊗ affineParameter k R).left.Modules,
      (Modules.pullback (cover A (affineParameter k R)).left).mapIso E = e

axiom normalized_class (t₀ : R →ₐ[k] k)
    (L : (A.X ⊗ affineParameter k R).left.Pic)
    (hcover : Pic.map (cover A (affineParameter k R)).left L = 1)
    (hfiber : Pic.map (specialFiber A t₀).left L = 1) : L = 1

end Descent

variable {k R F : Type} [Field k] [CharZero k] [IsAlgClosed k]
  [CommRing R] [IsDomain R] [Algebra k R] [Field F] [Algebra k F] (A : PkgI3.AbVar k)

axiom original_field_fibre (t₀ : R →ₐ[k] k) (ρ : R →ₐ[k] F)
    (L : (A.X ⊗ affineParameter k R).left.Pic) (P : (affineParameter k R).left.Pic)
    (hdouble : Pic.map (cover A (affineParameter k R)).left
      (normalizedDifference A t₀ L P) = 1) :
    Pic.map (fieldFiber A ρ).left L =
      Pic.map (fst A.X (affineParameter k F)).left (specialClass A t₀ L)

axiom symmetric_special_class (t₀ : R →ₐ[k] k) (L : (A.X ⊗ affineParameter k R).left.Pic)
    (hL : Pic.map ((GrpObj.inv (X := A.X)) ⊗ₘ 𝟙 (affineParameter k R)).left L = L) :
    Pic.map (GrpObj.inv (X := A.X)).left (specialClass A t₀ L) = specialClass A t₀ L

example (t₀ : R →ₐ[k] k) (ρ : R →ₐ[k] F)
    (L : (A.X ⊗ affineParameter k R).left.Pic) (P : (affineParameter k R).left.Pic)
    (hdouble : Pic.map (cover A (affineParameter k R)).left
      (normalizedDifference A t₀ L P) = 1)
    (hsymm : Pic.map ((GrpObj.inv (X := A.X)) ⊗ₘ 𝟙 (affineParameter k R)).left L = L) :
    ∃ M : A.X.left.Pic,
      Pic.map (GrpObj.inv (X := A.X)).left M = M ∧
        Pic.map (fieldFiber A ρ).left L = Pic.map (fst A.X (affineParameter k F)).left M :=
  ⟨specialClass A t₀ L, specialClass_symmetric A t₀ L hsymm,
    recover_class_on_field_fiber A t₀ ρ L P hdouble⟩

end PazukiFocused
