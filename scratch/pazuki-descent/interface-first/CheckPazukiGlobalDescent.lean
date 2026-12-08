import ZInQKernel.Contrib.OneProof.PazukiGlobalDescent

/-! Prepared check file for the approved worker. This file has not run. -/

open CategoryTheory Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory
open ZInQ.PazukiGlobalDescent

example {k R F : Type} [Field k] [CharZero k] [IsAlgClosed k] [CommRing R] [IsDomain R]
    [Algebra k R] [Field F] [Algebra k F] (A : PkgI3.AbVar k)
    (t₀ : R →ₐ[k] k) (ρ : R →ₐ[k] F)
    (L : (A.X ⊗ affineParameter k R).left.Pic)
    (P : (affineParameter k R).left.Pic)
    (h : Scheme.Pic.map (cover A (affineParameter k R)).left (normalizedDifference A t₀ L P) = 1) :
    ∃ M : A.X.left.Pic, Scheme.Pic.map (fieldFiber A ρ).left L =
      Scheme.Pic.map (fst A.X (affineParameter k F)).left M :=
  ⟨specialClass A t₀ L, recover_class_on_field_fiber A t₀ ρ L P h⟩

#print axioms ZInQ.PazukiGlobalDescent.idempotent_eq_zero_of_map_eq_zero
#print axioms ZInQ.PazukiGlobalDescent.tensor_sign_eq_one
#print axioms ZInQ.PazukiGlobalDescent.overlap_isPullback_scheme
#print axioms ZInQ.PazukiGlobalDescent.swap_second
#print axioms ZInQ.PazukiGlobalDescent.overlapFunctions_specialize
#print axioms ZInQ.PazukiGlobalDescent.specialized_value_eq_one
#print axioms ZInQ.PazukiGlobalDescent.descend_trivialization
#print axioms ZInQ.PazukiGlobalDescent.normalized_class_eq_one
#print axioms ZInQ.PazukiGlobalDescent.recover_class_on_field_fiber
#print axioms ZInQ.PazukiGlobalDescent.specialClass_symmetric
