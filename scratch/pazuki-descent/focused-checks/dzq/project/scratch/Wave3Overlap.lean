import ZInQKernel.Contrib.OneProof.PazukiGlobalDescent.DoublingOverlap

open CategoryTheory AlgebraicGeometry Limits MonoidalCategory CartesianMonoidalCategory
open ZInQ.PazukiGlobalDescent

namespace PazukiFocused

variable {k : Type} [Field k] (A : PkgI3.AbVar k)
  (T : Over (Spec (.of k)))

axiom overlap_pullback :
    IsPullback (firstProjection A T).left (secondProjection A T).left
      (cover A T).left (cover A T).left

axiom swap_first_leg : swap A T ≫ firstProjection A T = secondProjection A T

axiom swap_second_leg : swap A T ≫ secondProjection A T = firstProjection A T

axiom swap_kernel_parameter :
    swap A T ≫ toKernelParameter A T = toKernelParameter A T

example {Y : Scheme.{0}} (u v : Y ⟶ (A.X ⊗ T).left)
    (h : u ≫ (cover A T).left = v ≫ (cover A T).left) :
    ∃ g : Y ⟶ (overlap A T).left,
      g ≫ (firstProjection A T).left = u ∧ g ≫ (secondProjection A T).left = v :=
  (overlap_isPullback_scheme A T).exists_lift u v h

end PazukiFocused
