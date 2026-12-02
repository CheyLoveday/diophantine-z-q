import ZInQKernel.Contrib.OneProof.SmoothNormal.Raynaud

/-!
# Two interfaces for sheaves of modules on schemes

The projective-presentation results state invertibility as `Scheme.Modules.IsInvertible` (a local
trivialization at every point) and frames as `Scheme.Modules.IsFrameOn`; the cohomology and
divisor results state them as `SheafOfModules.IsInvertible` and `Scheme.Modules.IsFreeGenerator`.
This file proves that the two notions agree in each case.
-/

set_option autoImplicit false

open CategoryTheory AlgebraicGeometry

namespace Y3Buzzard.AbProj.Bridge

universe u

/-- The two notions of an invertible sheaf of modules on a scheme agree. -/
theorem isInvertible_iff_sheafOfModules_isInvertible {X : Scheme.{u}} (M : X.Modules) :
    M.IsInvertible ↔ SheafOfModules.IsInvertible M :=
  ⟨fun h => (Scheme.Modules.isInvertible_iff_forall_exists_pullback_unit M).2 h.exists_trivialization,
    fun h => ⟨(Scheme.Modules.isInvertible_iff_forall_exists_pullback_unit M).1 h⟩⟩

/-- A section over `U` is a frame on `U` exactly when it is a free generator over `U`. -/
theorem isFrameOn_self_iff_isFreeGenerator {X : Scheme.{u}} {M : X.Modules} {U : X.Opens}
    (s : M.presheaf.obj (Opposite.op U)) :
    Scheme.Modules.IsFrameOn s U ↔ Scheme.Modules.IsFreeGenerator s :=
  ⟨fun h _ hV => h hV hV, fun h _ hWU _ => h _ hWU⟩

open MonoidalCategory in
/-- The two tensor powers (`L ⊗ L ^ n` and `L ^ n ⊗ L` recursions) are isomorphic. -/
noncomputable def tensorPowIsoTensorPowFLT {X : Scheme.{u}} (L : X.Modules) :
    ∀ n : ℕ, L.tensorPow n ≅ L.tensorPowFLT n
  | 0 => eqToIso ((Scheme.Modules.tensorPow_zero L).trans (Scheme.Modules.tensorPow_zeroFLT L).symm)
  | n + 1 => eqToIso (Scheme.Modules.tensorPow_succ L n) ≪≫ (β_ L (L.tensorPow n)) ≪≫
      whiskerRightIso (tensorPowIsoTensorPowFLT L n) L ≪≫
      eqToIso (Scheme.Modules.tensorPow_succFLT L n).symm

end Y3Buzzard.AbProj.Bridge
