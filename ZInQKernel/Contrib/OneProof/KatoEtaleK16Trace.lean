import ZInQKernel.Contrib.OneProof.KatoEtaleK16Naturality
import ZInQKernel.Contrib.OneProof.KatoEtaleExtensionByZero

/-! # The trace of an étale map and the K16 ladder

For an étale morphism `π : U' ⟶ U`, extension by zero `π_!` is left adjoint to the ordinary
restriction `π^{-1}` (`etaleExtensionByZeroAdjunction`), and the ordinary restriction is
isomorphic to the inverse image `π^*` (both are left adjoint to `π_*`). The counit
`π_! π^* F ⟶ F` is the trace map of the méthode de la trace; for finite étale `π` one has
`π_! = π_*` and it is the trace `π_* π^* F ⟶ F` (sum over the sheets).

Main results.

* `etaleK16RestrictionIso π : π^{-1} ≅ π^*` and `etaleK16Trace π : π^* ⋙ π_! ⟶ 𝟭`.
* `etaleK16Trace_nsmul`: `π_! π^* F` is killed by every `n` killing `F`.
* `katoK16TraceLadder`: for `U = Spec 𝓞_K[1/(2M)]`, the trace gives a morphism of K16 sequences
  `katoK16Ladder (π_! π^* F) ⟶ katoK16Ladder F` with components `H²(Y, j_* tr)`, `H²(U, tr)`,
  `H²(⊕_v tU_v^* tr)`; both rows are exact when `F` is killed by some `n > 0`
  (`katoK16TraceLadder_exact`).

Identifying the left column with `H²(U', π^* F)`, `H²(Y', j'_* π^* F)` and the local column with
`⨁_{w | v} H²(Spec K'^h_w, ·)` (Shapiro) is not done here.
-/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
open IsLocalRing NumberField

noncomputable section

namespace ZInQ.Manuscript.RC.KatoSupport

universe u

attribute [local instance] etaleInverseImageDerivedCategory etaleInverseImageDerivedAb

section Trace

variable {U' U : Scheme.{u}} (π : U' ⟶ U) [Etale π]

/-- Ordinary restriction along an étale map is additive (local instance). -/
local instance etaleK16OrdinaryRestriction_additive :
    (etaleOrdinaryRestriction π AddCommGrpCat.{u}).Additive where
  map_add := by
    intro F G a b
    ext V x
    rfl

/-- Extension by zero along an étale map is additive (it is a left adjoint). -/
local instance etaleK16ExtensionByZero_additive : (etaleExtensionByZero π).Additive :=
  (etaleExtensionByZeroAdjunction π).left_adjoint_additive

/-- Ordinary restriction and inverse image along an étale map agree: both are left adjoint to
the direct image. -/
def etaleK16RestrictionIso :
    etaleOrdinaryRestriction π AddCommGrpCat.{u} ≅ etaleInverseImage π :=
  (etaleOrdinaryRestrictionAdjunction π AddCommGrpCat.{u}).leftAdjointUniq
    (etaleInverseImageAdjunction π)

/-- The trace `π_! π^* F ⟶ F`: the counit of `π_! ⊣ π^{-1}` transported along `π^{-1} ≅ π^*`. -/
def etaleK16Trace : etaleInverseImage π ⋙ etaleExtensionByZero π ⟶ 𝟭 (EtaleAb U) :=
  Functor.whiskerRight (etaleK16RestrictionIso π).inv (etaleExtensionByZero π) ≫
    (etaleExtensionByZeroAdjunction π).counit

/-- The trace is natural in the coefficient sheaf. -/
theorem etaleK16Trace_naturality {F G : EtaleAb U} (a : F ⟶ G) :
    (etaleExtensionByZero π).map ((etaleInverseImage π).map a) ≫ (etaleK16Trace π).app G =
      (etaleK16Trace π).app F ≫ a :=
  (etaleK16Trace π).naturality a

/-- `π_! π^* F` is killed by every integer killing `F`. -/
theorem etaleK16Trace_nsmul (F : EtaleAb U) (n : ℕ) (hF : n • 𝟙 F = 0) :
    n • 𝟙 ((etaleExtensionByZero π).obj ((etaleInverseImage π).obj F)) = 0 := by
  have h := congrArg (etaleInverseImage π ⋙ etaleExtensionByZero π).map hF
  rw [Functor.map_nsmul, CategoryTheory.Functor.map_id, Functor.map_zero] at h
  exact h

end Trace

section OddPlaces

variable (K : Type u) [Field K] [NumberField K] {M : ℕ} [NeZero M]
  {U' : Scheme.{u}}
  (π : U' ⟶ Spec (CommRingCat.of (Localization.Away ((2 : 𝓞 K) * (M : 𝓞 K))))) [Etale π]
  (F : EtaleAb (Spec (CommRingCat.of (Localization.Away ((2 : 𝓞 K) * (M : 𝓞 K))))))

/-- **Trace on the K16 sequences.** The morphism of K16 sequences at the odd places induced by
the trace `π_! π^* F ⟶ F` of an étale map `π : U' ⟶ U`. -/
def katoK16TraceLadder :
    (katoK16Ladder K (M := M)).obj ((etaleExtensionByZero π).obj ((etaleInverseImage π).obj F)) ⟶
      (katoK16Ladder K).obj F :=
  (katoK16Ladder K).map ((etaleK16Trace π).app F)

/-- Its middle component is `H²(U, tr)`. -/
theorem katoK16TraceLadder_app_one :
    (katoK16TraceLadder K π F).app 1 = (katoK16H2U K (M := M)).map ((etaleK16Trace π).app F) :=
  rfl

/-- Both rows of the trace ladder are exact when `F` is killed by some `n > 0`. -/
theorem katoK16TraceLadder_exact (n : ℕ) (hn : 0 < n) (hF : n • 𝟙 F = 0) :
    ((katoK16Ladder K (M := M)).obj
        ((etaleExtensionByZero π).obj ((etaleInverseImage π).obj F))).Exact ∧
      ((katoK16Ladder K (M := M)).obj F).Exact :=
  ⟨katoK16Ladder_obj_exact K _ n hn (etaleK16Trace_nsmul π F n hF),
    katoK16Ladder_obj_exact K F n hn hF⟩

end OddPlaces

end ZInQ.Manuscript.RC.KatoSupport
