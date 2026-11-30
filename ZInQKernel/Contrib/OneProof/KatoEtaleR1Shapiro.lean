import ZInQKernel.Contrib.OneProof.KatoEtaleK16Trace

/-! # Shapiro isomorphism for a direct image that preserves epimorphisms

If `π_*` preserves epimorphisms (for instance `π` finite étale), it is exact, its right derived
functor is computed by `π_*` itself, and the Leray isomorphism gives
`RΓ(U', G) ≅ RΓ(U, π_* G)` (`etaleR1Shapiro`).

For a commutative square of schemes `j' ≫ πY = π ≫ j` with `j`, `j'` open immersions and
`π_*`, `πY_*` exact, the Shapiro isomorphisms intertwine the first maps of the K16 sequences
(`etaleR1Shapiro_globalArrow`):
`RΓ(Y', j'_* G) → RΓ(U', G) ≅ RΓ(U, π_* G)` equals
`RΓ(Y', j'_* G) ≅ RΓ(Y, πY_* j'_* G) = RΓ(Y, j_* π_* G) → RΓ(U, π_* G)`. -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

noncomputable section

namespace ZInQ.Manuscript.RC.KatoSupport

universe u

attribute [local instance] etaleInverseImageDerivedCategory etaleInverseImageDerivedAb

section Exact

variable {U' U : Scheme.{u}} (π : U' ⟶ U)

/-- A direct image preserving epimorphisms is right exact. -/
theorem etaleR1DirectImage_preservesFiniteColimits
    (hπ : (etaleDirectImage π AddCommGrpCat.{u}).PreservesEpimorphisms) :
    PreservesFiniteColimits (etaleDirectImage π AddCommGrpCat.{u}) := by
  rw [Functor.preservesFiniteColimits_iff_forall_exact_map_and_epi]
  intro S hS
  have hl := (Functor.preservesFiniteLimits_iff_forall_exact_map_and_mono
    (etaleDirectImage π AddCommGrpCat.{u})).mp inferInstance S hS
  have := hS.epi_g
  exact ⟨hl.1, (etaleDirectImage π AddCommGrpCat.{u}).map_epi S.g⟩

/-- For an exact direct image the derived unit is an isomorphism. -/
theorem etaleR1DirectImage_unit_isIso
    (hπ : (etaleDirectImage π AddCommGrpCat.{u}).PreservesEpimorphisms)
    (K : CochainComplex.Plus (EtaleAb U')) :
    IsIso ((etaleDirectImage π AddCommGrpCat.{u}).rightDerivedFunctorPlusUnit.app K) := by
  have := etaleR1DirectImage_preservesFiniteColimits π hπ
  exact rightDerivedFunctorPlusUnit_isIso_of_exact _ K

/-- **Shapiro isomorphism.** `RΓ(U', G) ≅ RΓ(U, Rπ_* G) ≅ RΓ(U, π_* G)` for an exact `π_*`. -/
def etaleR1Shapiro (hπ : (etaleDirectImage π AddCommGrpCat.{u}).PreservesEpimorphisms)
    (G : EtaleAb U') :
    (etaleGamma U').rightDerivedFunctorPlus.obj
        (DerivedCategory.Plus.Q.obj (etaleSheafInDegreeZero U' G)) ≅
      (etaleGamma U).rightDerivedFunctorPlus.obj (DerivedCategory.Plus.Q.obj
        (etaleSheafInDegreeZero U ((etaleDirectImage π AddCommGrpCat.{u}).obj G))) :=
  have := etaleR1DirectImage_unit_isIso π hπ (etaleSheafInDegreeZero U' G)
  (etaleLeray π).symm.app _ ≪≫ (etaleGamma U).rightDerivedFunctorPlus.mapIso
    ((asIso ((etaleDirectImage π AddCommGrpCat.{u}).rightDerivedFunctorPlusUnit.app
      (etaleSheafInDegreeZero U' G))).symm ≪≫
      DerivedCategory.Plus.Q.mapIso (etaleDirectImageDegreeZeroIso π G))

end Exact

end ZInQ.Manuscript.RC.KatoSupport
