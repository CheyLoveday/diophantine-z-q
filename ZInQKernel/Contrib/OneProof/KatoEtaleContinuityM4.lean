module

public import ZInQKernel.Contrib.OneProof.KatoEtaleAcyclic
public import ZInQKernel.Contrib.OneProof.KatoEtaleContinuityHigher

/-! Continuity of étale cohomology along cofiltered limits in all degrees (Stacks 03Q6, the
presented affine case used in 03Q9).

Setting: `p : Y ⟶ X`, `Y` affine and presented (`PY`) as the limit of a cofiltered diagram
`D : I ⥤ X.AffineEtale`; `F` an abelian étale sheaf on `X`. Cohomology conventions:
* source: `H^q(Dᵢ, F) := Ext^q_{X_et}(ℤ[Dᵢ], F)`, Mathlib's `Sheaf.cohomologyPresheaf F q` evaluated
  at the étale `X`-scheme `Spec Dᵢ` (diagram `etaleStageCohomology PY F q`);
* target: `H^q(Y, p^*F) := Sheaf.H ((etaleInverseImage p).obj F) q` on the small étale site of `Y`.
The comparison maps `etaleContinuityComparison PY F q` are isomorphisms
(`etaleContinuityComparisonIso`), natural in `F` and compatible with connecting maps
(`etaleContinuityComparison_naturality`, `etaleContinuityComparison_δ`). -/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite

namespace ZInQ.Manuscript.RC.KatoSupport

universe u

variable {X Y : Scheme.{u}} {p : Y ⟶ X} {I : Type u} [SmallCategory I] [IsCofiltered I]
  [HasExt.{u} (Sheaf X.smallEtaleTopology AddCommGrpCat.{u})]
  [HasExt.{u} (Sheaf Y.smallEtaleTopology AddCommGrpCat.{u})]

/-- **M4**: `colim_i H^q(Dᵢ, F) ⟶ H^q(Y, p^*F)` is an isomorphism for every `q`. -/
theorem etaleContinuityComparison_isIso (PY : EtaleProPresentation p I (Scheme.Etale.mk (𝟙 Y)))
    [IsAffine Y] (F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u}) (q : ℕ) :
    IsIso (etaleContinuityComparison PY F q) :=
  etaleContinuityComparison_isIso_of PY
    (fun J _ q hq => etaleInverseImage_injective_subsingleton_H PY J q hq) F q

/-- **M4** as an isomorphism `colim_i H^q(Dᵢ, F) ≅ H^q(Y, p^*F)`. -/
def etaleContinuityComparisonIso (PY : EtaleProPresentation p I (Scheme.Etale.mk (𝟙 Y)))
    [IsAffine Y] (F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u}) (q : ℕ) :
    colimit (etaleStageCohomology PY F q) ≅
      AddCommGrpCat.of (Sheaf.H ((etaleInverseImage p).obj F) q) :=
  haveI := etaleContinuityComparison_isIso PY F q
  asIso (etaleContinuityComparison PY F q)

end ZInQ.Manuscript.RC.KatoSupport
