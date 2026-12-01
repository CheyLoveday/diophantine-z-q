module

public import ZInQKernel.Contrib.OneProof.KatoEtaleDerivedNeighborhoodCohomologyPresheaf
public import Mathlib.CategoryTheory.Abelian.Injective.Resolution

/-! Sheaf cohomology at a terminal object, and the cohomology presheaf of a small étale
site at an object `T` as the sheaf cohomology of the restriction to the small étale site
of `T`. -/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite CochainComplex HomComplex Abelian
  AlgebraicGeometry

namespace ZInQ.Manuscript.RC.KatoSupport

universe v u

section Terminal

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
  [HasSheafify J AddCommGrpCat.{v}] [HasExt.{v} (Sheaf J AddCommGrpCat.{v})]

/-- At a terminal object `T`, the constant sheaf `ℤ` corepresents sections over `T`. -/
def constantSheafCorepresentation {T : C} (hT : IsTerminal T) :
    SectionsCorepresentation ((constantSheaf J AddCommGrpCat.{v}).obj ↧(ULift ℤ)) T where
  equiv Y := ((constantSheafAdj J AddCommGrpCat.{v} hT).homAddEquiv _ Y).trans
    (AddCommGrpCat.uliftZMultiplesAddEquiv _)
  equiv_comp φ ψ := by
    simp only [AddEquiv.trans_apply, Adjunction.homAddEquiv_apply,
      Adjunction.homEquiv_naturality_right]
    rfl

variable (F : Sheaf J AddCommGrpCat.{v}) (L : CochainComplex (Sheaf J AddCommGrpCat.{v}) ℤ)
  [L.IsKInjective] (ι : (singleFunctor (Sheaf J AddCommGrpCat.{v}) 0).obj F ⟶ L) [QuasiIso ι]

/-- At a terminal object `T`, `Sheaf.H F n` is the degree `n` homology of `Γ(T, L^•)`. -/
def sheafSectionsHomologyIsoH {T : C} (hT : IsTerminal T) (n : ℕ) :
    (sheafSectionsComplex L T).homology n ≅ ↧(Sheaf.H F n) :=
  (sectionsLeftHomologyData F L ι (constantSheafCorepresentation hT) n _ _ (by simp)
    (by simp)).homologyIso

/-- At a terminal object `T`, `(F.cohomologyPresheaf n).obj (op T) ≅ Sheaf.H F n`,
computed with the resolution `F[0] ⟶ L`. -/
def cohomologyPresheafObjIsoHOfResolution {T : C} (hT : IsTerminal T) (n : ℕ) :
    (F.cohomologyPresheaf n).obj (op T) ≅ ↧(Sheaf.H F n) :=
  (sheafSectionsHomologyIso F L ι T n).symm ≪≫ sheafSectionsHomologyIsoH F L ι hT n

/-- At a terminal object `T`, `(F.cohomologyPresheaf n).obj (op T) ≅ Sheaf.H F n`
(the first item of the TODO list of Mathlib's `SheafCohomology/Basic.lean`). -/
def cohomologyPresheafObjIsoHOfIsTerminal [EnoughInjectives (Sheaf J AddCommGrpCat.{v})]
    {T : C} (hT : IsTerminal T) (n : ℕ) :
    (F.cohomologyPresheaf n).obj (op T) ≅ ↧(Sheaf.H F n) :=
  cohomologyPresheafObjIsoHOfResolution F (injectiveResolution F).cochainComplex
    (injectiveResolution F).ι' hT n

end Terminal

section Etale

variable {X : Scheme.{u}}

/-- The object `(P, 𝟙 P)` of the small étale site of `P`. -/
abbrev etaleTerminal (P : Scheme.{u}) : P.Etale := Scheme.Etale.mk (𝟙 P)

/-- `(P, 𝟙 P)` is a terminal object of the small étale site of `P`. -/
def etaleTerminalIsTerminal (P : Scheme.{u}) : IsTerminal (etaleTerminal P) :=
  IsTerminal.ofUniqueHom
    (fun Y => MorphismProperty.Over.homMk Y.hom (Category.comp_id Y.hom) trivial)
    (fun Y f => by
      apply MorphismProperty.Over.Hom.ext
      exact (Category.comp_id f.left).symm.trans (MorphismProperty.Over.w f))

/-- For `T : X.Etale`, the image of `(T, 𝟙)` under postcomposition with `T ⟶ X` is `T`. -/
def etalePostcomposeTerminalIso (T : X.Etale) :
    (etalePostcompose T.hom).obj (etaleTerminal T.left) ≅ T :=
  MorphismProperty.Over.isoMk (Iso.refl _) rfl

/-- The restriction of a complex of abelian étale sheaves along an étale map. -/
abbrev etaleRestrictedComplex {P U : Scheme.{u}} (g : P ⟶ U) [Etale g]
    (L : CochainComplex (Sheaf U.smallEtaleTopology AddCommGrpCat.{u}) ℤ) :
    CochainComplex (Sheaf P.smallEtaleTopology AddCommGrpCat.{u}) ℤ :=
  ((etaleOrdinaryRestriction g AddCommGrpCat.{u}).mapHomologicalComplex _).obj L

instance etaleRestrictedComplex_isStrictlyGE {P U : Scheme.{u}} (g : P ⟶ U) [Etale g]
    (L : CochainComplex (Sheaf U.smallEtaleTopology AddCommGrpCat.{u}) ℤ) (d : ℤ)
    [L.IsStrictlyGE d] : (etaleRestrictedComplex g L).IsStrictlyGE d := by
  rw [CochainComplex.isStrictlyGE_iff]
  intro i hi
  exact (etaleOrdinaryRestriction g AddCommGrpCat.{u}).map_isZero
    (L.isZero_of_isStrictlyGE d i hi)

instance etaleRestrictedComplex_injective {P U : Scheme.{u}} (g : P ⟶ U) [Etale g]
    (L : CochainComplex (Sheaf U.smallEtaleTopology AddCommGrpCat.{u}) ℤ)
    [∀ k : ℤ, Injective (L.X k)] (k : ℤ) : Injective ((etaleRestrictedComplex g L).X k) :=
  etaleOrdinaryRestriction_injective g _ inferInstance

/-- The restriction of a resolution `F[0] ⟶ L` along an étale map `g`. -/
def etaleRestrictedResolution {P U : Scheme.{u}} (g : P ⟶ U) [Etale g]
    {F : Sheaf U.smallEtaleTopology AddCommGrpCat.{u}}
    {L : CochainComplex (Sheaf U.smallEtaleTopology AddCommGrpCat.{u}) ℤ}
    (ι : (singleFunctor (Sheaf U.smallEtaleTopology AddCommGrpCat.{u}) 0).obj F ⟶ L) :
    (singleFunctor (Sheaf P.smallEtaleTopology AddCommGrpCat.{u}) 0).obj
        ((etaleOrdinaryRestriction g AddCommGrpCat.{u}).obj F) ⟶ etaleRestrictedComplex g L :=
  (HomologicalComplex.singleMapHomologicalComplex (etaleOrdinaryRestriction g AddCommGrpCat.{u})
      (ComplexShape.up ℤ) 0).inv.app F ≫
    ((etaleOrdinaryRestriction g AddCommGrpCat.{u}).mapHomologicalComplex _).map ι

instance etaleRestrictedResolution_quasiIso {P U : Scheme.{u}} (g : P ⟶ U) [Etale g]
    {F : Sheaf U.smallEtaleTopology AddCommGrpCat.{u}}
    {L : CochainComplex (Sheaf U.smallEtaleTopology AddCommGrpCat.{u}) ℤ}
    (ι : (singleFunctor (Sheaf U.smallEtaleTopology AddCommGrpCat.{u}) 0).obj F ⟶ L)
    [QuasiIso ι] : QuasiIso (etaleRestrictedResolution g ι) := by
  dsimp only [etaleRestrictedResolution]
  infer_instance

/-- Restriction of a complex of sections along an isomorphism of objects. -/
def sheafSectionsComplexIsoOfIso {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
    (L : CochainComplex (Sheaf J AddCommGrpCat.{v}) ℤ) {A B : C} (e : A ≅ B) :
    sheafSectionsComplex L B ≅ sheafSectionsComplex L A :=
  (NatIso.mapHomologicalComplex (Functor.isoWhiskerLeft (sheafToPresheaf J AddCommGrpCat.{v})
    ((evaluation Cᵒᵖ AddCommGrpCat.{v}).mapIso e.op)) _).app L

/-- **M3.** For an object `T` of the small étale site of `X` and an abelian sheaf `F` on
`X_et`, `(F.cohomologyPresheaf n).obj (op T)` is the sheaf cohomology `Sheaf.H` of the
restriction of `F` to the small étale site of `T` (along the étale map `T ⟶ X`). -/
def etaleCohomologyPresheafObjIsoH (F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u})
    (T : X.Etale) (n : ℕ) :
    (F.cohomologyPresheaf n).obj (op T) ≅
      ↧(Sheaf.H ((etaleOrdinaryRestriction T.hom AddCommGrpCat.{u}).obj F) n) :=
  haveI : (etaleRestrictedComplex T.hom (injectiveResolution F).cochainComplex).IsKInjective :=
    CochainComplex.isKInjective_of_injective _ 0
  (sheafSectionsHomologyIso F (injectiveResolution F).cochainComplex
      (injectiveResolution F).ι' T n).symm ≪≫
    (HomologicalComplex.homologyFunctor _ _ (n : ℤ)).mapIso
      (sheafSectionsComplexIsoOfIso (injectiveResolution F).cochainComplex
        (etalePostcomposeTerminalIso T)) ≪≫
    sheafSectionsHomologyIsoH ((etaleOrdinaryRestriction T.hom AddCommGrpCat.{u}).obj F)
      (etaleRestrictedComplex T.hom (injectiveResolution F).cochainComplex)
      (etaleRestrictedResolution T.hom (injectiveResolution F).ι')
      (etaleTerminalIsTerminal T.left) n

end Etale

end ZInQ.Manuscript.RC.KatoSupport
