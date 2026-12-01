module

public import ZInQKernel.Contrib.OneProof.HochschildSerreInvariants
public import ZInQKernel.Contrib.OneProof.HochschildSerreTwoTerm
public import ZInQKernel.Contrib.OneProof.KatoEtaleDerivedGamma
public import ZInQKernel.Contrib.OneProof.KatoEtaleCofiberCohomology

/-! # Derived invariants and the composition isomorphism

For a topological group `G`, `RΓ(G, −)` is the bounded-below right derived functor
of `M ↦ M^G` on discrete `G`-modules, and (convention, see below)
`H^q(G, M) := H^q(RΓ(G, M[0]))`. For `D` and a normal subgroup `I`, the derived
`I`-invariants `R(−)^I : D⁺(DiscMod D) ⥤ D⁺(DiscMod (D ⧸ I))` give the
discrete `D ⧸ I`-modules `H^q(I, M) := H^q(R(−)^I(M[0]))`. Since `(−)^I`
preserves injectives and `(−)^D ≅ (−)^{D/I} ∘ (−)^I`, the integration lemma
`rightDerivedPlusCompIsoOfInjective` gives

  `RΓ(D, −) ≅ RΓ(D ⧸ I, −) ∘ R(−)^I`

(Grothendieck; Neukirch–Schmidt–Wingberg, *Cohomology of Number Fields*,
Thm. 2.4.1 and II.4; Serre, *Galois Cohomology*, I.2.6(b)).

*Convention.* `H^q(G, M)` here is the derived-functor cohomology of invariants on
discrete modules, as in NSW I.2, II.1 and Serre I.2.2, and agrees with the
convention of the field/Galois package (`Ext^q(ℤ, M)` in discrete modules) through
the comparison `Ext^q(ℤ, M) ≅ H^q(R Hom(ℤ, −)(M[0]))` and
`Hom(ℤ, M) ≅ M^G` (`homTrivialEquivInvariants`); that comparison is not part of
this file. `H^q(I, M)` is the derived functor of `(−)^I` with values in discrete
`D ⧸ I`-modules (NSW II.4, Serre I.2.6), whose underlying group is the cohomology
of `I` for profinite `D` and closed `I`; that identification is not used here.

We also record the generic facts used below: for a left exact `G`,
`H⁰(RG(M[0])) ≅ G(M)` and `H^q(RG(M[0])) = 0` for `q < 0`.
-/

@[expose] public noncomputable section

universe w u

open CategoryTheory Limits DerivedCategory ZInQ.Contrib.EtaleFieldGalois

namespace ZInQ.Contrib.HochschildSerre

section Generic

variable {𝒜 ℬ : Type*} [Category 𝒜] [Category ℬ] [Abelian 𝒜] [Abelian ℬ]
  [HasDerivedCategory 𝒜] [HasDerivedCategory ℬ]

/-- The single complex `M[0]` as a bounded-below complex. -/
def singlePlus (M : 𝒜) : CochainComplex.Plus 𝒜 :=
  ⟨(HomologicalComplex.single 𝒜 (ComplexShape.up ℤ) 0).obj M, ⟨0, inferInstance⟩⟩

instance (M : 𝒜) : (singlePlus M).obj.IsStrictlyGE 0 := by
  dsimp [singlePlus]
  infer_instance

/-- `M[0]` in `D⁺` is the localization of the single complex. -/
def singleIsoPlusQ (M : 𝒜) :
    (Plus.singleFunctor 𝒜 0).obj M ≅ Plus.Q.obj (singlePlus M) :=
  Plus.ι.preimageIso ((Plus.QCompιIso 𝒜).app (singlePlus M)).symm

/-- Isomorphisms in `D⁺` and homology are compared through `ι`. -/
lemma plus_homologyFunctor_obj (n : ℤ) (Y : Plus 𝒜) :
    (Plus.homologyFunctor 𝒜 n).obj Y = (homologyFunctor 𝒜 n).obj (Plus.ι.obj Y) := rfl

variable [EnoughInjectives 𝒜] (G : 𝒜 ⥤ ℬ) [G.Additive]

/-- A right derived functor has no cohomology in negative degrees on `M[0]`. -/
lemma isZero_homology_rightDerivedFunctorPlus_single_of_neg (M : 𝒜) (q : ℤ) (hq : q < 0) :
    IsZero ((homologyFunctor ℬ q).obj (Plus.ι.obj
      (G.rightDerivedFunctorPlus.obj ((Plus.singleFunctor 𝒜 0).obj M)))) :=
  IsZero.of_iso
    (ZInQ.Manuscript.RC.KatoSupport.rightDerivedFunctorPlus_homology_isZero_of_neg G
      (singlePlus M) q hq)
    ((homologyFunctor ℬ q).mapIso (Plus.ι.mapIso (G.rightDerivedFunctorPlus.mapIso
      (singleIsoPlusQ M))))

lemma rightDerivedFunctorPlus_single_isGE (M : 𝒜) :
    (G.rightDerivedFunctorPlus.obj ((Plus.singleFunctor 𝒜 0).obj M)).IsGE 0 := by
  rw [← Plus.isGE_ι_obj_iff, DerivedCategory.isGE_iff]
  exact fun i hi => isZero_homology_rightDerivedFunctorPlus_single_of_neg G M i hi

/-- `H⁰(G applied to M[0]) ≅ G(M)`. -/
def homologyZeroMapSingleIso (M : 𝒜) :
    (homologyFunctor ℬ 0).obj (Plus.ι.obj (Plus.Q.obj (G.mapCochainComplexPlus.obj (singlePlus M))))
      ≅ G.obj M :=
  (homologyFunctor ℬ 0).mapIso ((Plus.QCompιIso ℬ).app _) ≪≫
    (homologyFunctorFactors ℬ 0).app _ ≪≫
    (HomologicalComplex.homologyFunctor ℬ (ComplexShape.up ℤ) 0).mapIso
      ((HomologicalComplex.singleMapHomologicalComplex G (ComplexShape.up ℤ) 0).app M) ≪≫
    HomologicalComplex.singleObjHomologySelfIso _ _ _

variable [PreservesFiniteLimits G]

/-- **`H⁰(RG(M[0])) ≅ G(M)`** for a left exact `G`. -/
def homologyZeroRightDerivedSingleIso (M : 𝒜) :
    (homologyFunctor ℬ 0).obj (Plus.ι.obj
      (G.rightDerivedFunctorPlus.obj ((Plus.singleFunctor 𝒜 0).obj M))) ≅ G.obj M :=
  (homologyFunctor ℬ 0).mapIso (Plus.ι.mapIso (G.rightDerivedFunctorPlus.mapIso
      (singleIsoPlusQ M))) ≪≫
    (@asIso _ _ _ _ _ (ZInQ.Manuscript.RC.KatoSupport.rightDerivedFunctorPlusUnit_homology_zero_isIso
      G (singlePlus M))).symm ≪≫
    homologyZeroMapSingleIso G M

end Generic

section Iso

variable {𝒜 ℬ : Type*} [Category* 𝒜] [Category* ℬ] [Abelian 𝒜] [Abelian ℬ]
  [HasDerivedCategory 𝒜] [HasDerivedCategory ℬ] [EnoughInjectives 𝒜]

/-- Isomorphic additive functors have isomorphic bounded-below derived functors. -/
def rightDerivedFunctorPlusIsoOfIso {F₁ F₂ : 𝒜 ⥤ ℬ} [F₁.Additive] [F₂.Additive] (e : F₁ ≅ F₂) :
    F₁.rightDerivedFunctorPlus ≅ F₂.rightDerivedFunctorPlus where
  hom := NatTrans.rightDerivedFunctorPlus e.hom
  inv := NatTrans.rightDerivedFunctorPlus e.inv
  hom_inv_id := by
    rw [← NatTrans.rightDerivedFunctorPlus_comp, e.hom_inv_id, NatTrans.rightDerivedFunctorPlus_id]
  inv_hom_id := by
    rw [← NatTrans.rightDerivedFunctorPlus_comp, e.inv_hom_id, NatTrans.rightDerivedFunctorPlus_id]

end Iso

instance instHasDerivedCategoryDiscMod (G : Type u) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] : HasDerivedCategory.{u + 1} (DiscMod G) :=
  HasDerivedCategory.standard _

section Cohomology

variable [HasDerivedCategory.{w} AddCommGrpCat.{u}]

variable (G : Type u) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

/-- `RΓ(G, −)`: right derived functor of invariants on `D⁺(DiscMod G)`. -/
abbrev derivedInvariants : Plus (DiscMod G) ⥤ Plus AddCommGrpCat.{u} :=
  (invariantsTop G).rightDerivedFunctorPlus

/-- `H^q(G, M) := H^q(RΓ(G, M[0]))` (NSW I.2, II.1; Serre I.2.2). -/
abbrev groupCoh (q : ℤ) (M : DiscMod G) : AddCommGrpCat.{u} :=
  (homologyFunctor AddCommGrpCat.{u} q).obj
    (Plus.ι.obj ((derivedInvariants G).obj ((Plus.singleFunctor _ 0).obj M)))

/-- `H⁰(G, M) ≅ M^G`. -/
def groupCohZeroIso (M : DiscMod G) : groupCoh G 0 M ≅ (invariantsTop G).obj M :=
  homologyZeroRightDerivedSingleIso (invariantsTop G) M

lemma groupCoh_isZero_of_neg (M : DiscMod G) (q : ℤ) (hq : q < 0) : IsZero (groupCoh G q M) :=
  isZero_homology_rightDerivedFunctorPlus_single_of_neg (invariantsTop G) M q hq

variable {D : Type u} [Group D] [TopologicalSpace D] [IsTopologicalGroup D] (I : Subgroup D) [I.Normal]

/-- `R(−)^I : D⁺(DiscMod D) ⥤ D⁺(DiscMod (D ⧸ I))`. -/
abbrev derivedInvariantsSub : Plus (DiscMod D) ⥤ Plus (DiscMod (D ⧸ I)) :=
  (invariantsFunctor I).rightDerivedFunctorPlus

/-- `H^q(I, M) := H^q(R(−)^I(M[0]))`, a discrete `D ⧸ I`-module (NSW II.4). -/
abbrev subgroupCoh (q : ℤ) (M : DiscMod D) : DiscMod (D ⧸ I) :=
  (homologyFunctor (DiscMod (D ⧸ I)) q).obj
    (Plus.ι.obj ((derivedInvariantsSub I).obj ((Plus.singleFunctor _ 0).obj M)))

/-- `H⁰(I, M) ≅ M^I` as discrete `D ⧸ I`-modules. -/
def subgroupCohZeroIso (M : DiscMod D) : subgroupCoh I 0 M ≅ (invariantsFunctor I).obj M :=
  homologyZeroRightDerivedSingleIso (invariantsFunctor I) M

/-- **Composition of derived functors**:
`RΓ(D, −) ≅ RΓ(D ⧸ I, −) ∘ R(−)^I` on bounded-below derived categories
(NSW Thm. 2.4.1, Serre I.2.6(b)), from the integration lemma
`rightDerivedPlusCompIsoOfInjective`, since `(−)^I` preserves injectives. -/
def derivedInvariantsCompIso :
    derivedInvariants D ≅ derivedInvariantsSub I ⋙ derivedInvariants (D ⧸ I) :=
  rightDerivedFunctorPlusIsoOfIso (invariantsTopCompIso I) ≪≫
    ZInQ.Manuscript.RC.KatoSupport.rightDerivedPlusCompIsoOfInjective (invariantsFunctor I)
      (invariantsTop (D ⧸ I)) (invariantsFunctor_injective I)

/-- Degreewise: `H^q(D, M) ≅ H^q(RΓ(D ⧸ I, R(−)^I(M[0])))`. -/
def groupCohCompIso (q : ℤ) (M : DiscMod D) :
    groupCoh D q M ≅ (homologyFunctor AddCommGrpCat.{u} q).obj (Plus.ι.obj
      ((derivedInvariants (D ⧸ I)).obj ((derivedInvariantsSub I).obj
        ((Plus.singleFunctor _ 0).obj M)))) :=
  (homologyFunctor AddCommGrpCat.{u} q).mapIso (Plus.ι.mapIso
    ((derivedInvariantsCompIso I).app _))

end Cohomology

end ZInQ.Contrib.HochschildSerre
