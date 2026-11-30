import ZInQKernel.Contrib.OneProof.HochschildSerreExt

/-!
# `Ext` through an injective resolution (Milne, *Arithmetic Duality Theorems*, I §0, p. 4)

Milne defines `Ext^r_G(M, N)` as the group of homotopy classes of degree-`r` morphisms from `M` to an
injective resolution `N^•` of `N`, and notes `Ext^r_G(M, N) = H^r(Hom_G(M, N^•))` and, at `M = ℤ`,
`Ext^r_G(ℤ, N) = H^r(G, N)` (continuous cochains). This file identifies Mathlib's derived-category
`Ext` with both forms, for every injective resolution `i : N[0] ⟶ L` (a bounded below complex of
injective objects with a quasi-isomorphism from `N[0]`; `exists_injective_resolution` gives one with
`L` in degrees `≥ 0`). All PROVED:

* `extAddEquivHomotopyHomOfInjRes`: `Ext^n(X, M) ≃+ Hom_{K(C)}(X[0], L[n])` (Milne's definition);
* `extAddEquivHomologyHomOfInjRes`: `Ext^n(X, M) ≃+ H^n(Hom(X, L^•))` (Milne's formula);
* `discModInjRes`, `discModInjResι`: an injective resolution of a discrete `G`-module `N` in Milne's
  sense (a complex of injective discrete `G`-modules in degrees `≥ 0`, with a quasi-isomorphism
  from `N[0]`), chosen by `exists_injective_resolution`;
* **`discModExtAddEquivHomologyHom`**: `Ext^n_{DiscMod G}(ℤ, N) ≃+ H^n(Hom_G(ℤ, L^•))` at that
  resolution;
* `discModExtAddEquivHomologyInvariants`: `Ext^n_{DiscMod G}(ℤ, N) ≃+ H^n((L^•)^G)` at every
  injective resolution (`Hom_G(ℤ, −) ≅ (−)^G`).

Milne's `Ext^r_G(M, N)` does not depend on the resolution (up to canonical isomorphism), so one
resolution suffices: with Milne, ADT I §0, p. 4 ("`Ext^r_G(ℤ, N) = H^r(G, N)`", `Ext` through
injective resolutions, `H^r` through continuous cochains, p. 2), Mathlib's `Ext^r_{DiscMod G}(ℤ, N)`
is the continuous-cochain `H^r(G, N)`.

The constructions reuse `HochschildSerreExt.derivedHomAddEquivHomotopyHom` and
`HochschildSerreExt.homComplexSingleIso`, and Mathlib's `Ext.homAddEquiv`,
`HomComplex.CohomologyClass.homAddEquiv` and `HomComplex.homologyAddEquiv`.
-/

noncomputable section

universe w v u

open CategoryTheory Category Limits Abelian Opposite CategoryTheory.HochschildSerreExt

namespace ZInQ.Contrib.HochschildSerre

section General

variable {C : Type u} [Category.{v} C] [Abelian C] [HasDerivedCategory C] [HasExt.{w} C]
  (X M : C) (n : ℕ) (L : CochainComplex.Plus (InjectiveObject C))
  (i : singlePlus M ⟶ (InjectiveObject.ι C).mapCochainComplexPlus.obj L)
  (hi : CochainComplex.Plus.quasiIso C i)

/-- **`Ext` as homotopy classes of degree-`n` maps into an injective resolution** (PROVED;
Milne, ADT I §0, p. 4, with `M^• = M`): `Ext^n(X, M) ≃+ Hom_{K(C)}(X[0], L[n])`. -/
def extAddEquivHomotopyHomOfInjRes :
    Ext.{w} X M n ≃+
      ((HomotopyCategory.quotient C _).obj ((CochainComplex.singleFunctor C 0).obj X) ⟶
        (HomotopyCategory.quotient C _).obj
          ((((InjectiveObject.ι C).mapHomologicalComplex (ComplexShape.up ℤ)).obj L.obj)⟦(n : ℤ)⟧)) :=
  Ext.homAddEquiv.trans (derivedHomAddEquivHomotopyHom X M n L i hi)

/-- **`Ext` as the cohomology of `Hom` into an injective resolution** (PROVED; Milne, ADT I §0,
p. 4: `Ext^r_G(M, N) = H^r(Hom_G(M, N^•))`): `Ext^n(X, M) ≃+ H^n(Hom(X, L^•))`. -/
def extAddEquivHomologyHomOfInjRes :
    Ext.{w} X M n ≃+
      ((((preadditiveCoyoneda.obj (op X)).mapHomologicalComplex (ComplexShape.up ℤ)).obj
        (((InjectiveObject.ι C).mapHomologicalComplex (ComplexShape.up ℤ)).obj L.obj)).homology
          (n : ℤ)) :=
  (extAddEquivHomotopyHomOfInjRes X M n L i hi).trans <|
  CochainComplex.HomComplex.CohomologyClass.homAddEquiv.symm.trans <|
  (CochainComplex.HomComplex.homologyAddEquiv _ _ _).symm.trans <|
  ((HomologicalComplex.homologyFunctor AddCommGrpCat.{v} (ComplexShape.up ℤ) (n : ℤ)).mapIso
    (homComplexSingleIso X _)).addCommGroupIsoToAddEquiv

end General

section DiscMod

variable (G : Type u) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] (N : DiscMod G) (n : ℕ)

/-- **`Ext^n_{DiscMod G}(ℤ, N)` is the cohomology of the invariants of an injective resolution**
(PROVED; Milne, ADT I §0, p. 4, whose `Ext^r_G(ℤ, N)` is `H^r(Hom_G(ℤ, N^•))` and equals the
continuous-cochain `H^r(G, N)`): for every injective resolution `i : N[0] ⟶ L`,
`Ext^n(ℤ, N) ≃+ H^n((L^•)^G)`. -/
def discModExtAddEquivHomologyInvariants [HasExt.{w} (DiscMod G)]
    (L : CochainComplex.Plus (InjectiveObject (DiscMod G)))
    (i : singlePlus N ⟶ (InjectiveObject.ι (DiscMod G)).mapCochainComplexPlus.obj L)
    (hi : CochainComplex.Plus.quasiIso (DiscMod G) i) :
    Ext.{w} (trivialZDisc G) N n ≃+
      ((((invariantsTop G).mapHomologicalComplex (ComplexShape.up ℤ)).obj
        (((InjectiveObject.ι (DiscMod G)).mapHomologicalComplex (ComplexShape.up ℤ)).obj L.obj)).homology
          (n : ℤ)) :=
  (extAddEquivHomologyHomOfInjRes (trivialZDisc G) N n L i hi).trans <|
  ((HomologicalComplex.homologyFunctor AddCommGrpCat.{u} (ComplexShape.up ℤ) (n : ℤ)).mapIso
    ((NatIso.mapHomologicalComplex (coyonedaTrivialIsoInvariantsTop G) (ComplexShape.up ℤ)).app
      _)).addCommGroupIsoToAddEquiv

/-- **An injective resolution of `N` in Milne's sense** (ADT I §0, p. 4): a complex of injective
discrete `G`-modules `L^0 → L^1 → ⋯` in degrees `≥ 0` (`discModInjRes_isStrictlyGE`), with a
quasi-isomorphism `N[0] ⟶ L` (`discModInjResι_quasiIso`), i.e. an exact `0 → N → L^0 → L^1 → ⋯`.
Chosen by `exists_injective_resolution` (`DiscMod G` has enough injectives). -/
def discModInjRes : CochainComplex.Plus (InjectiveObject (DiscMod G)) :=
  (exists_injective_resolution N).choose

theorem discModInjRes_isStrictlyGE : (discModInjRes G N).obj.IsStrictlyGE 0 :=
  (exists_injective_resolution N).choose_spec.choose

/-- The augmentation `N[0] ⟶ L` of `discModInjRes`. -/
def discModInjResι :
    singlePlus N ⟶ (InjectiveObject.ι (DiscMod G)).mapCochainComplexPlus.obj (discModInjRes G N) :=
  (exists_injective_resolution N).choose_spec.choose_spec.choose

theorem discModInjResι_quasiIso : CochainComplex.Plus.quasiIso (DiscMod G) (discModInjResι G N) :=
  (exists_injective_resolution N).choose_spec.choose_spec.choose_spec

/-- **`Ext^n_{DiscMod G}(ℤ, N) = H^n(Hom_G(ℤ, L^•))`, `L` an injective resolution of `N` in Milne's
sense** (PROVED; ADT I §0, p. 4). With ADT I §0, p. 4 ("`Ext^r_G(ℤ, N) = H^r(G, N)`", continuous
cochains, p. 2; independent of the resolution), this is the continuous-cochain `H^n(G, N)`. -/
def discModExtAddEquivHomologyHom [HasExt.{w} (DiscMod G)] :
    Ext.{w} (trivialZDisc G) N n ≃+
      ((((preadditiveCoyoneda.obj (op (trivialZDisc G))).mapHomologicalComplex (ComplexShape.up ℤ)).obj
        (((InjectiveObject.ι (DiscMod G)).mapHomologicalComplex (ComplexShape.up ℤ)).obj
          (discModInjRes G N).obj)).homology (n : ℤ)) :=
  extAddEquivHomologyHomOfInjRes (trivialZDisc G) N n (discModInjRes G N) (discModInjResι G N)
    (discModInjResι_quasiIso G N)

end DiscMod

end ZInQ.Contrib.HochschildSerre
