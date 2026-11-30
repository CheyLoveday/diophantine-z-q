module

public import ZInQKernel.Contrib.OneProof.DiscreteModuleTensorHom
public import ZInQKernel.Contrib.OneProof.HochschildSerreRestrictionDerived
public import ZInQKernel.Contrib.OneProof.ProcyclicFrobeniusSequence

/-! # Hochschild–Serre subgroup cohomology with coefficients twisted by a `D ⧸ I`-module

Let `D` be a topological group, `I` a normal subgroup, `Q = D ⧸ I`, and `P` a discrete
`Q`-module whose underlying group is a finite free `ℤ`-module. Inflate `P` to `D` (so `I` acts
trivially on it). For every discrete `D`-module `N`:

* `ihomInvariantsIso`: `Hom(X, N)^I ≅ Hom(X, N^I)` for a `Q`-module `X` (inflated to `D`);
* `subgroupCohIhomIso q : Hom(X, −) ⋙ H^q(I, −) ≅ H^q(I, −) ⋙ Hom(X, −)` for `X` finite free,
  by the composition of derived functors (`Hom(X, −)` is exact and preserves injectives);
* **`subgroupCohTensIso q : (− ⊗ P) ⋙ H^q(I, −) ≅ H^q(I, −) ⋙ (− ⊗ P)`**, i.e.
  `H^q(I, N ⊗ P) ≅ H^q(I, N) ⊗ P` as discrete `Q`-modules, naturally in `N`
  (`subgroupCohTensIso_naturality`);
* the action of `q ∈ Q` on `H^q(I, N) ⊗ P` is `ρ(q) ⊗ ρ(q)` (`tensObj_ρ_tmul`), so under the
  isomorphism the Frobenius of `H^1(I, N ⊗ P)` is `F_W ⊗ s` with `s = ρ_P(F)`
  (`subgroupCohTensIso_frob`); and `ker`/`coker` of `F - 1` correspond
  (`frobKerTensIso`, `frobCokerTensIso`).

This is the coefficient-twist step at a place where `P` is unramified (Serre, *Galois
Cohomology*, I.2.6; Neukirch–Schmidt–Wingberg, *Cohomology of Number Fields*, I.6, II.4).
-/

@[expose] public noncomputable section

universe w u

open CategoryTheory Limits TensorProduct DerivedCategory ZInQ.Contrib.EtaleFieldGalois
  ZInQ.Contrib.HochschildSerre ZInQ.Contrib.DiscreteTensor ZInQ.Contrib.ProcyclicCohomology

namespace ZInQ.Contrib.TwistedCoefficients

variable {D : Type u} [Group D] [TopologicalSpace D] [IsTopologicalGroup D] (I : Subgroup D)
  [I.Normal]

section Instances

variable (X : DiscMod (D ⧸ I))

instance inflation_finite [hX : Module.Finite ℤ X.obj.V] :
    Module.Finite ℤ ((inflationFunctor I).obj X).obj.V := hX

instance inflation_free [hX : Module.Free ℤ X.obj.V] :
    Module.Free ℤ ((inflationFunctor I).obj X).obj.V := hX

end Instances

section Invariants

variable (X : DiscMod (D ⧸ I)) [Module.Finite ℤ X.obj.V]

/-- Inflation commutes with `− ⊗ X`: `(A ⊗ X)` inflated is `A` inflated `⊗ X` inflated. -/
def tensInflationIso :
    tensFunctor X ⋙ inflationFunctor I ≅ inflationFunctor I ⋙ tensFunctor ((inflationFunctor I).obj X) :=
  Iso.refl _

/-- The composite adjunction `(− ⊗ X) ⋙ infl ⊣ (−)^I ⋙ Hom(X, −)`. -/
def adjunctionQ : tensFunctor X ⋙ inflationFunctor I ⊣ invariantsFunctor I ⋙ ihomFunctor X :=
  (tensIhomAdjunction X).comp (inflationAdjunction I)

/-- The composite adjunction `infl ⋙ (− ⊗ X) ⊣ Hom(X, −) ⋙ (−)^I`. -/
def adjunctionD : inflationFunctor I ⋙ tensFunctor ((inflationFunctor I).obj X) ⊣
    ihomFunctor ((inflationFunctor I).obj X) ⋙ invariantsFunctor I :=
  (inflationAdjunction I).comp (tensIhomAdjunction ((inflationFunctor I).obj X))

/-- **`Hom(X, −) ⋙ (−)^I ≅ (−)^I ⋙ Hom(X, −)`**: both are right adjoint to
`infl ⋙ (− ⊗ X) = (− ⊗ X) ⋙ infl`. On underlying groups this is `Hom(X, M)^I = Hom(X, M^I)`. -/
def ihomInvariantsIso :
    ihomFunctor ((inflationFunctor I).obj X) ⋙ invariantsFunctor I ≅
      invariantsFunctor I ⋙ ihomFunctor X :=
  (adjunctionD I X).rightAdjointUniq ((adjunctionQ I X).ofNatIsoLeft (tensInflationIso I X))

end Invariants

section Derived

variable [HasDerivedCategory.{w} AddCommGrpCat.{u}]

/-- `M ↦ H^q(I, M)` as a functor `DiscMod D ⥤ DiscMod (D ⧸ I)`. -/
abbrev subgroupCohFunctor (q : ℤ) : DiscMod D ⥤ DiscMod (D ⧸ I) :=
  Plus.singleFunctor (DiscMod D) 0 ⋙ derivedInvariantsSub I ⋙ Plus.ι ⋙
    homologyFunctor (DiscMod (D ⧸ I)) q

variable (X : DiscMod (D ⧸ I)) [Module.Free ℤ X.obj.V] [Module.Finite ℤ X.obj.V]

/-- **`H^q(I, Hom(X, M)) ≅ Hom(X, H^q(I, M))`**, naturally in `M`, for `X` a discrete
`D ⧸ I`-module that is finite free over `ℤ`. -/
def subgroupCohIhomIso (q : ℤ) :
    ihomFunctor ((inflationFunctor I).obj X) ⋙ subgroupCohFunctor I q ≅
      subgroupCohFunctor I q ⋙ ihomFunctor X :=
  Functor.isoWhiskerRight
      (singleRightDerivedCompIso (ihomFunctor ((inflationFunctor I).obj X))
        (ihomFunctor_injective _) (invariantsFunctor I)).symm
      (Plus.ι ⋙ homologyFunctor (DiscMod (D ⧸ I)) q) ≪≫
    Functor.associator _ _ _ ≪≫
    Functor.isoWhiskerLeft (Plus.singleFunctor (DiscMod D) 0)
      (Functor.isoWhiskerRight (rightDerivedFunctorPlusIsoOfIso (ihomInvariantsIso I X))
        (Plus.ι ⋙ homologyFunctor (DiscMod (D ⧸ I)) q)) ≪≫
    Functor.isoWhiskerLeft (Plus.singleFunctor (DiscMod D) 0)
      (Functor.isoWhiskerRight
        (ZInQ.Manuscript.RC.KatoSupport.rightDerivedPlusCompIsoOfInjective (invariantsFunctor I)
          (ihomFunctor X) (invariantsFunctor_injective I))
        (Plus.ι ⋙ homologyFunctor (DiscMod (D ⧸ I)) q)) ≪≫
    Functor.isoWhiskerLeft (Plus.singleFunctor (DiscMod D) 0 ⋙ derivedInvariantsSub I)
      (rightDerivedFunctorPlusHomologyIsoOfExact (ihomFunctor X) q)

end Derived

section Tensor

variable (P : DiscMod (D ⧸ I)) [Module.Free ℤ P.obj.V] [Module.Finite ℤ P.obj.V]

omit [Module.Free ℤ P.obj.V] in
/-- The dual of the inflation is the inflation of the dual. -/
lemma dualObj_inflation :
    dualObj ((inflationFunctor I).obj P) = (inflationFunctor I).obj (dualObj P) := rfl

variable [HasDerivedCategory.{w} AddCommGrpCat.{u}]

/-- **`H^q(I, N ⊗ P) ≅ H^q(I, N) ⊗ P`** as discrete `D ⧸ I`-modules, naturally in `N`, for
`P` a discrete `D ⧸ I`-module (inflated to `D`) that is finite free over `ℤ`. -/
def subgroupCohTensIso (q : ℤ) :
    tensFunctor ((inflationFunctor I).obj P) ⋙ subgroupCohFunctor I q ≅
      subgroupCohFunctor I q ⋙ tensFunctor P :=
  Functor.isoWhiskerRight (tensIsoIhomDual ((inflationFunctor I).obj P)) _ ≪≫
    (Iso.refl _ : ihomFunctor (dualObj ((inflationFunctor I).obj P)) ⋙ subgroupCohFunctor I q ≅
      ihomFunctor ((inflationFunctor I).obj (dualObj P)) ⋙ subgroupCohFunctor I q) ≪≫
    subgroupCohIhomIso I (dualObj P) q ≪≫
    Functor.isoWhiskerLeft _ (tensIsoIhomDual P).symm

/-- Objectwise: `H^q(I, N ⊗ P) ≅ H^q(I, N) ⊗ P`. -/
def subgroupCohTensIsoApp (q : ℤ) (N : DiscMod D) :
    subgroupCoh I q (tensObj N ((inflationFunctor I).obj P)) ≅ tensObj (subgroupCoh I q N) P :=
  (subgroupCohTensIso I P q).app N

omit [HasDerivedCategory.{w} AddCommGrpCat.{u}] in
/-- **Naturality in `N`.** -/
lemma subgroupCohTensIso_naturality (q : ℤ) {N N' : DiscMod D} (f : N ⟶ N') :
    (subgroupCohFunctor I q).map (tensMap f ((inflationFunctor I).obj P)) ≫
        (subgroupCohTensIsoApp I P q N').hom =
      (subgroupCohTensIsoApp I P q N).hom ≫ tensMap ((subgroupCohFunctor I q).map f) P :=
  (subgroupCohTensIso I P q).hom.naturality f

omit [Module.Free ℤ P.obj.V] [Module.Finite ℤ P.obj.V] [HasDerivedCategory.{w} AddCommGrpCat.{u}]
  in
/-- The action on `W ⊗ P` is diagonal: `q (w ⊗ p) = q w ⊗ q p`. -/
lemma tensObj_ρ_tmul {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (W Y : DiscMod G) (g : G) (w : W.obj.V) (y : Y.obj.V) :
    ((tensObj W Y).obj.ρ g).asHom.hom (w ⊗ₜ y) =
      (W.obj.ρ g).asHom.hom w ⊗ₜ (Y.obj.ρ g).asHom.hom y := rfl

omit [HasDerivedCategory.{w} AddCommGrpCat.{u}] in
/-- **The Frobenius corresponds to `F_W ⊗ s`**: for every `g ∈ D ⧸ I` (e.g. a Frobenius `F`),
the isomorphism `H^q(I, N ⊗ P) ≅ H^q(I, N) ⊗ P` intertwines the action of `g` with
`ρ_W(g) ⊗ ρ_P(g)`. -/
lemma subgroupCohTensIso_frob (q : ℤ) (N : DiscMod D) (g : D ⧸ I)
    (x : (subgroupCoh I q (tensObj N ((inflationFunctor I).obj P))).obj.V) :
    (subgroupCohTensIsoApp I P q N).hom.hom.hom.hom
        (((subgroupCoh I q (tensObj N ((inflationFunctor I).obj P))).obj.ρ g).asHom.hom x) =
      TensorProduct.map (rhoL (subgroupCoh I q N).obj g) (rhoL P.obj g)
        ((subgroupCohTensIsoApp I P q N).hom.hom.hom.hom x) :=
  hom_ρ_apply (subgroupCohTensIsoApp I P q N).hom.hom g x

/-- `ker(F - 1)` on `H^q(I, N ⊗ P)` is `ker(F - 1)` on `H^q(I, N) ⊗ P`. -/
def frobKerTensIso (q : ℤ) (N : DiscMod D) (F : D ⧸ I) :
    kernel ((frobSub (D ⧸ I) F).app (subgroupCoh I q (tensObj N ((inflationFunctor I).obj P)))) ≅
      kernel ((frobSub (D ⧸ I) F).app (tensObj (subgroupCoh I q N) P)) :=
  kernel.mapIso _ _ ((forgetV (D ⧸ I)).mapIso (subgroupCohTensIsoApp I P q N))
    ((forgetV (D ⧸ I)).mapIso (subgroupCohTensIsoApp I P q N))
    ((frobSub (D ⧸ I) F).naturality (subgroupCohTensIsoApp I P q N).hom).symm

/-- `coker(F - 1)` on `H^q(I, N ⊗ P)` is `coker(F - 1)` on `H^q(I, N) ⊗ P`. -/
def frobCokerTensIso (q : ℤ) (N : DiscMod D) (F : D ⧸ I) :
    cokernel ((frobSub (D ⧸ I) F).app
        (subgroupCoh I q (tensObj N ((inflationFunctor I).obj P)))) ≅
      cokernel ((frobSub (D ⧸ I) F).app (tensObj (subgroupCoh I q N) P)) :=
  cokernel.mapIso _ _ ((forgetV (D ⧸ I)).mapIso (subgroupCohTensIsoApp I P q N))
    ((forgetV (D ⧸ I)).mapIso (subgroupCohTensIsoApp I P q N))
    ((frobSub (D ⧸ I) F).naturality (subgroupCohTensIsoApp I P q N).hom).symm

end Tensor

end ZInQ.Contrib.TwistedCoefficients
