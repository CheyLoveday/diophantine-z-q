import ZInQKernel.Contrib.OneProof.K16InertiaH1ComparisonInertia
import ZInQKernel.Contrib.OneProof.HochschildSerreSubgroupCohProfinite

/-!
# Frobenius compatibility of the inertia `H¹` comparison

Let `D` be a profinite group, `I` a normal subgroup and `M` a discrete `D`-module. The
quotient `D ⧸ I` acts on `subgroupCoh I 1 M = H¹(R(−)^I(M[0])) ∈ DiscMod (D ⧸ I)`. On
continuous cochains, `Φ ∈ D` acts by `(Φ • f)(σ) = Φ • f(Φ⁻¹ σ Φ)` (`conjCocycle`,
`conjH1`). We construct an additive isomorphism

  `frobComparison I M : contH1 I M ≃+ forget (subgroupCoh I 1 M)`

which intertwines the two actions (`frobComparison_conjH1`), and check that for a module
on which `I` acts trivially the cochain action is the lane-L4b map `frobCocycle` with
`ψ = (σ ↦ Φ⁻¹ σ Φ)` and `FrM = Φ • −` (`conjCocycle_eq_frobCocycle`).

Construction (dimension shifting on the derived-functor side, NSW I.2–I.3, Serre I.2.2):
for `0 → M → J → C → 0` with `J` injective, the long exact cohomology sequence of the
distinguished triangle `M[0] → J[0] → C[0] → M[0][1]` under the triangulated functor
`R(−)^I` gives, in `DiscMod (D ⧸ I)`,
`H⁰(I, J) → H⁰(I, C) → H¹(I, M) → H¹(I, J) = 0`; with `H⁰(I, −) ≅ (−)^I` (naturally,
`subgroupCohZeroIso_hom_naturality`) this presents `H¹(I, M)` as the quotient of
`P = {j ∈ J | image of j in C is I-invariant}` by `J^I + M`, exactly as for continuous
cochains (`K16InertiaH1Comparison`). The vanishing `H¹(I, J) = 0` uses that restriction to
`I` preserves injectives (profinite case) and the vanishing of continuous `H¹` of
injectives. Since the connecting map is a morphism of `D ⧸ I`-modules, the resulting
isomorphism is Frobenius-equivariant.
-/

universe u

noncomputable section

namespace ZInQ.Contrib.K16LocalCone

open CategoryTheory Limits Pretriangulated DerivedCategory ZInQ.Contrib.EtaleFieldGalois
  ZInQ.Contrib.HochschildSerre

section ZeroNaturality

variable {𝒜 ℬ : Type*} [Category* 𝒜] [Category* ℬ] [Abelian 𝒜] [Abelian ℬ]
  [HasDerivedCategory 𝒜] [HasDerivedCategory ℬ] [EnoughInjectives 𝒜]
  (G : 𝒜 ⥤ ℬ) [G.Additive] [PreservesFiniteLimits G]

/-- Naturality of `H⁰(RG(M[0])) ≅ G(M)`. -/
lemma homologyZeroRightDerivedSingleIso_hom_naturality {M N : 𝒜} (f : M ⟶ N) :
    (homologyFunctor ℬ 0).map (Plus.ι.map (G.rightDerivedFunctorPlus.map
        ((Plus.singleFunctor 𝒜 0).map f))) ≫ (homologyZeroRightDerivedSingleIso G N).hom =
      (homologyZeroRightDerivedSingleIso G M).hom ≫ G.map f := by
  have step1 := congrArg (fun φ => (homologyFunctor ℬ 0).map (Plus.ι.map
    (G.rightDerivedFunctorPlus.map φ))) (singleIsoPlusQ_hom_naturality f)
  simp only [Functor.map_comp] at step1
  have hu := congrArg (fun φ => (homologyFunctor ℬ 0).map (Plus.ι.map φ))
    (G.rightDerivedFunctorPlusUnit.naturality (singlePlusMap f))
  simp only [Functor.comp_map, Functor.map_comp] at hu
  have := ZInQ.Manuscript.RC.KatoSupport.rightDerivedFunctorPlusUnit_homology_zero_isIso G
    (singlePlus M)
  have := ZInQ.Manuscript.RC.KatoSupport.rightDerivedFunctorPlusUnit_homology_zero_isIso G
    (singlePlus N)
  have step2 : (homologyFunctor ℬ 0).map (Plus.ι.map (G.rightDerivedFunctorPlus.map
        (Plus.Q.map (singlePlusMap f)))) ≫
        inv ((homologyFunctor ℬ 0).map (Plus.ι.map (G.rightDerivedFunctorPlusUnit.app
          (singlePlus N)))) =
      inv ((homologyFunctor ℬ 0).map (Plus.ι.map (G.rightDerivedFunctorPlusUnit.app
          (singlePlus M)))) ≫
        (homologyFunctor ℬ 0).map (Plus.ι.map (Plus.Q.map
          (G.mapCochainComplexPlus.map (singlePlusMap f)))) := by
    rw [IsIso.eq_inv_comp, ← Category.assoc, IsIso.comp_inv_eq]
    exact hu.symm
  have hz : (homologyFunctor ℬ 0).map (Plus.ι.map (Plus.Q.map
        (G.mapCochainComplexPlus.map (singlePlusMap f)))) ≫
        (homologyZeroMapSingleIso G N).hom = (homologyZeroMapSingleIso G M).hom ≫ G.map f := by
    rw [homologyZeroMapSingleIso_hom, homologyZeroMapSingleIso_hom,
      reassoc_of% (plusQHomologyIso_hom_naturality 0
        (G.mapCochainComplexPlus.map (singlePlusMap f)))]
    simp only [Category.assoc]
    congr 1
    have hn :=
      (HomologicalComplex.singleMapHomologicalComplex G (ComplexShape.up ℤ) 0).hom.naturality f
    have hn' := congrArg (fun φ => HomologicalComplex.homologyMap φ 0) hn
    simp only [Functor.comp_map, HomologicalComplex.homologyMap_comp] at hn'
    erw [reassoc_of% hn']
    rw [HomologicalComplex.singleObjHomologySelfIso_hom_naturality]
    exact (Category.assoc _ _ _).symm
  simp only [homologyZeroRightDerivedSingleIso, Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom,
    asIso_inv, Category.assoc]
  rw [reassoc_of% step1, reassoc_of% step2, hz]

end ZeroNaturality

section Triangle

variable {D : Type u} [Group D] [TopologicalSpace D] [IsTopologicalGroup D]
  {S : ShortComplex (DiscMod D)} (hS : S.ShortExact)

/-- The triangle `M[0] → J[0] → C[0] → M[0][1]` in `D⁺(DiscMod D)` of a short exact
sequence. -/
def plusSingleTriangle : Triangle (Plus (DiscMod D)) :=
  Triangle.mk ((Plus.singleFunctor _ 0).map S.f) ((Plus.singleFunctor _ 0).map S.g)
    (Plus.ι.preimage (X := (Plus.singleFunctor _ 0).obj S.X₃)
      (Y := ((Plus.singleFunctor _ 0).obj S.X₁)⟦(1 : ℤ)⟧)
      (hS.singleδ ≫ ((Plus.ι (C := DiscMod D)).commShiftIso (1 : ℤ)).inv.app
        ((Plus.singleFunctor _ 0).obj S.X₁)))

lemma plusSingleTriangle_distinguished : plusSingleTriangle hS ∈ distTriang _ := by
  show Plus.ι.mapTriangle.obj (plusSingleTriangle hS) ∈ distTriang _
  refine isomorphic_distinguished _ hS.singleTriangle_distinguished _ ?_
  refine Triangle.isoMk _ _ (Iso.refl _) (Iso.refl _) (Iso.refl _) ?_ ?_ ?_
  · dsimp
    erw [Category.comp_id]
  · dsimp
    erw [Category.comp_id]
  · show (Plus.ι.map (Plus.ι.preimage (X := (Plus.singleFunctor _ 0).obj S.X₃)
        (Y := ((Plus.singleFunctor _ 0).obj S.X₁)⟦(1 : ℤ)⟧)
        (hS.singleδ ≫ ((Plus.ι (C := DiscMod D)).commShiftIso (1 : ℤ)).inv.app
          ((Plus.singleFunctor _ 0).obj S.X₁))) ≫
        ((Plus.ι (C := DiscMod D)).commShiftIso (1 : ℤ)).hom.app
          ((Plus.singleFunctor _ 0).obj S.X₁)) ≫
        (shiftFunctor (DerivedCategory (DiscMod D)) (1 : ℤ)).map
          (𝟙 ((singleFunctor (DiscMod D) 0).obj S.X₁)) =
        𝟙 ((singleFunctor (DiscMod D) 0).obj S.X₃) ≫ hS.singleδ
    rw [Functor.map_preimage]
    erw [CategoryTheory.Functor.map_id, Category.comp_id, Category.id_comp, Category.assoc,
      Iso.inv_hom_id_app, Category.comp_id]

end Triangle


section DerivedSequence

variable {D : Type u} [Group D] [TopologicalSpace D] [IsTopologicalGroup D]
  (I : Subgroup D) [I.Normal] {S : ShortComplex (DiscMod D)} (hS : S.ShortExact)

/-- `R(−)^I` applied to `M[0] → J[0] → C[0] → M[0][1]`, in `D(DiscMod (D ⧸ I))`. -/
def subgroupCohTriangle : Triangle (DerivedCategory (DiscMod (D ⧸ I))) :=
  Plus.ι.mapTriangle.obj ((derivedInvariantsSub I).mapTriangle.obj (plusSingleTriangle hS))

lemma subgroupCohTriangle_distinguished : subgroupCohTriangle I hS ∈ distTriang _ :=
  Plus.ι.map_distinguished _
    ((derivedInvariantsSub I).map_distinguished _ (plusSingleTriangle_distinguished hS))

/-- The connecting map `H⁰(I, C) ⟶ H¹(I, M)`, a morphism of discrete `D ⧸ I`-modules. -/
def subgroupCohδ : subgroupCoh I 0 S.X₃ ⟶ subgroupCoh I 1 S.X₁ :=
  HomologySequence.δ (subgroupCohTriangle I hS) 0 1

variable {I} in
/-- Functoriality of `H^q(I, −)`. -/
abbrev subgroupCohMap (q : ℤ) {M N : DiscMod D} (f : M ⟶ N) :
    subgroupCoh I q M ⟶ subgroupCoh I q N :=
  (homologyFunctor _ q).map (Plus.ι.map ((derivedInvariantsSub I).map
    ((Plus.singleFunctor _ 0).map f)))

lemma subgroupCohδ_exists_of (z : (subgroupCoh I 1 S.X₁).obj.V)
    (hz : (subgroupCohMap (I := I) 1 S.f).hom.hom.hom z = 0) :
    ∃ y, (subgroupCohδ I hS).hom.hom.hom y = z :=
  (ShortComplex.ab_exact_iff _).1 ((HomologySequence.exact₁ (subgroupCohTriangle I hS)
    (subgroupCohTriangle_distinguished I hS) 0 1).map (forgetDisc (D ⧸ I))) z hz

lemma subgroupCohδ_eq_zero_imp (y : (subgroupCoh I 0 S.X₃).obj.V)
    (hy : (subgroupCohδ I hS).hom.hom.hom y = 0) :
    ∃ x, (subgroupCohMap (I := I) 0 S.g).hom.hom.hom x = y :=
  (ShortComplex.ab_exact_iff _).1 ((HomologySequence.exact₃ (subgroupCohTriangle I hS)
    (subgroupCohTriangle_distinguished I hS) 0 1).map (forgetDisc (D ⧸ I))) y hy

lemma subgroupCohδ_map (x : (subgroupCoh I 0 S.X₂).obj.V) :
    (subgroupCohδ I hS).hom.hom.hom ((subgroupCohMap (I := I) 0 S.g).hom.hom.hom x) = 0 := by
  have h := congrArg (fun φ => (forgetDisc (D ⧸ I)).map φ x)
    (HomologySequence.comp_δ (subgroupCohTriangle I hS) (subgroupCohTriangle_distinguished I hS)
      0 1)
  exact h

variable {I} in
/-- Naturality of `H⁰(I, M) ≅ M^I`. -/
lemma subgroupCohZeroIso_hom_naturality {M N : DiscMod D} (f : M ⟶ N) :
    subgroupCohMap (I := I) 0 f ≫ (subgroupCohZeroIso I N).hom =
      (subgroupCohZeroIso I M).hom ≫ (invariantsFunctor I).map f :=
  homologyZeroRightDerivedSingleIso_hom_naturality (invariantsFunctor I) f

end DerivedSequence

section Vanishing

variable {D : Type u} [Group D] [TopologicalSpace D] [IsTopologicalGroup D] [CompactSpace D]
  [TotallyDisconnectedSpace D] [T2Space D] (I : Subgroup D) [I.Normal]

/-- `H¹(I, J) = 0` for an injective discrete `D`-module `J` (`D` profinite). -/
lemma subsingleton_subgroupCoh_one_of_injective (J : DiscMod D) [Injective J] :
    Subsingleton (subgroupCoh I 1 J).obj.V := by
  let _ := HasDerivedCategory.standard AddCommGrpCat.{u}
  have hJ : Injective ((resFunctor I).obj J) := resFunctor_injective_profinite I J inferInstance
  have : Subsingleton (contH1 I J.obj.V) := by
    refine subsingleton_of_forall_eq 0 (fun x => ?_)
    induction x using QuotientAddGroup.induction_on with
    | H f =>
      exact (QuotientAddGroup.eq_zero_iff _).2
        (mem_contCoboundaries1_of_injective ((resFunctor I).obj J) f)
  exact (contH1EquivSubgroupCoh I J).symm.injective.subsingleton

end Vanishing


section Comparison

variable {D : Type u} [Group D] [TopologicalSpace D] [IsTopologicalGroup D] [CompactSpace D]
  [TotallyDisconnectedSpace D] [T2Space D] (I : Subgroup D) [I.Normal]
  {S : ShortComplex (DiscMod D)} (hS : S.ShortExact) [Injective S.X₂]

include hS in
omit [CompactSpace D] [TotallyDisconnectedSpace D] [T2Space D] [Injective S.X₂] [I.Normal] in
/-- The restricted sequence `0 → M|_I → J|_I → C|_I → 0` is short exact. -/
lemma res_shortExact : (S.map (resFunctor I)).ShortExact := hS.map_of_exact (resFunctor I)

instance res_injective_X₂ : Injective (S.map (resFunctor I)).X₂ :=
  resFunctor_injective_profinite I S.X₂ inferInstance

/-- `j ∈ P ↦` the `I`-invariant image of `j` in `C`. -/
def invHom : liftSubgroup (S.map (resFunctor I)) →+ ((invariantsFunctor I).obj S.X₃).obj.V :=
  AddMonoidHom.mk' (fun j => ⟨S.g.hom.hom.hom j.1, fun σ hσ => (mem_liftSubgroup _).1 j.2 ⟨σ, hσ⟩⟩)
    (fun j k => Subtype.ext (map_add S.g.hom.hom.hom j.1 k.1))

omit [CompactSpace D] [TotallyDisconnectedSpace D] [T2Space D] [Injective S.X₂] in
lemma invHom_val (j : liftSubgroup (S.map (resFunctor I))) :
    (show invariants S.X₃.obj I from invHom I j).1 = S.g.hom.hom.hom j.1 := rfl

omit [CompactSpace D] [TotallyDisconnectedSpace D] [T2Space D] [Injective S.X₂] [I.Normal] in
variable {I} in
/-- An element of `P` as an element of `J`. -/
abbrev liftVal (j : liftSubgroup (S.map (resFunctor I))) : S.X₂.obj.V := j.1

/-- The derived-side map `P → H¹(I, M)`, `j ↦ δ(image of j in C^I)`. -/
def gammaMap : liftSubgroup (S.map (resFunctor I)) →+ (subgroupCoh I 1 S.X₁).obj.V :=
  (subgroupCohδ I hS).hom.hom.hom.comp ((subgroupCohZeroIso I S.X₃).inv.hom.hom.hom.comp
    (invHom I))

omit [CompactSpace D] [TotallyDisconnectedSpace D] [T2Space D] [Injective S.X₂] in
lemma gammaMap_apply (j : liftSubgroup (S.map (resFunctor I))) :
    gammaMap I hS j =
      (subgroupCohδ I hS).hom.hom.hom ((subgroupCohZeroIso I S.X₃).inv.hom.hom.hom (invHom I j)) :=
  rfl

lemma gammaMap_surjective : Function.Surjective (gammaMap I hS) := by
  intro z
  have := subsingleton_subgroupCoh_one_of_injective I S.X₂
  obtain ⟨y, hy⟩ := subgroupCohδ_exists_of I hS z (Subsingleton.elim _ _)
  let y' : invariants S.X₃.obj I := (subgroupCohZeroIso I S.X₃).hom.hom.hom.hom y
  obtain ⟨j, hj⟩ := sg_surjective S hS (y' : S.X₃.obj.V)
  have hjP : j ∈ liftSubgroup (S.map (resFunctor I)) := (mem_liftSubgroup _).2 (fun g => by
    show (S.X₃.obj.ρ (g : D)).asHom.hom (S.g.hom.hom.hom j) = S.g.hom.hom.hom j
    rw [hj]
    exact y'.2 g g.2)
  refine ⟨⟨j, hjP⟩, ?_⟩
  have h1 : invHom I ⟨j, hjP⟩ = y' := by
    apply Subtype.ext
    exact hj
  have h2 : (subgroupCohZeroIso I S.X₃).inv.hom.hom.hom y' = y :=
    congrArg (fun φ : subgroupCoh I 0 S.X₃ ⟶ subgroupCoh I 0 S.X₃ => φ.hom.hom.hom y)
      (subgroupCohZeroIso I S.X₃).hom_inv_id
  rw [gammaMap_apply, h1, h2, hy]

omit [CompactSpace D] [TotallyDisconnectedSpace D] [T2Space D] [Injective S.X₂] in
lemma gammaMap_eq_zero_iff (j : liftSubgroup (S.map (resFunctor I))) :
    gammaMap I hS j = 0 ↔
      ∃ m : (S.map (resFunctor I)).X₁.obj.V, ∀ g : I,
        g • ((j : (S.map (resFunctor I)).X₂.obj.V) - (S.map (resFunctor I)).f.hom.hom.hom m) =
          (j : (S.map (resFunctor I)).X₂.obj.V) - (S.map (resFunctor I)).f.hom.hom.hom m := by
  have nat := fun w => congrArg (fun φ : subgroupCoh I 0 S.X₂ ⟶ (invariantsFunctor I).obj S.X₃ =>
    φ.hom.hom.hom w) (subgroupCohZeroIso_hom_naturality (I := I) S.g)
  constructor
  · intro h
    rw [gammaMap_apply] at h
    obtain ⟨w, hw⟩ := subgroupCohδ_eq_zero_imp I hS _ h
    let w' : invariants S.X₂.obj I := (subgroupCohZeroIso I S.X₂).hom.hom.hom.hom w
    have X : (subgroupCohZeroIso I S.X₃).hom.hom.hom.hom
        ((subgroupCohMap (I := I) 0 S.g).hom.hom.hom w) = invHom I j :=
      (congrArg (subgroupCohZeroIso I S.X₃).hom.hom.hom.hom hw).trans
        (congrArg (fun φ : (invariantsFunctor I).obj S.X₃ ⟶ (invariantsFunctor I).obj S.X₃ =>
          φ.hom.hom.hom (invHom I j)) (subgroupCohZeroIso I S.X₃).inv_hom_id)
    have hw' : ((invariantsFunctor I).map S.g).hom.hom.hom w' = invHom I j :=
      (nat w).symm.trans X
    have hval : S.g.hom.hom.hom (w' : S.X₂.obj.V) = S.g.hom.hom.hom j.1 :=
      congrArg Subtype.val hw'
    obtain ⟨m, hm⟩ := (sg_eq_zero_iff S hS (liftVal j - w')).1
      (by rw [map_sub, hval, sub_self])
    refine ⟨m, fun g => ?_⟩
    show (S.X₂.obj.ρ (g : D)).asHom.hom (liftVal j - S.f.hom.hom.hom m) =
      liftVal j - S.f.hom.hom.hom m
    rw [hm, sub_sub_cancel]
    exact w'.2 g g.2
  · rintro ⟨m, hm⟩
    let w' : invariants S.X₂.obj I := ⟨liftVal j - S.f.hom.hom.hom m, fun σ hσ => hm ⟨σ, hσ⟩⟩
    let w := (subgroupCohZeroIso I S.X₂).inv.hom.hom.hom w'
    have hw'' : (subgroupCohZeroIso I S.X₂).hom.hom.hom.hom w = w' :=
      congrArg (fun φ : (invariantsFunctor I).obj S.X₂ ⟶ (invariantsFunctor I).obj S.X₂ =>
        φ.hom.hom.hom w') (subgroupCohZeroIso I S.X₂).inv_hom_id
    have hinv : ((invariantsFunctor I).map S.g).hom.hom.hom w' = invHom I j := by
      apply Subtype.ext
      show S.g.hom.hom.hom (liftVal j - S.f.hom.hom.hom m) = S.g.hom.hom.hom j.1
      rw [map_sub, (sg_eq_zero_iff S hS _).2 ⟨m, rfl⟩, sub_zero]
    have X : (subgroupCohZeroIso I S.X₃).hom.hom.hom.hom
        ((subgroupCohMap (I := I) 0 S.g).hom.hom.hom w) = invHom I j :=
      (nat w).trans ((congrArg ((invariantsFunctor I).map S.g).hom.hom.hom hw'').trans hinv)
    have e2 : (subgroupCohZeroIso I S.X₃).inv.hom.hom.hom (invHom I j) =
        (subgroupCohMap (I := I) 0 S.g).hom.hom.hom w :=
      (congrArg (subgroupCohZeroIso I S.X₃).inv.hom.hom.hom X).symm.trans
        (congrArg (fun φ : subgroupCoh I 0 S.X₃ ⟶ subgroupCoh I 0 S.X₃ =>
          φ.hom.hom.hom ((subgroupCohMap (I := I) 0 S.g).hom.hom.hom w))
          (subgroupCohZeroIso I S.X₃).hom_inv_id)
    exact (gammaMap_apply I hS j).trans
      ((congrArg (subgroupCohδ I hS).hom.hom.hom e2).trans (subgroupCohδ_map I hS w))

omit [CompactSpace D] [TotallyDisconnectedSpace D] [T2Space D] [Injective S.X₂] in
lemma ker_alphaMap_eq_ker_gammaMap :
    (alphaMap (S.map (resFunctor I)) (res_shortExact I hS)).ker = (gammaMap I hS).ker := by
  ext j
  rw [AddMonoidHom.mem_ker, AddMonoidHom.mem_ker, alphaMap_eq_zero_iff, gammaMap_eq_zero_iff]

/-- The comparison `H¹_cont(I, M) ≃+ H¹(I, M)` for a short exact sequence
`0 → M → J → C → 0` of discrete `D`-modules with `J` injective. -/
def frobComparisonOfShortExact : contH1 I S.X₁.obj.V ≃+ (subgroupCoh I 1 S.X₁).obj.V :=
  (contH1ResEquiv I S.X₁).trans
    ((QuotientAddGroup.quotientKerEquivOfSurjective _
        (alphaMap_surjective (S.map (resFunctor I)) (res_shortExact I hS))).symm.trans
      ((QuotientAddGroup.quotientAddEquivOfEq (ker_alphaMap_eq_ker_gammaMap I hS)).trans
        (QuotientAddGroup.quotientKerEquivOfSurjective _ (gammaMap_surjective I hS))))

lemma frobComparisonOfShortExact_alphaMap (j : liftSubgroup (S.map (resFunctor I))) :
    frobComparisonOfShortExact I hS (alphaMap (S.map (resFunctor I)) (res_shortExact I hS) j) =
      gammaMap I hS j := by
  have h : (QuotientAddGroup.quotientKerEquivOfSurjective _
      (alphaMap_surjective (S.map (resFunctor I)) (res_shortExact I hS))).symm
      (alphaMap (S.map (resFunctor I)) (res_shortExact I hS) j) =
        (QuotientAddGroup.mk j : liftSubgroup (S.map (resFunctor I)) ⧸
          (alphaMap (S.map (resFunctor I)) (res_shortExact I hS)).ker) := by
    rw [AddEquiv.symm_apply_eq]
    rfl
  have e : ∀ x : contH1 I (S.map (resFunctor I)).X₁.obj.V, frobComparisonOfShortExact I hS x =
      QuotientAddGroup.quotientKerEquivOfSurjective _ (gammaMap_surjective I hS)
        (QuotientAddGroup.quotientAddEquivOfEq (ker_alphaMap_eq_ker_gammaMap I hS)
          ((QuotientAddGroup.quotientKerEquivOfSurjective _
            (alphaMap_surjective (S.map (resFunctor I)) (res_shortExact I hS))).symm x)) :=
    fun _ => rfl
  rw [e, h]
  rfl

end Comparison


section Conjugation

variable {D : Type u} [Group D] [TopologicalSpace D] [IsTopologicalGroup D] (I : Subgroup D)
  [I.Normal]

/-- Conjugation `σ ↦ Φ⁻¹ σ Φ` of the normal subgroup `I`. -/
def conjInv (Φ : D) : I →* I where
  toFun σ := ⟨Φ⁻¹ * σ * Φ, by simpa using (inferInstance : I.Normal).conj_mem σ σ.2 Φ⁻¹⟩
  map_one' := Subtype.ext (by simp)
  map_mul' a b := Subtype.ext (by simp only [Subgroup.coe_mul]; group)

omit [TopologicalSpace D] [IsTopologicalGroup D] in
lemma conjInv_coe (Φ : D) (σ : I) : ((conjInv I Φ σ : I) : D) = Φ⁻¹ * σ * Φ := rfl

lemma continuous_conjInv (Φ : D) : Continuous (conjInv I Φ) :=
  continuous_induced_rng.2 ((continuous_const.mul continuous_subtype_val).mul continuous_const)

variable (M : Action AddCommGrpCat.{u} D)

omit [TopologicalSpace D] [IsTopologicalGroup D] [I.Normal] in
lemma subgroup_smul_def (σ : I) (m : M.V) : σ • m = (M.ρ (σ : D)).asHom.hom m := rfl

/-- The action of `Φ ∈ D` on continuous inertia cocycles:
`(Φ • f)(σ) = Φ • f(Φ⁻¹ σ Φ)`. -/
def conjCocycle (Φ : D) : contCocycles1 I M.V →+ contCocycles1 I M.V where
  toFun f := ⟨fun σ => (M.ρ Φ).asHom.hom ((f : I → M.V) (conjInv I Φ σ)),
    (f.2.1.comp_continuous (continuous_conjInv I Φ)).comp _, fun g h => by
      show (M.ρ Φ).asHom.hom ((f : I → M.V) (conjInv I Φ (g * h))) =
        (M.ρ Φ).asHom.hom ((f : I → M.V) (conjInv I Φ g)) +
          (M.ρ (g : D)).asHom.hom ((M.ρ Φ).asHom.hom ((f : I → M.V) (conjInv I Φ h)))
      rw [map_mul, f.2.2, map_add, subgroup_smul_def, conjInv_coe, ← rho_mul_apply,
        ← rho_mul_apply]
      congr 3
      group⟩
  map_zero' := Subtype.ext (funext fun _ => map_zero (M.ρ Φ).asHom.hom)
  map_add' f f' := Subtype.ext (funext fun σ => map_add (M.ρ Φ).asHom.hom _ _)

lemma conjCocycle_apply (Φ : D) (f : contCocycles1 I M.V) (σ : I) :
    (conjCocycle I M Φ f : I → M.V) σ = (M.ρ Φ).asHom.hom ((f : I → M.V) (conjInv I Φ σ)) := rfl

lemma conjCocycle_mem_coboundaries (Φ : D) {f : contCocycles1 I M.V}
    (hf : f ∈ contCoboundaries1 I M.V) : conjCocycle I M Φ f ∈ contCoboundaries1 I M.V := by
  obtain ⟨m, hm⟩ := hf
  refine ⟨(M.ρ Φ).asHom.hom m, fun σ => ?_⟩
  rw [conjCocycle_apply, hm, map_sub, subgroup_smul_def, subgroup_smul_def, conjInv_coe,
    ← rho_mul_apply, ← rho_mul_apply]
  congr 2
  group

/-- The action of `Φ ∈ D` on continuous `H¹(I, M)`. -/
def conjH1 (Φ : D) : contH1 I M.V →+ contH1 I M.V :=
  QuotientAddGroup.map _ _ (conjCocycle I M Φ) (fun _ hf => conjCocycle_mem_coboundaries I M Φ hf)

lemma conjH1_mk (Φ : D) (f : contCocycles1 I M.V) :
    conjH1 I M Φ (QuotientAddGroup.mk f) = QuotientAddGroup.mk (conjCocycle I M Φ f) := rfl

/-- **Comparison with lane L4b's `frobCocycle`**: if `I` acts trivially on `M`, the action of
`Φ` on cocycles is `frobCocycle` with `ψ = (σ ↦ Φ⁻¹ σ Φ)` and `FrM = Φ • −`. -/
theorem conjCocycle_eq_frobCocycle (Φ : D) (htriv : ∀ (g : I) (m : M.V), g • m = m)
    (f : contCocycles1 I M.V) :
    conjCocycle I M Φ f =
      frobCocycle htriv (conjInv I Φ) (continuous_conjInv I Φ) (M.ρ Φ).asHom.hom f := rfl

theorem conjH1_mk_eq_frobCocycle (Φ : D) (htriv : ∀ (g : I) (m : M.V), g • m = m)
    (f : contCocycles1 I M.V) :
    conjH1 I M Φ (QuotientAddGroup.mk f) = QuotientAddGroup.mk
      (frobCocycle htriv (conjInv I Φ) (continuous_conjInv I Φ) (M.ρ Φ).asHom.hom f) := rfl

end Conjugation

section Equivariance

variable {D : Type u} [Group D] [TopologicalSpace D] [IsTopologicalGroup D] [CompactSpace D]
  [TotallyDisconnectedSpace D] [T2Space D] (I : Subgroup D) [I.Normal]
  {S : ShortComplex (DiscMod D)} (hS : S.ShortExact) [Injective S.X₂]

omit [CompactSpace D] [TotallyDisconnectedSpace D] [T2Space D] [Injective S.X₂] in
lemma rho_mem_liftSubgroup (Φ : D) (j : liftSubgroup (S.map (resFunctor I))) :
    (S.X₂.obj.ρ Φ).asHom.hom (liftVal j) ∈ liftSubgroup (S.map (resFunctor I)) := by
  refine (mem_liftSubgroup _).2 (fun g => ?_)
  show (S.X₃.obj.ρ (g : D)).asHom.hom (S.g.hom.hom.hom ((S.X₂.obj.ρ Φ).asHom.hom (liftVal j))) =
    S.g.hom.hom.hom ((S.X₂.obj.ρ Φ).asHom.hom (liftVal j))
  have hj := (mem_liftSubgroup _).1 j.2 (conjInv I Φ g)
  change (S.X₃.obj.ρ (Φ⁻¹ * g * Φ)).asHom.hom (S.g.hom.hom.hom (liftVal j)) =
    S.g.hom.hom.hom (liftVal j) at hj
  rw [hom_ρ_apply, ← rho_mul_apply]
  have he : (g : D) * Φ = Φ * (Φ⁻¹ * g * Φ) := by group
  rw [he, rho_mul_apply, hj]

/-- The action of `Φ ∈ D` on `P`. -/
def frobP (Φ : D) : liftSubgroup (S.map (resFunctor I)) →+ liftSubgroup (S.map (resFunctor I)) :=
  AddMonoidHom.mk' (fun j => ⟨(S.X₂.obj.ρ Φ).asHom.hom (liftVal j), rho_mem_liftSubgroup I Φ j⟩)
    (fun j k => Subtype.ext (map_add (S.X₂.obj.ρ Φ).asHom.hom (liftVal j) (liftVal k)))

omit [CompactSpace D] [TotallyDisconnectedSpace D] [T2Space D] [Injective S.X₂] in
/-- On the cochain side, `Φ` acts on `P` through `J`. -/
lemma alphaMap_frobP (Φ : D) (j : liftSubgroup (S.map (resFunctor I))) :
    alphaMap (S.map (resFunctor I)) (res_shortExact I hS) (frobP I Φ j) =
      conjH1 I S.X₁.obj Φ (alphaMap (S.map (resFunctor I)) (res_shortExact I hS) j) := by
  show QuotientAddGroup.mk _ = QuotientAddGroup.mk _
  congr 1
  apply Subtype.ext
  funext σ
  apply sf_injective (S.map (resFunctor I)) (res_shortExact I hS)
  show S.f.hom.hom.hom (cobFun (S.map (resFunctor I)) (res_shortExact I hS) (frobP I Φ j) σ) =
    S.f.hom.hom.hom ((S.X₁.obj.ρ Φ).asHom.hom
      (cobFun (S.map (resFunctor I)) (res_shortExact I hS) j (conjInv I Φ σ)))
  refine (sf_cobFun (S.map (resFunctor I)) (res_shortExact I hS) (frobP I Φ j) σ).trans ?_
  refine Eq.trans ?_ (hom_ρ_apply S.f.hom Φ _).symm
  refine Eq.trans ?_ (congrArg (S.X₂.obj.ρ Φ).asHom.hom (sf_cobFun (S.map (resFunctor I))
    (res_shortExact I hS) j (conjInv I Φ σ))).symm
  show (S.X₂.obj.ρ (σ : D)).asHom.hom ((S.X₂.obj.ρ Φ).asHom.hom (liftVal j)) -
      (S.X₂.obj.ρ Φ).asHom.hom (liftVal j) =
    (S.X₂.obj.ρ Φ).asHom.hom ((S.X₂.obj.ρ (Φ⁻¹ * σ * Φ)).asHom.hom (liftVal j) - liftVal j)
  rw [map_sub, ← rho_mul_apply, ← rho_mul_apply]
  congr 3
  group

omit [CompactSpace D] [TotallyDisconnectedSpace D] [T2Space D] [Injective S.X₂] in
/-- On the derived side, `Φ` acts on `P` as `Φ mod I` acts on `H¹(I, M)`: the connecting
map is a morphism of `D ⧸ I`-modules. -/
lemma gammaMap_frobP (Φ : D) (j : liftSubgroup (S.map (resFunctor I))) :
    gammaMap I hS (frobP I Φ j) =
      ((subgroupCoh I 1 S.X₁).obj.ρ (Φ : D ⧸ I)).asHom.hom (gammaMap I hS j) := by
  have hinv : invHom I (frobP I Φ j) =
      (((invariantsFunctor I).obj S.X₃).obj.ρ (Φ : D ⧸ I)).asHom.hom (invHom I j) := by
    apply Subtype.ext
    exact hom_ρ_apply S.g.hom Φ (liftVal j)
  rw [gammaMap_apply, gammaMap_apply, hinv, hom_ρ_apply, hom_ρ_apply]

/-- **Frobenius compatibility** (for a chosen injective presentation): the comparison
intertwines the cochain action `conjH1 Φ` with the action of `Φ mod I` on `H¹(I, M)`. -/
theorem frobComparisonOfShortExact_conjH1 (Φ : D) (x : contH1 I S.X₁.obj.V) :
    frobComparisonOfShortExact I hS (conjH1 I S.X₁.obj Φ x) =
      ((subgroupCoh I 1 S.X₁).obj.ρ (Φ : D ⧸ I)).asHom.hom (frobComparisonOfShortExact I hS x) := by
  obtain ⟨j, rfl⟩ := alphaMap_surjective (S.map (resFunctor I)) (res_shortExact I hS) x
  rw [← alphaMap_frobP I hS Φ j, frobComparisonOfShortExact_alphaMap,
    frobComparisonOfShortExact_alphaMap,
    gammaMap_frobP]

end Equivariance

section Main

variable {D : Type u} [Group D] [TopologicalSpace D] [IsTopologicalGroup D] [CompactSpace D]
  [TotallyDisconnectedSpace D] [T2Space D] (I : Subgroup D) [I.Normal]

/-- **Frobenius-equivariant inertia comparison**: for a normal subgroup `I` of a profinite
group `D` and a discrete `D`-module `M`, `H¹_cont(I, M) ≃+ forget (subgroupCoh I 1 M)`,
built from the chosen injective hull of `M` in `DiscMod D`. -/
def frobComparison (M : DiscMod D) : contH1 I M.obj.V ≃+ (subgroupCoh I 1 M).obj.V :=
  frobComparisonOfShortExact I (injHullShortComplex_shortExact M)

/-- **C3**: `frobComparison` intertwines `conjH1 Φ` (on cocycles `f ↦ (σ ↦ Φ • f(Φ⁻¹σΦ))`)
with the action of `Φ mod I` on the discrete `D ⧸ I`-module `subgroupCoh I 1 M`. -/
theorem frobComparison_conjH1 (M : DiscMod D) (Φ : D) (x : contH1 I M.obj.V) :
    frobComparison I M (conjH1 I M.obj Φ x) =
      ((subgroupCoh I 1 M).obj.ρ (Φ : D ⧸ I)).asHom.hom (frobComparison I M x) :=
  frobComparisonOfShortExact_conjH1 I (injHullShortComplex_shortExact M) Φ x

/-- **C3 with `frobCocycle`**: if `I` acts trivially on `M`, the action of `Φ mod I` on
`subgroupCoh I 1 M` corresponds to lane L4b's `frobCocycle` with `ψ = (σ ↦ Φ⁻¹ σ Φ)` and
`FrM = Φ • −`. -/
theorem frobComparison_frobCocycle (M : DiscMod D) (Φ : D)
    (htriv : ∀ (g : I) (m : M.obj.V), g • m = m) (f : contCocycles1 I M.obj.V) :
    frobComparison I M (QuotientAddGroup.mk
        (frobCocycle htriv (conjInv I Φ) (continuous_conjInv I Φ) (M.obj.ρ Φ).asHom.hom f)) =
      ((subgroupCoh I 1 M).obj.ρ (Φ : D ⧸ I)).asHom.hom
        (frobComparison I M (QuotientAddGroup.mk f)) := by
  rw [← conjH1_mk_eq_frobCocycle, frobComparison_conjH1]

end Main

end ZInQ.Contrib.K16LocalCone
