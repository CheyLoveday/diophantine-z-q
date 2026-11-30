module

public import ZInQKernel.Contrib.OneProof.ProcyclicFrobeniusSequence
public import ZInQKernel.Contrib.OneProof.FiniteFieldGaloisCohomology

/-! # Two-term model of the cohomology of a procyclic group in degrees 0 and 1

Let `G` be a topological group with an element `F` such that
`HasDivisibleCyclicQuotients F` (the abstract procyclic hypothesis; for the absolute
Galois group of a finite field, `F` the arithmetic Frobenius, see
`frobenius_hasDivisibleCyclicQuotients`). With `H^q(G, N) := H^q(RΓ(G, N[0]))`
(`groupCoh`) we prove, for every discrete torsion `G`-module `N`:

* `groupCohZeroFrobIso : H⁰(G, N) ≅ ker(F - 1 : N → N)`;
* `groupCohOneFrobIso : H¹(G, N) ≅ coker(F - 1 : N → N)`, and
  `groupCohOneQuotIso : H¹(G, N) ≅ N ⧸ (F - 1)N`;

both natural in `N` with respect to all morphisms `f : N ⟶ N'` of discrete torsion
modules (`groupCohZeroFrobIso_naturality`, `groupCohOneFrobIso_naturality`): the effect
`groupCohMap q f` of `f` on `H^q` corresponds to the map induced by `f` on kernels and
cokernels of `F - 1`.

This is the classical computation for `Ẑ` (Serre, *Galois Cohomology*, II.3 and the
procyclic examples of I.2.6; Neukirch–Schmidt–Wingberg, *Cohomology of Number
Fields*, I.1.7 for cyclic groups, I.2 and II.6 for unramified cohomology; Milne,
*Arithmetic Duality Theorems*, I.1). The proof computes `RΓ(G, N[0])` with a
torsion injective resolution on which `F - 1` is surjective
(`ProcyclicTorsionResolution`) and uses the short exact sequence of complexes
`0 → I^G → I →(F-1) I → 0` (`ProcyclicFrobeniusSequence`).
-/

@[expose] public noncomputable section

universe w u

open CategoryTheory Limits DerivedCategory ZInQ.Contrib.EtaleFieldGalois
  ZInQ.Contrib.HochschildSerre

namespace ZInQ.Contrib.ProcyclicCohomology

section Derived

variable [HasDerivedCategory.{w} AddCommGrpCat.{u}]
  {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

variable (G) in
/-- The effect of a morphism of discrete modules on `H^q(G, -)`. -/
abbrev groupCohMap (q : ℤ) {N N' : DiscMod G} (f : N ⟶ N') :
    groupCoh G q N ⟶ groupCoh G q N' :=
  (homologyFunctor AddCommGrpCat.{u} q).map
    (Plus.ι.map ((derivedInvariants G).map ((Plus.singleFunctor _ 0).map f)))

/-- An injective resolution, as a bounded-below complex. -/
abbrev resPlus {N : DiscMod G} (R : InjectiveResolution N) : CochainComplex.Plus (DiscMod G) :=
  ⟨R.cochainComplex, ⟨0, inferInstance⟩⟩

/-- The same complex, as a bounded-below complex of injective objects. -/
def resPlusInj {N : DiscMod G} (R : InjectiveResolution N) :
    CochainComplex.Plus (InjectiveObject (DiscMod G)) :=
  ⟨HomologicalComplex.liftObjectProperty _ R.cochainComplex inferInstance, ⟨0, by
    rw [← CochainComplex.isStrictlyGE_mapHomologicalComplex_obj_iff _ (InjectiveObject.ι _)]
    exact (inferInstance : R.cochainComplex.IsStrictlyGE 0)⟩⟩

omit [HasDerivedCategory.{w} AddCommGrpCat.{u}] in
lemma resPlusInj_map {N : DiscMod G} (R : InjectiveResolution N) :
    (InjectiveObject.ι (DiscMod G)).mapCochainComplexPlus.obj (resPlusInj R) = resPlus R := rfl

instance isIso_unit_resPlus {N : DiscMod G} (R : InjectiveResolution N) :
    IsIso ((invariantsTop G).rightDerivedFunctorPlusUnit.app (resPlus R)) := by
  rw [← resPlusInj_map]
  infer_instance

/-- `N[0] ≅ R` in `D⁺(DiscMod G)` for an injective resolution `R` of `N`. -/
def singleIsoResPlus {N : DiscMod G} (R : InjectiveResolution N) :
    (Plus.singleFunctor (DiscMod G) 0).obj N ≅ Plus.Q.obj (resPlus R) :=
  Plus.ι.preimageIso ((Plus.singleFunctorιIso (DiscMod G) 0).app N ≪≫
    (DerivedCategory.singleFunctorIsoCompQ (DiscMod G) 0).app N ≪≫
    @asIso _ _ _ _ (DerivedCategory.Q.map R.ι')
      ((DerivedCategory.isIso_Q_map_iff_quasiIso (φ := R.ι')).2 inferInstance) ≪≫ ((Plus.QCompιIso (DiscMod G)).app (resPlus R)).symm)

/-- **`H^q(G, N) ≅ H^q(R^G)`** for an injective resolution `R` of `N`. -/
def groupCohResIso {N : DiscMod G} (R : InjectiveResolution N) (q : ℤ) :
    groupCoh G q N ≅ (((invariantsTop G).mapHomologicalComplex _).obj R.cochainComplex).homology q :=
  (homologyFunctor AddCommGrpCat.{u} q).mapIso (Plus.ι.mapIso
      ((derivedInvariants G).mapIso (singleIsoResPlus R) ≪≫
        (asIso ((invariantsTop G).rightDerivedFunctorPlusUnit.app (resPlus R))).symm) ≪≫
      (Plus.QCompιIso AddCommGrpCat.{u}).app ((invariantsTop G).mapCochainComplexPlus.obj (resPlus R))) ≪≫
    (DerivedCategory.homologyFunctorFactors AddCommGrpCat.{u} q).app _

lemma groupCohResIso_hom {N : DiscMod G} (R : InjectiveResolution N) (q : ℤ) :
    (groupCohResIso R q).hom = (homologyFunctor AddCommGrpCat.{u} q).map
      (Plus.ι.map ((derivedInvariants G).map (singleIsoResPlus R).hom ≫
        inv ((invariantsTop G).rightDerivedFunctorPlusUnit.app (resPlus R))) ≫
        (Plus.QCompιIso AddCommGrpCat.{u}).hom.app
          ((invariantsTop G).mapCochainComplexPlus.obj (resPlus R))) ≫
      (DerivedCategory.homologyFunctorFactors AddCommGrpCat.{u} q).hom.app
        (((invariantsTop G).mapHomologicalComplex _).obj R.cochainComplex) := rfl

section Naturality

variable {N N' : DiscMod G} {R : InjectiveResolution N} {R' : InjectiveResolution N'}
  {f : N ⟶ N'} (φ : InjectiveResolution.Hom R R' f)

/-- The morphism of bounded-below complexes induced by a morphism of resolutions. -/
abbrev resPlusMap : resPlus R ⟶ resPlus R' := ObjectProperty.homMk φ.hom'

omit [HasDerivedCategory.{w} AddCommGrpCat.{u}] in
lemma singleIsoResPlus_naturality :
    (Plus.singleFunctor (DiscMod G) 0).map f ≫ (singleIsoResPlus R').hom =
      (singleIsoResPlus R).hom ≫ Plus.Q.map (resPlusMap φ) := by
  apply Plus.ι.map_injective
  have h1 : Plus.ι.map ((Plus.singleFunctor (DiscMod G) 0).map f) ≫
      (Plus.singleFunctorιIso (DiscMod G) 0).hom.app N' =
      (Plus.singleFunctorιIso (DiscMod G) 0).hom.app N ≫
        (DerivedCategory.singleFunctor (DiscMod G) 0).map f :=
    (Plus.singleFunctorιIso (DiscMod G) 0).hom.naturality f
  have h2 : (DerivedCategory.singleFunctor (DiscMod G) 0).map f ≫
      (DerivedCategory.singleFunctorIsoCompQ (DiscMod G) 0).hom.app N' =
      (DerivedCategory.singleFunctorIsoCompQ (DiscMod G) 0).hom.app N ≫
        DerivedCategory.Q.map ((CochainComplex.singleFunctor (DiscMod G) 0).map f) :=
    (DerivedCategory.singleFunctorIsoCompQ (DiscMod G) 0).hom.naturality f
  have h3 : DerivedCategory.Q.map ((CochainComplex.singleFunctor (DiscMod G) 0).map f) ≫
      DerivedCategory.Q.map R'.ι' = DerivedCategory.Q.map R.ι' ≫ DerivedCategory.Q.map φ.hom' := by
    rw [← Functor.map_comp, ← Functor.map_comp, InjectiveResolution.Hom.ι'_comp_hom']
  have h4 : DerivedCategory.Q.map φ.hom' ≫ (Plus.QCompιIso (DiscMod G)).inv.app (resPlus R') =
      (Plus.QCompιIso (DiscMod G)).inv.app (resPlus R) ≫ Plus.ι.map (Plus.Q.map (resPlusMap φ)) :=
    (Plus.QCompιIso (DiscMod G)).inv.naturality (resPlusMap φ)
  simp only [singleIsoResPlus, Functor.map_comp, Functor.preimageIso_hom, Functor.map_preimage,
    Iso.trans_hom, Iso.app_hom, asIso_hom, Iso.symm_hom, Iso.app_inv, Category.assoc]
  rw [reassoc_of% h1, reassoc_of% h2, reassoc_of% h3, h4]

lemma unitInv_naturality :
    (derivedInvariants G).map (Plus.Q.map (resPlusMap φ)) ≫
        inv ((invariantsTop G).rightDerivedFunctorPlusUnit.app (resPlus R')) =
      inv ((invariantsTop G).rightDerivedFunctorPlusUnit.app (resPlus R)) ≫
        Plus.Q.map ((invariantsTop G).mapCochainComplexPlus.map (resPlusMap φ)) := by
  rw [IsIso.eq_inv_comp, ← Category.assoc, IsIso.comp_inv_eq]
  exact ((invariantsTop G).rightDerivedFunctorPlusUnit.naturality (resPlusMap φ)).symm

/-- **Naturality of `groupCohResIso`.** -/
lemma groupCohResIso_naturality (q : ℤ) :
    groupCohMap G q f ≫ (groupCohResIso R' q).hom =
      (groupCohResIso R q).hom ≫
        HomologicalComplex.homologyMap (((invariantsTop G).mapHomologicalComplex _).map φ.hom') q := by
  have hA := singleIsoResPlus_naturality φ
  have hB := unitInv_naturality φ
  have hC : Plus.ι.map (Plus.Q.map ((invariantsTop G).mapCochainComplexPlus.map (resPlusMap φ))) ≫
      (Plus.QCompιIso AddCommGrpCat.{u}).hom.app
        ((invariantsTop G).mapCochainComplexPlus.obj (resPlus R')) =
      (Plus.QCompιIso AddCommGrpCat.{u}).hom.app
        ((invariantsTop G).mapCochainComplexPlus.obj (resPlus R)) ≫
        DerivedCategory.Q.map (((invariantsTop G).mapHomologicalComplex _).map φ.hom') :=
    (Plus.QCompιIso AddCommGrpCat.{u}).hom.naturality _
  have hD : (homologyFunctor AddCommGrpCat.{u} q).map
        (DerivedCategory.Q.map (((invariantsTop G).mapHomologicalComplex _).map φ.hom')) ≫
      (DerivedCategory.homologyFunctorFactors AddCommGrpCat.{u} q).hom.app
        (((invariantsTop G).mapHomologicalComplex _).obj R'.cochainComplex) =
      (DerivedCategory.homologyFunctorFactors AddCommGrpCat.{u} q).hom.app
        (((invariantsTop G).mapHomologicalComplex _).obj R.cochainComplex) ≫
        HomologicalComplex.homologyMap (((invariantsTop G).mapHomologicalComplex _).map φ.hom') q :=
    (DerivedCategory.homologyFunctorFactors AddCommGrpCat.{u} q).hom.naturality _
  have hE : Plus.ι.map ((derivedInvariants G).map ((Plus.singleFunctor _ 0).map f)) ≫
      (Plus.ι.map ((derivedInvariants G).map (singleIsoResPlus R').hom ≫
        inv ((invariantsTop G).rightDerivedFunctorPlusUnit.app (resPlus R'))) ≫
        (Plus.QCompιIso AddCommGrpCat.{u}).hom.app
          ((invariantsTop G).mapCochainComplexPlus.obj (resPlus R'))) =
      (Plus.ι.map ((derivedInvariants G).map (singleIsoResPlus R).hom ≫
        inv ((invariantsTop G).rightDerivedFunctorPlusUnit.app (resPlus R))) ≫
        (Plus.QCompιIso AddCommGrpCat.{u}).hom.app
          ((invariantsTop G).mapCochainComplexPlus.obj (resPlus R))) ≫
        DerivedCategory.Q.map (((invariantsTop G).mapHomologicalComplex _).map φ.hom') := by
    have hA' : Plus.ι.map ((derivedInvariants G).map ((Plus.singleFunctor _ 0).map f)) ≫
        Plus.ι.map ((derivedInvariants G).map (singleIsoResPlus R').hom) =
        Plus.ι.map ((derivedInvariants G).map (singleIsoResPlus R).hom) ≫
          Plus.ι.map ((derivedInvariants G).map (Plus.Q.map (resPlusMap φ))) := by
      simp only [← Functor.map_comp, hA]
    have hB' : Plus.ι.map ((derivedInvariants G).map (Plus.Q.map (resPlusMap φ))) ≫
        Plus.ι.map (inv ((invariantsTop G).rightDerivedFunctorPlusUnit.app (resPlus R'))) =
        Plus.ι.map (inv ((invariantsTop G).rightDerivedFunctorPlusUnit.app (resPlus R))) ≫
          Plus.ι.map (Plus.Q.map ((invariantsTop G).mapCochainComplexPlus.map (resPlusMap φ))) := by
      simp only [← Functor.map_comp, hB]
    simp only [Functor.map_comp, Category.assoc]
    rw [reassoc_of% hA', reassoc_of% hB', hC]
  rw [groupCohResIso_hom, groupCohResIso_hom, groupCohMap]
  erw [← Functor.map_comp_assoc, hE, Functor.map_comp, Category.assoc, hD, Category.assoc]
  exact (Category.assoc _ _ _).symm

end Naturality

variable {F : G} (hF : HasDivisibleCyclicQuotients F)

/-- **`H⁰(G, N) ≅ ker(F - 1 : N → N)`** for a discrete torsion module `N`. -/
def groupCohZeroFrobIso (N : DiscMod G) (hN : IsTorsionDisc N) :
    groupCoh G 0 N ≅ kernel ((frobSub G F).app N) :=
  groupCohResIso (torsResolution hF N hN) 0 ≪≫
    frobKerIso F hF (torsResolution_cochainComplex_frobSurj hF N hN) (torsResolution hF N hN).ι'

/-- **`H¹(G, N) ≅ coker(F - 1 : N → N)`** for a discrete torsion module `N`. -/
def groupCohOneFrobIso (N : DiscMod G) (hN : IsTorsionDisc N) :
    groupCoh G 1 N ≅ cokernel ((frobSub G F).app N) :=
  groupCohResIso (torsResolution hF N hN) 1 ≪≫
    (frobCokerIso F hF (torsResolution_cochainComplex_frobSurj hF N hN)
      (torsResolution hF N hN).ι').symm

/-- **`H¹(G, N) ≅ N ⧸ (F - 1)N`** for a discrete torsion module `N`. -/
def groupCohOneQuotIso (N : DiscMod G) (hN : IsTorsionDisc N) :
    groupCoh G 1 N ≅
      AddCommGrpCat.of (N.obj.V ⧸ AddMonoidHom.range ((frobSub G F).app N).hom) :=
  groupCohOneFrobIso hF N hN ≪≫ AddCommGrpCat.cokernelIsoQuotient _

/-- **`H⁰(G, N) ≅ {x | F x = x}`** (as the kernel subgroup of `F - 1`). -/
def groupCohZeroKerIso (N : DiscMod G) (hN : IsTorsionDisc N) :
    groupCoh G 0 N ≅ AddCommGrpCat.of (AddMonoidHom.ker ((frobSub G F).app N).hom) :=
  groupCohZeroFrobIso hF N hN ≪≫ AddCommGrpCat.kernelIsoKer _

/-- The morphism of torsion resolutions induced by a morphism. -/
def torsResolutionHom {N N' : DiscMod G} (hN : IsTorsionDisc N) (hN' : IsTorsionDisc N')
    (f : N ⟶ N') : InjectiveResolution.Hom (torsResolution hF N hN) (torsResolution hF N' hN') f where
  hom := InjectiveResolution.desc f (torsResolution hF N' hN') (torsResolution hF N hN)
  ι_f_zero_comp_hom_f_zero := by
    have := congrArg (fun g => HomologicalComplex.Hom.f g 0)
      (InjectiveResolution.desc_commutes f (torsResolution hF N' hN') (torsResolution hF N hN))
    exact (HomologicalComplex.comp_f _ _ 0).symm.trans (this.trans (HomologicalComplex.comp_f _ _ 0))

/-- **Naturality of `H⁰(G, N) ≅ ker(F - 1)`** for every morphism of discrete torsion
modules. -/
theorem groupCohZeroFrobIso_naturality {N N' : DiscMod G} (hN : IsTorsionDisc N)
    (hN' : IsTorsionDisc N') (f : N ⟶ N') :
    groupCohMap G 0 f ≫ (groupCohZeroFrobIso hF N' hN').hom =
      (groupCohZeroFrobIso hF N hN).hom ≫
        kernel.map _ _ ((forgetV G).map f) ((forgetV G).map f) ((frobSub G F).naturality f).symm := by
  let φ := torsResolutionHom hF hN hN' f
  simp only [groupCohZeroFrobIso, Iso.trans_hom, Category.assoc]
  rw [reassoc_of% (groupCohResIso_naturality φ 0)]
  rw [frobKerIso_naturality F hF (torsResolution_cochainComplex_frobSurj hF N hN)
    (torsResolution hF N hN).ι' (torsResolution_cochainComplex_frobSurj hF N' hN')
    (torsResolution hF N' hN').ι' φ.hom' f (InjectiveResolution.Hom.ι'_comp_hom' φ)]

/-- **Naturality of `H¹(G, N) ≅ coker(F - 1)`** for every morphism of discrete torsion
modules. -/
theorem groupCohOneFrobIso_naturality {N N' : DiscMod G} (hN : IsTorsionDisc N)
    (hN' : IsTorsionDisc N') (f : N ⟶ N') :
    groupCohMap G 1 f ≫ (groupCohOneFrobIso hF N' hN').hom =
      (groupCohOneFrobIso hF N hN).hom ≫
        cokernel.map _ _ ((forgetV G).map f) ((forgetV G).map f)
          ((frobSub G F).naturality f).symm := by
  let φ := torsResolutionHom hF hN hN' f
  have h := frobCokerIso_naturality F hF (torsResolution_cochainComplex_frobSurj hF N hN)
    (torsResolution hF N hN).ι' (torsResolution_cochainComplex_frobSurj hF N' hN')
    (torsResolution hF N' hN').ι' φ.hom' f (InjectiveResolution.Hom.ι'_comp_hom' φ)
  simp only [groupCohOneFrobIso, Iso.trans_hom, Iso.symm_hom, Category.assoc]
  rw [reassoc_of% (groupCohResIso_naturality φ 1)]
  congr 1
  rw [Iso.comp_inv_eq, Category.assoc, h, Iso.inv_hom_id_assoc]

end Derived

section Galois

variable [HasDerivedCategory.{w} AddCommGrpCat.{u}]
  (K : Type u) [Field K] [Finite K] (Ω : Type u) [Field Ω] [Algebra K Ω]
  [Algebra.IsSeparable K Ω] [IsSepClosed Ω]

/-- **Finite fields: `H⁰(Gal(Ω/K), N) ≅ ker(Frob - 1)`** for a discrete torsion module. -/
def galoisGroupCohZeroFrobIso (N : DiscMod (Ω ≃ₐ[K] Ω)) (hN : IsTorsionDisc N) :
    groupCoh (Ω ≃ₐ[K] Ω) 0 N ≅
      kernel ((frobSub (Ω ≃ₐ[K] Ω) (ZInQ.Contrib.FiniteFieldGalois.frobenius K Ω)).app N) :=
  groupCohZeroFrobIso (ZInQ.Contrib.FiniteFieldGalois.frobenius_hasDivisibleCyclicQuotients K Ω) N hN

/-- **Finite fields: `H¹(Gal(Ω/K), N) ≅ coker(Frob - 1)`** for a discrete torsion module. -/
def galoisGroupCohOneFrobIso (N : DiscMod (Ω ≃ₐ[K] Ω)) (hN : IsTorsionDisc N) :
    groupCoh (Ω ≃ₐ[K] Ω) 1 N ≅
      cokernel ((frobSub (Ω ≃ₐ[K] Ω) (ZInQ.Contrib.FiniteFieldGalois.frobenius K Ω)).app N) :=
  groupCohOneFrobIso (ZInQ.Contrib.FiniteFieldGalois.frobenius_hasDivisibleCyclicQuotients K Ω) N hN

end Galois

end ZInQ.Contrib.ProcyclicCohomology
