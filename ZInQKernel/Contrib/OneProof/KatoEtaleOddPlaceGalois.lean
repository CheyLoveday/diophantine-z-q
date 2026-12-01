import ZInQKernel.Contrib.OneProof.DiscreteGModTransport
import ZInQKernel.Contrib.OneProof.KatoEtaleOddPlaceTriangle
import ZInQKernel.Contrib.OneProof.KatoEtaleOddPlaceInertia
import ZInQKernel.Contrib.OneProof.KatoEtaleCohomologyPresheafLocal

/-! The Galois reading of the strict-trait inflation triangle at a deleted odd place.

Let `R` be the local ring at an original deleted odd prime `v`, `R' = O^{sh}_v`
(`katoOddPlaceStrict K v Ω`, `Ω` a separable closure of the residue field),
`Kˢʰ = Frac R'`, `Ω'` a separable closure of `Kˢʰ`, and `I_v ⊆ Gal(Ω'/Frac R)` the inertia
group, with `katoOddPlaceInertiaEquiv : Gal(Ω'/Kˢʰ) ≃ₜ* I_v`. For an abelian sheaf `F` on
`T_U = Spec Kˢʰ`, `M` is the stalk `F_η̄` as a discrete `I_v`-module (`I_v` acting through the
inverse of `katoOddPlaceInertiaEquiv`), `katoOddPlaceInertiaModule`.

1. **The first object.** `katoOddPlaceStrictSectionsEquivInvariants`:
   `F(T_U) ≃+ M^{I_v}` (the field package's `globalSectionsEquiv`, moved to the terminal
   object `⊤_` used by `etaleGamma`, then transported along the inertia isomorphism), and
   `katoOddPlaceStrictH0SectionsEquivInvariants`: `H^0(A) ≃+ M^{I_v}` for
   `A = F(T_U)[0]`.
2. **The second object.** `etaleDerivedGammaHomologyIsoH`: on any scheme, the `q`-th
   cohomology of `RΓ(X, F[0])` is Mathlib's `Sheaf.H F q` (an injective resolution and the
   cohomology-presheaf package at the terminal object). `katoOddPlaceStrictCohomologyEquivExt`:
   `Sheaf.H F q ≃+ Ext^q_{Mod_{I_v}}(ℤ, M)` (field package, then `extDiscreteResEquiv`).
   For any morphism `c` from the `RΓ(T, -)` image of the localization triangle to
   `localInflationTriangle infl` with `c.hom₂` an isomorphism,
   `katoOddPlaceStrictLHomologyEquivExt c q : H^q(L) ≃+ Ext^q_{Mod_{I_v}}(ℤ, M)`.
3. **The cone.** For `A` concentrated in degree `0`, `H^q(L) → H^q(Cone(infl))` is an
   isomorphism for `q ≥ 1`, and `H^0(A) → H^0(L) → H^0(Cone(infl)) → 0` is exact; `A` has no
   cohomology outside degree `0` (in particular in degrees `2` and `3`, the hypotheses of
   `H2_exact_at_ordinaryRestriction`). `katoOddPlaceStrict_localInflation_galois` packages
   the strict-trait triangle morphism with these facts, and
   `katoOddPlaceStrictConeHomologyEquivExt` gives `H^q(Cone(infl)) ≃+ Ext^q_{Mod_{I_v}}(ℤ, M)`
   for `q ≥ 1` through the canonical map `L → Cone(infl)`. -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
open NumberField IsLocalRing Abelian
open ZInQ.Contrib.EtaleFieldGalois

noncomputable section

namespace ZInQ.Manuscript.RC.KatoSupport

universe u

local instance oddPlaceGaloisDerivedCategory (X : Scheme.{u}) :
    HasDerivedCategory.{u + 1} (EtaleAb X) :=
  HasDerivedCategory.standard _

local instance oddPlaceGaloisDerivedAb : HasDerivedCategory.{u + 1} AddCommGrpCat.{u} :=
  HasDerivedCategory.standard _

section DerivedGamma

variable (X : Scheme.{u})

/-- `RΓ(X, F[0])` computed by an injective resolution `F[0] ⟶ I^•`: it is the image of the
complex `Γ(X, I^•)`. -/
def etaleDerivedGammaResolutionIso (F : EtaleAb X)
    (K : CochainComplex.Plus (InjectiveObject (EtaleAb X)))
    (i : etaleSheafInDegreeZero X F ⟶ (InjectiveObject.ι _).mapCochainComplexPlus.obj K)
    (hi : CochainComplex.Plus.quasiIso _ i) :
    (etaleDerivedGamma X).obj (DerivedCategory.Plus.Q.obj (etaleSheafInDegreeZero X F)) ≅
      DerivedCategory.Plus.Q.obj ((etaleGamma X).mapCochainComplexPlus.obj
        ((InjectiveObject.ι _).mapCochainComplexPlus.obj K)) :=
  haveI := Localization.inverts DerivedCategory.Plus.Q (CochainComplex.Plus.quasiIso _) i hi
  (etaleDerivedGamma X).mapIso (asIso (DerivedCategory.Plus.Q.map i)) ≪≫
    (asIso ((etaleGamma X).rightDerivedFunctorPlusUnit.app
      ((InjectiveObject.ι _).mapCochainComplexPlus.obj K))).symm

/-- **Derived global sections compute sheaf cohomology.** The `q`-th cohomology of
`RΓ(X, F[0])` is Mathlib's `Sheaf.H F q = Ext^q(ℤ, F)`: an injective resolution computes
`RΓ`, and its sections over the terminal object compute `Sheaf.H`
(`sheafSectionsHomologyIsoH`). -/
def etaleDerivedGammaHomologyIsoH (F : EtaleAb X) (q : ℕ) :
    (DerivedCategory.Plus.homologyFunctor _ q).obj
        ((etaleDerivedGamma X).obj (DerivedCategory.Plus.Q.obj (etaleSheafInDegreeZero X F))) ≅
      ↧(Sheaf.H F q) :=
  haveI := etaleResolutionHom_quasiIso F (etaleSheaf_exists_injectiveResolution F).choose
    (etaleSheaf_exists_injectiveResolution F).choose_spec.choose
    (etaleSheaf_exists_injectiveResolution F).choose_spec.choose_spec
  (DerivedCategory.Plus.homologyFunctor _ q).mapIso
      (etaleDerivedGammaResolutionIso X F (etaleSheaf_exists_injectiveResolution F).choose
        (etaleSheaf_exists_injectiveResolution F).choose_spec.choose
        (etaleSheaf_exists_injectiveResolution F).choose_spec.choose_spec) ≪≫
    plusHomologyQIso _ q ≪≫
    sheafSectionsHomologyIsoH F
      ((InjectiveObject.ι _).mapCochainComplexPlus.obj
        (etaleSheaf_exists_injectiveResolution F).choose).obj
      (etaleResolutionHom F (etaleSheaf_exists_injectiveResolution F).choose
        (etaleSheaf_exists_injectiveResolution F).choose_spec.choose)
      terminalIsTerminal q

end DerivedGamma

section Cone

open DerivedCategory CochainComplex.mappingCone

variable {C : Type*} [Category* C] [Abelian C] [HasDerivedCategory C]

/-- Cohomology of a complex `L` from an identification of `Q L` with the image of a
bounded-below object. -/
def homologyIsoOfIsoQ {L : CochainComplex C ℤ} {Y : DerivedCategory.Plus C}
    (φ : DerivedCategory.Plus.ι.obj Y ≅ Q.obj L) (q : ℤ) :
    L.homology q ≅ (DerivedCategory.Plus.homologyFunctor C q).obj Y :=
  ((homologyFunctorFactors C q).app L).symm ≪≫ (homologyFunctor C q).mapIso φ.symm

/-- A complex concentrated in degree `0` has no cohomology outside degree `0`. -/
theorem isZero_homology_singleZero (X : C) (q : ℤ) (hq : q ≠ 0) :
    IsZero ((homologyFunctor C q).obj (Q.obj ((CochainComplex.singleFunctor C 0).obj X))) :=
  IsZero.of_iso (HomologicalComplex.isZero_single_obj_homology (ComplexShape.up ℤ) 0 X q hq)
    ((homologyFunctorFactors C q).app _)

/-- `H^0` of a complex concentrated in degree `0`. -/
def homologySingleZeroIso (X : C) :
    (homologyFunctor C 0).obj (Q.obj ((CochainComplex.singleFunctor C 0).obj X)) ≅ X :=
  (homologyFunctorFactors C 0).app _ ≪≫
    HomologicalComplex.singleObjHomologySelfIso (ComplexShape.up ℤ) 0 X

variable {X : C} {L : CochainComplex C ℤ} (infl : (CochainComplex.singleFunctor C 0).obj X ⟶ L)

/-- For a chain map out of a complex concentrated in degree `0`, the canonical map
`L → Cone(infl)` is an isomorphism on `H^q` for every `q ≥ 1`. -/
theorem isIso_homologyMap_inr_of_pos (q : ℤ) (hq : 0 < q) :
    IsIso ((homologyFunctor C q).map (Q.map (inr infl))) := by
  let T := localInflationTriangle infl
  have hT : T ∈ distTriang (DerivedCategory C) := mappingCone_triangle_distinguished infl
  change IsIso ((homologyFunctor C q).map T.mor₂)
  have : Mono ((homologyFunctor C q).map T.mor₂) :=
    (HomologySequence.mono_homologyMap_mor₂_iff T hT q).2
      ((isZero_homology_singleZero X q hq.ne').eq_of_src _ _)
  have : Epi ((homologyFunctor C q).map T.mor₂) :=
    (HomologySequence.epi_homologyMap_mor₂_iff T hT q (q + 1)).2
      ((isZero_homology_singleZero X (q + 1) (by lia)).eq_of_tgt _ _)
  exact isIso_of_mono_of_epi _

/-- In degree `0`, the canonical map `L → Cone(infl)` is surjective on `H^0`. -/
theorem epi_homologyMap_inr_zero :
    Epi ((homologyFunctor C 0).map (Q.map (inr infl))) := by
  let T := localInflationTriangle infl
  have hT : T ∈ distTriang (DerivedCategory C) := mappingCone_triangle_distinguished infl
  change Epi ((homologyFunctor C 0).map T.mor₂)
  exact (HomologySequence.epi_homologyMap_mor₂_iff T hT 0 1).2
    ((isZero_homology_singleZero X 1 (by lia)).eq_of_tgt _ _)

theorem homologyMap_zero_infl_comp_inr :
    (homologyFunctor C 0).map (Q.map infl) ≫ (homologyFunctor C 0).map (Q.map (inr infl)) = 0 := by
  rw [← Functor.map_comp]
  exact (congrArg (homologyFunctor C 0).map
    (comp_distTriang_mor_zero₁₂ _ (mappingCone_triangle_distinguished infl))).trans
    (Functor.map_zero _ _ _)

/-- In degree `0`, `H^0(A) → H^0(L) → H^0(Cone(infl))` is exact. -/
theorem exact_homologyMap_zero :
    (ShortComplex.mk ((homologyFunctor C 0).map (Q.map infl))
      ((homologyFunctor C 0).map (Q.map (inr infl)))
      (homologyMap_zero_infl_comp_inr infl)).Exact :=
  HomologySequence.exact₂ _ (mappingCone_triangle_distinguished infl) 0

end Cone

section OddPlace

attribute [local instance] katoOddPlaceStrict_faithfulSMul_fractionRing katoOddPlaceFracAlgebra
attribute [local instance] IsSepClosure.sep_closed

variable (K : Type u) [Field K] [NumberField K] {M : ℕ} [NeZero M]
variable (v : oddClosedSupport K M)
variable (Ω : Type u) [Field Ω] [Algebra (katoOddPlaceLocalRing K v) Ω]
  [Algebra (ResidueField (katoOddPlaceLocalRing K v)) Ω]
  [IsScalarTower (katoOddPlaceLocalRing K v) (ResidueField (katoOddPlaceLocalRing K v)) Ω]
variable (Ω' : Type u) [Field Ω'] [Algebra (FractionRing (katoOddPlaceStrict K v Ω)) Ω']
  [Algebra (FractionRing (katoOddPlaceLocalRing K v)) Ω']
  [IsScalarTower (FractionRing (katoOddPlaceLocalRing K v))
    (FractionRing (katoOddPlaceStrict K v Ω)) Ω']
  [Algebra (katoOddPlaceStrict K v Ω) Ω']
  [IsScalarTower (katoOddPlaceStrict K v Ω) (FractionRing (katoOddPlaceStrict K v Ω)) Ω']
variable [IsSepClosure (ResidueField (katoOddPlaceLocalRing K v)) Ω]
  [IsSepClosure (FractionRing (katoOddPlaceStrict K v Ω)) Ω']

/-- The inertia group `I_v ⊆ Gal(Ω'/Frac R)` at the deleted odd place. -/
abbrev katoOddPlaceInertiaGroup :=
  ↥(((StrictHenselizationGalois.integralClosureValuationSubring (katoOddPlaceLocalRing K v) Ω
          (FractionRing (katoOddPlaceStrict K v Ω)) Ω').inertiaSubgroup
            (FractionRing (katoOddPlaceLocalRing K v))).map
        ((StrictHenselizationGalois.integralClosureValuationSubring (katoOddPlaceLocalRing K v) Ω
          (FractionRing (katoOddPlaceStrict K v Ω)) Ω').decompositionSubgroup
            (FractionRing (katoOddPlaceLocalRing K v))).subtype)

/-- Discrete `I_v`-modules form an abelian category: the structure transported from discrete
`Gal(Ω'/Kˢʰ)`-modules along `katoOddPlaceInertiaEquiv`. -/
instance katoOddPlaceInertiaAbelian : Abelian (DiscreteGMod (katoOddPlaceInertiaGroup K v Ω Ω')) :=
  abelianOfDiscreteRes (katoOddPlaceInertiaEquiv K v Ω Ω')

instance katoOddPlaceInertiaGrothendieck :
    IsGrothendieckAbelian.{u} (DiscreteGMod (katoOddPlaceInertiaGroup K v Ω Ω')) :=
  IsGrothendieckAbelian.of_equivalence (discreteResEquiv (katoOddPlaceInertiaEquiv K v Ω Ω')).symm

/-- The stalk `F_η̄` at the geometric generic point `Spec Ω' → T_U`, as a discrete
`Gal(Ω'/Kˢʰ)`-module. -/
abbrev katoOddPlaceStalkModule (F : EtaleAb (Spec (.of (FractionRing (katoOddPlaceStrict K v Ω))))) :
    DiscreteGMod (Ω' ≃ₐ[FractionRing (katoOddPlaceStrict K v Ω)] Ω') :=
  (etaleSheafEquiv (FractionRing (katoOddPlaceStrict K v Ω)) Ω').functor.obj F

/-- The stalk `F_η̄` as a discrete `I_v`-module: `I_v` acts through the inverse of
`katoOddPlaceInertiaEquiv`. -/
abbrev katoOddPlaceInertiaModule
    (F : EtaleAb (Spec (.of (FractionRing (katoOddPlaceStrict K v Ω))))) :
    DiscreteGMod (katoOddPlaceInertiaGroup K v Ω Ω') :=
  (discreteRes (katoOddPlaceInertiaEquiv K v Ω Ω').symm).obj (katoOddPlaceStalkModule K v Ω Ω' F)

/-- **Target 1.** Sections over the punctured strict henselian trait are the inertia
invariants of the stalk: `F(T_U) ≃+ M^{I_v}`, `a ↦ [a]` at the geometric generic point. -/
def katoOddPlaceStrictSectionsEquivInvariants
    (F : EtaleAb (Spec (.of (FractionRing (katoOddPlaceStrict K v Ω))))) :
    (etaleGamma (Spec (.of (FractionRing (katoOddPlaceStrict K v Ω))))).obj F ≃+
      invariants (katoOddPlaceInertiaModule K v Ω Ω' F).obj ⊤ :=
  (etaleGammaEquivInvariants (FractionRing (katoOddPlaceStrict K v Ω)) Ω' F).trans
    (invariantsDiscreteResEquiv (katoOddPlaceInertiaEquiv K v Ω Ω').symm _).symm

theorem katoOddPlaceStrictSectionsEquivInvariants_apply
    (F : EtaleAb (Spec (.of (FractionRing (katoOddPlaceStrict K v Ω)))))
    (a : (etaleGamma (Spec (.of (FractionRing (katoOddPlaceStrict K v Ω))))).obj F) :
    (katoOddPlaceStrictSectionsEquivInvariants K v Ω Ω' F a).1 =
      (etaleGammaEquivInvariants (FractionRing (katoOddPlaceStrict K v Ω)) Ω' F a).1 :=
  rfl

open DerivedCategory in
/-- **Target 1, the complex `A`.** For `A = F(T_U)[0]`, `H^0(A) ≃+ M^{I_v}`. -/
def katoOddPlaceStrictH0SectionsEquivInvariants
    (F : EtaleAb (Spec (.of (FractionRing (katoOddPlaceStrict K v Ω))))) :
    (homologyFunctor AddCommGrpCat.{u} 0).obj (Q.obj ((CochainComplex.singleFunctor _ 0).obj
        ((etaleGamma (Spec (.of (FractionRing (katoOddPlaceStrict K v Ω))))).obj F))) ≃+
      invariants (katoOddPlaceInertiaModule K v Ω Ω' F).obj ⊤ :=
  (homologySingleZeroIso _).addCommGroupIsoToAddEquiv.trans
    (katoOddPlaceStrictSectionsEquivInvariants K v Ω Ω' F)

/-- **Target 2, Galois side.** `H^q(T_U, F) ≃+ Ext^q_{Mod_{I_v}}(ℤ, M)`: the field package's
`etaleCohomologyEquiv` for `Kˢʰ`, then the transport of Ext along
`katoOddPlaceInertiaEquiv`. -/
def katoOddPlaceStrictCohomologyEquivExt
    (F : EtaleAb (Spec (.of (FractionRing (katoOddPlaceStrict K v Ω))))) (q : ℕ) :
    Sheaf.H F q ≃+ Ext (trivialZ (katoOddPlaceInertiaGroup K v Ω Ω'))
      (katoOddPlaceInertiaModule K v Ω Ω' F) q :=
  (etaleCohomologyEquiv (FractionRing (katoOddPlaceStrict K v Ω)) Ω' F q).trans
    (@extDiscreteResEquiv _ _ _ _ _ _ _ _ _ _ (katoOddPlaceInertiaEquiv K v Ω Ω').symm
      (Functor.additive_of_preserves_binary_products _)
      (Functor.additive_of_preserves_binary_products _) _ q)

section Triangle

variable (F : EtaleAb (Spec (.of (FractionRing (katoOddPlaceStrict K v Ω)))))
  {B : DerivedCategory.Plus (EtaleAb (Spec (.of (katoOddPlaceStrict K v Ω))))}
  (g : (etaleDerivedDirectImage (katoOddPlacePuncture K v Ω)).obj
    (DerivedCategory.Plus.Q.obj (etaleSheafInDegreeZero _ F)) ⟶ B)
  (h : B ⟶ (DerivedCategory.Plus.Q.obj (etaleSheafInDegreeZero _
    ((etaleDirectImage (katoOddPlacePuncture K v Ω) AddCommGrpCat.{u}).obj F)))⟦(1 : ℤ)⟧)

open DerivedCategory in
/-- **Target 2, the complex `L`.** For a morphism `c` from the `RΓ(T, -)` image of the
localization triangle to `localInflationTriangle infl` with `c.hom₂` an isomorphism,
`H^q(L) ≅ Sheaf.H F q`. -/
def katoOddPlaceStrictLHomologyIsoH {L : CochainComplex AddCommGrpCat.{u} ℤ}
    {A : CochainComplex AddCommGrpCat.{u} ℤ} {infl : A ⟶ L}
    (c : DerivedCategory.Plus.ι.mapTriangle.obj
        (etaleGlobalLocalizationTriangle (katoOddPlacePuncture K v Ω) F g h) ⟶
      localInflationTriangle infl) [IsIso c.hom₂] (q : ℕ) :
    L.homology q ≅ ↧(Sheaf.H F q) :=
  homologyIsoOfIsoQ (Y := (etaleDerivedGamma (Spec (.of (FractionRing (katoOddPlaceStrict K v Ω))))).obj
      (DerivedCategory.Plus.Q.obj (etaleSheafInDegreeZero _ F))) (@asIso _ _ _ _ c.hom₂ ‹_›) q ≪≫
    etaleDerivedGammaHomologyIsoH _ F q

open DerivedCategory in
/-- **Target 2.** `H^q(L) ≃+ Ext^q_{Mod_{I_v}}(ℤ, M)`. -/
def katoOddPlaceStrictLHomologyEquivExt {L : CochainComplex AddCommGrpCat.{u} ℤ}
    {A : CochainComplex AddCommGrpCat.{u} ℤ} {infl : A ⟶ L}
    (c : DerivedCategory.Plus.ι.mapTriangle.obj
        (etaleGlobalLocalizationTriangle (katoOddPlacePuncture K v Ω) F g h) ⟶
      localInflationTriangle infl) [IsIso c.hom₂] (q : ℕ) :
    L.homology q ≃+ Ext (trivialZ (katoOddPlaceInertiaGroup K v Ω Ω'))
      (katoOddPlaceInertiaModule K v Ω Ω' F) q :=
  (katoOddPlaceStrictLHomologyIsoH K v Ω F g h c q).addCommGroupIsoToAddEquiv.trans
    (katoOddPlaceStrictCohomologyEquivExt K v Ω Ω' F q)

open DerivedCategory CochainComplex.mappingCone in
/-- **Target 3, the cone.** For `q ≥ 1`, `H^q(Cone(infl)) ≃+ Ext^q_{Mod_{I_v}}(ℤ, M)`,
through the inverse of the canonical isomorphism `H^q(L) → H^q(Cone(infl))`. -/
def katoOddPlaceStrictConeHomologyEquivExt
    {X : AddCommGrpCat.{u}} {L : CochainComplex AddCommGrpCat.{u} ℤ}
    {infl : (CochainComplex.singleFunctor _ 0).obj X ⟶ L}
    (c : DerivedCategory.Plus.ι.mapTriangle.obj
        (etaleGlobalLocalizationTriangle (katoOddPlacePuncture K v Ω) F g h) ⟶
      localInflationTriangle infl) [IsIso c.hom₂] (q : ℕ) (hq : 0 < q) :
    (homologyFunctor AddCommGrpCat.{u} q).obj (Q.obj (CochainComplex.mappingCone infl)) ≃+
      Ext (trivialZ (katoOddPlaceInertiaGroup K v Ω Ω')) (katoOddPlaceInertiaModule K v Ω Ω' F) q :=
  ((@asIso _ _ _ _ _ (isIso_homologyMap_inr_of_pos infl q (by exact_mod_cast hq))).symm ≪≫
      (homologyFunctorFactors AddCommGrpCat.{u} q).app L).addCommGroupIsoToAddEquiv.trans
    (katoOddPlaceStrictLHomologyEquivExt K v Ω Ω' F g h c q)

open DerivedCategory CochainComplex.mappingCone in
/-- **The strict-trait inflation triangle, Galois reading.** For every coefficient sheaf `F`
on `T_U` and every distinguished completion of the localization arrow, there is a chain map
`infl : F(T_U)[0] ⟶ L` and a triangle morphism `c` with isomorphic components from the
`RΓ(T, -)` image of the localization triangle to `localInflationTriangle infl`, with first
component `katoOddPlaceStrictDegreeZeroIso`, such that
* `H^0(F(T_U)[0]) ≃+ M^{I_v}` (`katoOddPlaceStrictH0SectionsEquivInvariants`) and, for every
  `q`, `H^q(L) ≃+ Ext^q_{Mod_{I_v}}(ℤ, M)` (`katoOddPlaceStrictLHomologyEquivExt c`);
* `F(T_U)[0]` has no cohomology outside degree `0`;
* `L → Cone(infl)` is an isomorphism on `H^q` for `q ≥ 1` and surjective on `H^0`, and
  `H^0(A) → H^0(L) → H^0(Cone(infl))` is exact. -/
theorem katoOddPlaceStrict_localInflation_galois
    (hT : Triangle.mk (etaleLocalizationArrow (katoOddPlacePuncture K v Ω) F) g h ∈ distTriang _) :
    ∃ (L : CochainComplex AddCommGrpCat.{u} ℤ)
      (infl : (CochainComplex.singleFunctor AddCommGrpCat.{u} 0).obj
        ((etaleGamma (Spec (.of (FractionRing (katoOddPlaceStrict K v Ω))))).obj F) ⟶ L)
      (c : DerivedCategory.Plus.ι.mapTriangle.obj
          (etaleGlobalLocalizationTriangle (katoOddPlacePuncture K v Ω) F g h) ⟶
        localInflationTriangle infl),
      IsIso c.hom₁ ∧ IsIso c.hom₂ ∧ IsIso c.hom₃ ∧
      c.hom₁ = (katoOddPlaceStrictDegreeZeroIso K v Ω F).hom ∧
      (∀ q : ℤ, q ≠ 0 → IsZero ((homologyFunctor _ q).obj (Q.obj
        ((CochainComplex.singleFunctor AddCommGrpCat.{u} 0).obj
          ((etaleGamma (Spec (.of (FractionRing (katoOddPlaceStrict K v Ω))))).obj F))))) ∧
      (∀ q : ℤ, 0 < q → IsIso ((homologyFunctor _ q).map (Q.map (inr infl)))) ∧
      Epi ((homologyFunctor _ 0).map (Q.map (inr infl))) ∧
      (ShortComplex.mk ((homologyFunctor _ 0).map (Q.map infl))
        ((homologyFunctor _ 0).map (Q.map (inr infl)))
        (homologyMap_zero_infl_comp_inr infl)).Exact := by
  obtain ⟨L, -, -, infl, e, he⟩ := katoOddPlaceStrict_localInflation_comparison K v Ω F g h hT
  exact ⟨L, infl, e.hom, (Triangle.π₁.mapIso e).isIso_hom, (Triangle.π₂.mapIso e).isIso_hom,
    (Triangle.π₃.mapIso e).isIso_hom, he, fun q hq => isZero_homology_singleZero _ q hq,
    fun q hq => isIso_homologyMap_inr_of_pos infl q hq, epi_homologyMap_inr_zero infl,
    exact_homologyMap_zero infl⟩

end Triangle

end OddPlace

end ZInQ.Manuscript.RC.KatoSupport

end
